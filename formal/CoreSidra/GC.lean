import CoreSidra.Syntax

/-!
# Core Sidra: 40-Bit Exact Object Pointer Masks & Sticky-Mark Generational GC Soundness

Machine-checked formalization (zero `sorry`, zero external dependencies beyond
Lean 4 core) of Sidra's runtime memory manager and compiler GC layout emission:

1. **40-Bit Exact Header Pointer Masks & Compiler ADT Layout Soundness**
   (`src/codegen.sdr`: `accumPtrMaskType` / `accumPtrMaskFields`,
    `runtime/include/sdrvalue.h`: `HEADER_HAS_MASK_BIT`, `HEADER_MASK_SHIFT = 24`):
   - Exact LP64 word-flattening (`flattenTyWords`, `flattenTyListWords`) for Core
     Sidra types (`Ty`), inline tuple flattening, and `≤ 40`-word bitmask synthesis
     (`computePtrMask`, `adtVariantPtrMask`) with conservative fallback (`none`)
     above 40 payload words.
   - Soundness and no-false-pointer precision (`computePtrMask_sound`,
     `adtVariantPtrMask_sound`, `checkProgramGcLayouts_sound`): every pointer word
     is covered by the mask (`ObjMaskSound`), while unboxed scalar words (including
     word `0` ADT variant tags) never set mask bits (`mask.testBit idx = false`).

2. **Sticky-Mark Generational GC State, Write Barrier & Invariant**
   (`runtime/src/gc_*.sdr`: `mark_bits`, `headerRememberedBit`, `remset`,
    `rt_gc_write_barrier`):
   - True semantic object-graph reachability (`Reachable`) independent of masks and
     generations.
   - Generational heap invariant (`GenHeapInv`) coupling pointer validity, exact mask
     soundness, deduplicated `remset` synchronization, and the Old-to-Young
     remembered-set invariant.

3. **Mutator Operations & Write-Barrier Necessity**
   - Lock-free nursery allocations (`gcAllocImmutable`, `gcAllocCell`) without write
     barriers preserve `GenHeapInv`.
   - Mutating stores with sticky write barrier (`gcWriteBarrierStore`) preserve
     `GenHeapInv`.
   - Concrete counterexample (`missing_write_barrier_unsound`): mutating an Old
     `Cell` to reference a Young object via `rawStoreNoBarrier` causes `minorGcCollect`
     to sweep a live `Reachable` object (**Use-After-Free**).

4. **Executable Sticky Minor GC & Full Major GC Soundness and Completeness**
   - `minorGcCollect` (scanning only Young roots, `remset` children, and newly marked
     Young objects, then promoting survivors via sticky `markBits`):
     `minorGc_sound`, `minorGc_preserves_inv`, and `minorGc_reachable_iff`.
   - `majorGcCollect` (full mark-sweep from roots across all generations):
     `majorGc_sound`, `majorGc_complete` (exact `↔` characterization with `Reachable`),
     `majorGc_preserves_inv`, and `majorGc_reachable_iff`.
-/

namespace CoreSidra

/-! ## Part 1: Exact 40-Bit Word Pointer Masks & Compiler ADT Layout Soundness -/

/-- Heap object identifier (abstracting 8-byte-aligned payload addresses). -/
abbrev ObjId := Nat

/-- Maximum payload words representable in the inline 40-bit header pointer mask
    (`HEADER_MASK_SHIFT = 24` in `runtime/include/sdrvalue.h`, bits `[24..63]`). -/
abbrev maxMaskWords : Nat := 40

/-- A 64-bit machine word inside a heap object payload: either raw unboxed scalar
    bits (`Int`, `Bool`, `Void`, ADT tag) or a nullable heap object pointer. -/
inductive Word where
  | scalar (bits : UInt64) : Word
  | ptr (target : Option ObjId) : Word
  deriving Repr, BEq, DecidableEq

/-- Runtime heap object with optional 40-bit exact pointer mask (`some mask` when
    `HEADER_HAS_MASK_BIT` is set for `≤ 40` payload words; `none` for conservative
    full-payload word scanning on `> 40` words) and mutability flag (`true` for
    `Cell` / `MutArray`, `false` for immutable ADTs, tuples, strings, closures). -/
structure HeapObj where
  hdrMask : Option Nat
  mutable : Bool
  words   : List Word
  deriving Repr, BEq, DecidableEq

/-- Whether payload word `idx` is scanned as a pointer candidate according to
    `hdrMask`: conservative fallback (`none`) scans all words; an exact mask
    (`some mask`) scans `idx < 40` iff bit `idx` of `mask` is `1`. -/
def maskCoversWord (hdrMask : Option Nat) (idx : Nat) : Bool :=
  match hdrMask with
  | none => true
  | some mask => decide (idx < maxMaskWords) && mask.testBit idx

/-- Exact pointer-mask soundness for a heap object:
    1. An inline mask `some m` is only attached to objects of `≤ 40` words;
    2. Every non-null pointer word at index `idx` is covered by `hdrMask`. -/
def ObjMaskSound (obj : HeapObj) : Prop :=
  (∀ (m : Nat), obj.hdrMask = some m → obj.words.length ≤ maxMaskWords) ∧
  ∀ (idx : Nat) (oid : ObjId), obj.words[idx]? = some (.ptr (some oid)) →
    maskCoversWord obj.hdrMask idx = true

/-! ### Compiler LP64 Type Flattening & 40-Bit Mask Synthesis (`src/codegen.sdr`) -/

mutual
/-- Flatten a monomorphic Core Sidra type into its LP64 word-level pointer flags
    (`true` = GC-traced boxed heap pointer, `false` = unboxed scalar word).
    Tuples are flattened inline; scalars (`void`, `int`, `bool`) are unboxed;
    strings, closures, ADTs, `Cell`, and concurrency handles are boxed pointers. -/
def flattenTyWords : Ty → List Bool
  | .void => [false]
  | .int => [false]
  | .int64 => [false]
  | .float => [false]
  | .float32 => [false]
  | .bool => [false]
  | .char => [false]
  | .ptr => [false]
  | .simd128 _ => [false, false]
  | .simd256 _ => [false, false, false, false]
  | .tuple ts => flattenTyListWords ts
  | .str => [true]
  | .foreignPtr => [true]
  | .atomicInt => [true]
  | .fn _ _ _ => [true]
  | .adt _ => [true]
  | .cell _ => [true]
  | .mutArray _ => [true]
  | .immArray _ => [true]
  | .task _ => [true]
  | .mvar _ => [true]
  | .chan _ => [true]
  | .actor _ => [true]

/-- Flatten a list of field types into their LP64 word-level pointer flags. -/
def flattenTyListWords : List Ty → List Bool
  | [] => []
  | t :: ts => flattenTyWords t ++ flattenTyListWords ts
end

/-- Accumulate pointer bit positions starting at word offset `startWord`. -/
def buildPtrMaskAux (startWord : Nat) : List Bool → Nat
  | [] => 0
  | b :: bs =>
    let rest := buildPtrMaskAux (startWord + 1) bs
    if b then (1 <<< startWord) ||| rest else rest

/-- Synthesize an exact 40-bit header pointer mask starting at `startWord`
    (mirroring `accumPtrMaskFields` in `src/codegen.sdr`), falling back to `none`
    (conservative scan) when total words exceed `maxMaskWords = 40`. -/
def computePtrMask (startWord : Nat) (isPtrWords : List Bool) : Option Nat :=
  if startWord + isPtrWords.length > maxMaskWords then
    none
  else
    some (buildPtrMaskAux startWord isPtrWords)

/-- Synthesize the header pointer mask for a heap-allocated ADT constructor cell:
    word `0` stores the integer constructor tag (`v.tag`), and payload fields start
    at word `1`. -/
def adtVariantPtrMask (v : VariantDef) : Option Nat :=
  computePtrMask 1 (flattenTyListWords v.fields)

/-- Agreement between a runtime `Word` and a static pointer-vs-scalar layout flag. -/
def WordMatchesFlag : Word → Bool → Prop
  | .scalar _, false => True
  | .ptr _, true => True
  | _, _ => False

/-- Pointwise agreement between a payload word list and a flattened layout list. -/
inductive WordsMatchLayout : List Word → List Bool → Prop where
  | nil : WordsMatchLayout [] []
  | cons {w : Word} {b : Bool} {ws : List Word} {bs : List Bool} :
      WordMatchesFlag w b →
      WordsMatchLayout ws bs →
      WordsMatchLayout (w :: ws) (b :: bs)

/-! ### Bit-Level Algebra & Layout Soundness Proofs -/

private theorem testBit_one_shiftLeft_eq (k idx : Nat) :
    (1 <<< k).testBit idx = decide (k = idx) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow

/-- Exact closed-form characterization of every bit produced by `buildPtrMaskAux`. -/
theorem testBit_buildPtrMaskAux (startWord : Nat) (bs : List Bool) (idx : Nat) :
    (buildPtrMaskAux startWord bs).testBit idx =
      if idx < startWord then false else (bs[idx - startWord]?).getD false := by
  induction bs generalizing startWord with
  | nil =>
    simp [buildPtrMaskAux]
  | cons b bs ih =>
    simp only [buildPtrMaskAux]
    by_cases hlt : idx < startWord
    · have hlt1 : idx < startWord + 1 := by omega
      have hne : startWord ≠ idx := by omega
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ih (startWord + 1), hlt, hlt1]
      · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft_eq,
          ih (startWord + 1), hlt, hlt1, hne, decide_false, Bool.or_self]
    · by_cases heq : idx = startWord
      · subst heq
        have hlt1 : idx < idx + 1 := by omega
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, ih (idx + 1), hlt1, hlt,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft_eq,
            ih (idx + 1), hlt1, hlt, decide_true, Bool.true_or,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · have hnl1 : ¬ (idx < startWord + 1) := by omega
        have hne : startWord ≠ idx := by omega
        have hsub : idx - startWord = (idx - (startWord + 1)) + 1 := by omega
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, ih (startWord + 1),
            hlt, hnl1, hsub, List.getElem?_cons_succ]
        · simp only [↓reduceIte, Nat.testBit_or, testBit_one_shiftLeft_eq,
            ih (startWord + 1), hlt, hnl1, hne, decide_false, Bool.false_or,
            hsub, List.getElem?_cons_succ]

theorem buildPtrMaskAux_lt_two_pow (startWord : Nat) (bs : List Bool) :
    buildPtrMaskAux startWord bs < 2 ^ (startWord + bs.length) := by
  induction bs generalizing startWord with
  | nil =>
    simp only [buildPtrMaskAux, List.length_nil, Nat.add_zero]
    exact Nat.two_pow_pos startWord
  | cons b bs ih =>
    simp only [buildPtrMaskAux, List.length_cons]
    have hExp : startWord + 1 + bs.length = startWord + (bs.length + 1) := by omega
    have hRest : buildPtrMaskAux (startWord + 1) bs < 2 ^ (startWord + (bs.length + 1)) :=
      hExp ▸ ih (startWord + 1)
    cases b with
    | false => exact hRest
    | true =>
      simp only [↓reduceIte]
      apply Nat.or_lt_two_pow
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
      · exact hRest

theorem computePtrMask_lt_two_pow_40 {startWord : Nat} {isPtrWords : List Bool} {m : Nat}
    (h : computePtrMask startWord isPtrWords = some m) :
    m < 2 ^ maxMaskWords := by
  unfold computePtrMask at h
  by_cases hgt : startWord + isPtrWords.length > maxMaskWords
  · simp [hgt] at h
  · simp only [hgt, ↓reduceIte, Option.some.injEq] at h
    subst h
    have h1 := buildPtrMaskAux_lt_two_pow startWord isPtrWords
    have h2 : 2 ^ (startWord + isPtrWords.length) ≤ 2 ^ maxMaskWords :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le h1 h2

theorem WordsMatchLayout.length_eq {ws : List Word} {bs : List Bool}
    (h : WordsMatchLayout ws bs) : ws.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem WordsMatchLayout.getElem?_some {ws : List Word} {bs : List Bool}
    (h : WordsMatchLayout ws bs) {i : Nat} {w : Word}
    (hw : ws[i]? = some w) :
    ∃ b, bs[i]? = some b ∧ WordMatchesFlag w b := by
  induction h generalizing i with
  | nil => simp at hw
  | cons hwf hrest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
      subst hw
      exact ⟨_, rfl, hwf⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hw
      exact ih hw

/-- **Compiler Pointer-Mask Soundness & Scalar Precision (`computePtrMask_sound`)**:
    For an object with `prefixScalars.length` leading scalar header/tag words followed
    by `payload` matching `isPtrWords`:
    1. `ObjMaskSound` holds (every pointer word is scanned, and exact masks only
       occur for `≤ 40` total words);
    2. When `computePtrMask` returns `some m`, NO scalar word (neither in the scalar
       prefix nor in scalar payload slots) ever sets its mask bit (`m.testBit idx = false`). -/
theorem computePtrMask_sound (prefixScalars : List UInt64) (payload : List Word)
    (isPtrWords : List Bool) (hLayout : WordsMatchLayout payload isPtrWords) :
    let hdrMask := computePtrMask prefixScalars.length isPtrWords
    let obj : HeapObj := {
      hdrMask := hdrMask
      mutable := false
      words   := prefixScalars.map Word.scalar ++ payload
    }
    ObjMaskSound obj ∧
    (∀ (m idx : Nat) (bits : UInt64),
      hdrMask = some m →
      obj.words[idx]? = some (.scalar bits) →
      m.testBit idx = false) := by
  have hLenEq : payload.length = isPtrWords.length := hLayout.length_eq
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m hm
    unfold computePtrMask at hm
    by_cases hgt : prefixScalars.length + isPtrWords.length > maxMaskWords
    · simp [hgt] at hm
    · simp only [List.length_append, List.length_map, hLenEq]
      omega
  · intro idx oid hGet
    simp only [List.getElem?_append, List.length_map] at hGet
    split at hGet
    · rename_i hlt
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt] at hGet
      cases hGet
    · rename_i hge
      rcases hLayout.getElem?_some hGet with ⟨b, hb, hwf⟩
      cases b with
      | false => simp [WordMatchesFlag] at hwf
      | true =>
        have hiLt : idx - prefixScalars.length < isPtrWords.length := by
          cases Nat.lt_or_ge (idx - prefixScalars.length) isPtrWords.length with
          | inl h => exact h
          | inr h => rw [List.getElem?_eq_none h] at hb; cases hb
        unfold computePtrMask
        by_cases hgt : prefixScalars.length + isPtrWords.length > maxMaskWords
        · simp [hgt, maskCoversWord]
        · have hIdxLt : idx < maxMaskWords := by omega
          simp [hgt, maskCoversWord, hIdxLt, testBit_buildPtrMaskAux, hge, hb]
  · intro m idx bits hm hScalar
    unfold computePtrMask at hm
    by_cases hgt : prefixScalars.length + isPtrWords.length > maxMaskWords
    · simp [hgt] at hm
    · simp only [hgt, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      rw [testBit_buildPtrMaskAux]
      simp only [List.getElem?_append, List.length_map] at hScalar
      split at hScalar
      · rename_i hlt
        simp [hlt]
      · rename_i hge
        rcases hLayout.getElem?_some hScalar with ⟨b, hb, hwf⟩
        cases b with
        | false => simp [hge, hb]
        | true => simp [WordMatchesFlag] at hwf

/-- **ADT Variant Pointer-Mask Soundness (`adtVariantPtrMask_sound`)**:
    Every ADT constructor object `{ hdrMask := adtVariantPtrMask v, mutable := false,
    words := .scalar tagBits :: words }` whose payload matches `flattenTyListWords v.fields`:
    1. Satisfies `ObjMaskSound`;
    2. Never marks word `0` (the constructor tag) when `adtVariantPtrMask v = some m`;
    3. Never marks any unboxed scalar word (`Int`, `Bool`, `Void`, or scalar tuple field)
       as a candidate GC pointer when `adtVariantPtrMask v = some m`. -/
theorem adtVariantPtrMask_sound (v : VariantDef) (tagBits : UInt64) (words : List Word)
    (hLayout : WordsMatchLayout words (flattenTyListWords v.fields)) :
    let obj : HeapObj := {
      hdrMask := adtVariantPtrMask v
      mutable := false
      words   := .scalar tagBits :: words
    }
    ObjMaskSound obj ∧
    (∀ (m : Nat), adtVariantPtrMask v = some m → m.testBit 0 = false) ∧
    (∀ (m idx : Nat) (bits : UInt64),
      adtVariantPtrMask v = some m →
      obj.words[idx]? = some (.scalar bits) →
      m.testBit idx = false) := by
  have hBase := computePtrMask_sound [tagBits] words (flattenTyListWords v.fields) hLayout
  simp only [List.length_singleton, List.map_cons, List.map_nil, List.singleton_append] at hBase
  rcases hBase with ⟨hSound, hNoFalsePtr⟩
  exact ⟨hSound, fun m hm => hNoFalsePtr m 0 tagBits hm rfl, hNoFalsePtr⟩

/-- Executable per-variant GC mask layout validator. -/
def checkVariantGcLayout (v : VariantDef) : Bool :=
  let flags := flattenTyListWords v.fields
  match adtVariantPtrMask v with
  | none => decide (1 + flags.length > maxMaskWords)
  | some m =>
    decide (1 + flags.length ≤ maxMaskWords) &&
    !m.testBit 0 &&
    (List.range flags.length).all fun i =>
      m.testBit (1 + i) == (flags[i]?).getD false

/-- Executable whole-program ADT GC pointer-mask layout validator. -/
def checkProgramGcLayouts (adts : List AdtDef) : Bool :=
  adts.all fun adt => adt.variants.all checkVariantGcLayout

theorem checkVariantGcLayout_true (v : VariantDef) :
    checkVariantGcLayout v = true := by
  unfold checkVariantGcLayout adtVariantPtrMask computePtrMask
  dsimp only
  by_cases hgt : 1 + (flattenTyListWords v.fields).length > maxMaskWords
  · simp [hgt]
  · have hle' : 1 + (flattenTyListWords v.fields).length ≤ maxMaskWords := by omega
    simp only [hgt, ↓reduceIte, hle', decide_true, Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true', List.all_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · rw [testBit_buildPtrMaskAux]
      simp
    · intro i _
      rw [testBit_buildPtrMaskAux]
      have hnl : ¬ (1 + i < 1) := by omega
      have hsub : 1 + i - 1 = i := by omega
      simp [hnl, hsub]

/-- Every monomorphic Core Sidra ADT table passes `checkProgramGcLayouts`. -/
theorem checkProgramGcLayouts_complete (adts : List AdtDef) :
    checkProgramGcLayouts adts = true := by
  unfold checkProgramGcLayouts
  rw [List.all_eq_true]
  intro adt _
  rw [List.all_eq_true]
  intro v _
  exact checkVariantGcLayout_true v

/-- **Whole-Program GC Layout Checker Soundness (`checkProgramGcLayouts_sound`)**:
    Whenever `checkProgramGcLayouts adts = true`, every variant `v` of every `adt ∈ adts`
    produces exact, `ObjMaskSound`, false-pointer-free heap objects. -/
theorem checkProgramGcLayouts_sound {adts : List AdtDef}
    (_hCheck : checkProgramGcLayouts adts = true)
    {adt : AdtDef} (_hAdt : adt ∈ adts)
    {v : VariantDef} (_hVar : v ∈ adt.variants)
    (tagBits : UInt64) (words : List Word)
    (hLayout : WordsMatchLayout words (flattenTyListWords v.fields)) :
    let obj : HeapObj := {
      hdrMask := adtVariantPtrMask v
      mutable := false
      words   := .scalar tagBits :: words
    }
    ObjMaskSound obj ∧
    (∀ (m idx : Nat) (bits : UInt64),
      adtVariantPtrMask v = some m →
      obj.words[idx]? = some (.scalar bits) →
      m.testBit idx = false) := by
  rcases adtVariantPtrMask_sound v tagBits words hLayout with ⟨hSound, _, hScalar⟩
  exact ⟨hSound, hScalar⟩

/-! ## Part 2: Sticky-Mark Generational GC State, Reachability & Invariant -/

/-- Abstract generational GC state modeling the freestanding GC (`runtime/src/gc_*.sdr`):
    - `heap`: slot-indexed table of live/allocated (`some obj`) or swept (`none`) slots;
    - `markBits`: sticky mark bitmap (`true` = Old generation, `false` = Young nursery);
    - `rememberedBit`: per-object `HEADER_REMEMBERED_BIT` deduplication flag;
    - `remset`: remembered set of Old containers mutated since the previous collection. -/
structure GcState where
  heap          : List (Option HeapObj)
  markBits      : List Bool
  rememberedBit : List Bool
  remset        : List ObjId
  deriving Repr, BEq, DecidableEq

/-- Initial empty GC heap state. -/
def emptyGcState : GcState :=
  { heap := [], markBits := [], rememberedBit := [], remset := [] }

/-- True semantic object-graph reachability from `roots` over `heap`.
    Crucially, `Reachable` inspects ALL `.ptr (some v) ∈ objU.words` without
    consulting `hdrMask`, `markBits`, or `remset`, serving as the ground-truth
    liveness oracle against which both exact pointer masks and sticky generational
    collection are verified. -/
inductive Reachable (heap : List (Option HeapObj)) (roots : List ObjId) : ObjId → Prop where
  | root {r : ObjId} {obj : HeapObj} :
      r ∈ roots →
      heap[r]? = some (some obj) →
      Reachable heap roots r
  | step {u v : ObjId} {objU objV : HeapObj} :
      Reachable heap roots u →
      heap[u]? = some (some objU) →
      Word.ptr (some v) ∈ objU.words →
      heap[v]? = some (some objV) →
      Reachable heap roots v

theorem Reachable.allocated {heap : List (Option HeapObj)} {roots : List ObjId} {oid : ObjId}
    (h : Reachable heap roots oid) :
    ∃ obj, heap[oid]? = some (some obj) := by
  cases h with
  | root _ hObj => exact ⟨_, hObj⟩
  | step _ _ _ hObjV => exact ⟨_, hObjV⟩

/-- **Sticky-Mark Generational Heap Invariant (`GenHeapInv`)**:
    1. Bitmap arrays `markBits` and `rememberedBit` match `heap.length`;
    2. Closed heap pointers (`validPtrs`): live objects never point to swept/OOB slots;
    3. Exact mask soundness (`maskSound`): every live object satisfies `ObjMaskSound`;
    4. Deduplicated valid `remset` (`remsetSync`, `remsetValid`, `remsetNodup`);
    5. **Old-to-Young Remembered-Set Invariant (`oldToYoung`)**: every Old object
       (`markBits[u] = true`) holding a pointer to a Young object (`markBits[v] = false`)
       is recorded in `remset`. -/
structure GenHeapInv (s : GcState) : Prop where
  markLen     : s.markBits.length = s.heap.length
  remBitLen   : s.rememberedBit.length = s.heap.length
  validPtrs   : ∀ (u : ObjId) (objU : HeapObj) (v : ObjId),
    s.heap[u]? = some (some objU) →
    Word.ptr (some v) ∈ objU.words →
    ∃ objV, s.heap[v]? = some (some objV)
  maskSound   : ∀ (u : ObjId) (objU : HeapObj),
    s.heap[u]? = some (some objU) →
    ObjMaskSound objU
  remsetSync  : ∀ (u : ObjId), u ∈ s.remset ↔ s.rememberedBit[u]? = some true
  remsetValid : ∀ (u : ObjId), u ∈ s.remset → ∃ objU, s.heap[u]? = some (some objU)
  remsetNodup : s.remset.Nodup
  oldToYoung  : ∀ (u : ObjId) (objU : HeapObj) (v : ObjId),
    s.heap[u]? = some (some objU) →
    s.markBits[u]? = some true →
    Word.ptr (some v) ∈ objU.words →
    s.markBits[v]? = some false →
    u ∈ s.remset

theorem emptyGcState_inv : GenHeapInv emptyGcState :=
  { markLen     := rfl
    remBitLen   := rfl
    validPtrs   := fun _ _ _ h => by simp [emptyGcState] at h
    maskSound   := fun _ _ h => by simp [emptyGcState] at h
    remsetSync  := fun _ => by simp [emptyGcState]
    remsetValid := fun _ h => by simp [emptyGcState] at h
    remsetNodup := List.Pairwise.nil
    oldToYoung  := fun _ _ _ h => by simp [emptyGcState] at h }

private theorem lt_len_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge =>
    rw [List.getElem?_eq_none hge] at h
    cases h

/-! ## Part 3: Mutator Allocations, Sticky Write Barrier & Counterexample -/

/-- Lock-free Young-generation allocation of an immutable object (`mutable = false`),
    e.g., ADT value, tuple, closure, or string. Emits NO write barrier. -/
def gcAllocImmutable (s : GcState) (hdrMask : Option Nat) (words : List Word) :
    GcState × ObjId :=
  let oid := s.heap.length
  let obj : HeapObj := { hdrMask := hdrMask, mutable := false, words := words }
  let s' : GcState :=
    { heap          := s.heap ++ [some obj]
      markBits      := s.markBits ++ [false]
      rememberedBit := s.rememberedBit ++ [false]
      remset        := s.remset }
  (s', oid)

/-- Exact 1-word header mask for a mutable `Cell` (`some 1` if holding a pointer,
    `some 0` if holding an unboxed scalar). -/
def cellHdrMask (w : Word) : Option Nat :=
  match w with
  | .scalar _ => some 0
  | .ptr _    => some 1

/-- Lock-free Young-generation allocation of a 1-word mutable `Cell` (`cellNew`).
    Emits NO write barrier at allocation time because the new `Cell` itself resides
    in the Young nursery (`markBit = false`). -/
def gcAllocCell (s : GcState) (initWord : Word) : GcState × ObjId :=
  let oid := s.heap.length
  let obj : HeapObj := { hdrMask := cellHdrMask initWord, mutable := true, words := [initWord] }
  let s' : GcState :=
    { heap          := s.heap ++ [some obj]
      markBits      := s.markBits ++ [false]
      rememberedBit := s.rememberedBit ++ [false]
      remset        := s.remset }
  (s', oid)

/-- Shared preservation lemma for fresh Young-generation (`markBit = false`) object
    allocation without a write barrier. -/
private theorem gcAllocYoungObj_preserves_inv (s : GcState) (obj : HeapObj)
    (hInv : GenHeapInv s)
    (hMask : ObjMaskSound obj)
    (hPtrs : ∀ (v : ObjId), Word.ptr (some v) ∈ obj.words → ∃ objV, s.heap[v]? = some (some objV)) :
    GenHeapInv
      { heap          := s.heap ++ [some obj]
        markBits      := s.markBits ++ [false]
        rememberedBit := s.rememberedBit ++ [false]
        remset        := s.remset } := by
  refine
    { markLen     := by simp [hInv.markLen]
      remBitLen   := by simp [hInv.remBitLen]
      validPtrs   := ?_
      maskSound   := ?_
      remsetSync  := ?_
      remsetValid := ?_
      remsetNodup := hInv.remsetNodup
      oldToYoung  := ?_ }
  · intro u objU v hu hvMem
    simp only [List.getElem?_append] at hu
    split at hu
    · rcases hInv.validPtrs u objU v hu hvMem with ⟨objV, hv⟩
      have hvLt : v < s.heap.length := lt_len_of_getElem?_some hv
      exact ⟨objV, by rw [List.getElem?_append_left hvLt]; exact hv⟩
    · have huEq : u - s.heap.length = 0 := by
        cases hsub : u - s.heap.length with
        | zero => rfl
        | succ k => simp [hsub] at hu
      rw [huEq] at hu
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      rcases hPtrs v hvMem with ⟨objV, hv⟩
      have hvLt : v < s.heap.length := lt_len_of_getElem?_some hv
      exact ⟨objV, by rw [List.getElem?_append_left hvLt]; exact hv⟩
  · intro u objU hu
    simp only [List.getElem?_append] at hu
    split at hu
    · exact hInv.maskSound u objU hu
    · have huEq : u - s.heap.length = 0 := by
        cases hsub : u - s.heap.length with
        | zero => rfl
        | succ k => simp [hsub] at hu
      rw [huEq] at hu
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      exact hMask
  · intro u
    constructor
    · intro hMem
      have hRem := (hInv.remsetSync u).mp hMem
      have huLt : u < s.rememberedBit.length := lt_len_of_getElem?_some hRem
      dsimp only
      rw [List.getElem?_append_left huLt]
      exact hRem
    · intro hRem'
      simp only [List.getElem?_append] at hRem'
      split at hRem'
      · exact (hInv.remsetSync u).mpr hRem'
      · cases hsub : u - s.rememberedBit.length <;> simp [hsub] at hRem'
  · intro u hMem
    rcases hInv.remsetValid u hMem with ⟨objU, hu⟩
    have huLt : u < s.heap.length := lt_len_of_getElem?_some hu
    exact ⟨objU, by dsimp only; rw [List.getElem?_append_left huLt]; exact hu⟩
  · intro u objU v hu hOld hvMem hYoung
    simp only [List.getElem?_append, hInv.markLen] at hOld
    have huLt : u < s.heap.length := by
      split at hOld
      · assumption
      · cases hsub : u - s.heap.length <;> simp [hsub] at hOld
    simp only [List.getElem?_append, huLt, ↓reduceIte] at hu
    have hOldOrig : s.markBits[u]? = some true := by
      simpa [List.getElem?_append, hInv.markLen, huLt] using hOld
    rcases hInv.validPtrs u objU v hu hvMem with ⟨_, hvOrig⟩
    have hvLt : v < s.heap.length := lt_len_of_getElem?_some hvOrig
    have hYoungOrig : s.markBits[v]? = some false := by
      simpa [List.getElem?_append, hInv.markLen, hvLt] using hYoung
    exact hInv.oldToYoung u objU v hu hOldOrig hvMem hYoungOrig

/-- **Immutable Allocation Preserves `GenHeapInv` (`gcAllocImmutable_preserves_inv`)**:
    Allocating a Young immutable object with valid target pointers and a sound mask
    preserves `GenHeapInv` with zero write-barrier overhead. -/
theorem gcAllocImmutable_preserves_inv (s : GcState) (hdrMask : Option Nat) (words : List Word)
    (hInv : GenHeapInv s)
    (hMask : ObjMaskSound { hdrMask := hdrMask, mutable := false, words := words })
    (hPtrs : ∀ (v : ObjId), Word.ptr (some v) ∈ words → ∃ objV, s.heap[v]? = some (some objV)) :
    GenHeapInv (gcAllocImmutable s hdrMask words).1 :=
  gcAllocYoungObj_preserves_inv s _ hInv hMask hPtrs

/-- **Mutable Cell Allocation Preserves `GenHeapInv` (`gcAllocCell_preserves_inv`)**:
    Allocating a Young 1-word mutable `Cell` preserves `GenHeapInv` with zero
    write-barrier overhead. -/
theorem gcAllocCell_preserves_inv (s : GcState) (initWord : Word)
    (hInv : GenHeapInv s)
    (hPtr : ∀ (v : ObjId), initWord = .ptr (some v) → ∃ objV, s.heap[v]? = some (some objV)) :
    GenHeapInv (gcAllocCell s initWord).1 := by
  unfold gcAllocCell
  apply gcAllocYoungObj_preserves_inv s _ hInv
  · refine ⟨fun _ _ => by show 1 ≤ 40; omega, ?_⟩
    intro idx oid hGet
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      simp [cellHdrMask, maskCoversWord]
    | succ k => simp at hGet
  · intro v hvMem
    simp only [List.mem_singleton] at hvMem
    exact hPtr v hvMem.symm

/-- Sticky generational write barrier (`rt_gc_write_barrier` in `runtime/src/gc_alloc.sdr`):
    if mutated container `u` is in the Old generation (`markBits[u] = true`) and not
    yet remembered (`rememberedBit[u] = false`), sets `HEADER_REMEMBERED_BIT` and
    pushes `u` onto `remset`. -/
def gcWriteBarrier (s : GcState) (u : ObjId) : GcState :=
  if s.markBits[u]? == some true && s.rememberedBit[u]? == some false then
    { s with
      rememberedBit := s.rememberedBit.set u true
      remset        := u :: s.remset }
  else
    s

/-- Mutating word store with sticky generational write barrier
    (`c <- v` / `arraySet` + `rt_gc_write_barrier(u)` in `runtime/src/gc_alloc.sdr`). -/
def gcWriteBarrierStore (s : GcState) (u : ObjId) (idx : Nat) (newWord : Word) : GcState :=
  match s.heap[u]? with
  | some (some objU) =>
    if objU.mutable && idx < objU.words.length then
      let objU' : HeapObj := { objU with words := objU.words.set idx newWord }
      gcWriteBarrier { s with heap := s.heap.set u (some objU') } u
    else
      s
  | _ => s

/-- Raw mutating word store OMITTING the generational write barrier (used below in
    `missing_write_barrier_unsound` to prove necessity of `gc_write_barrier`). -/
def rawStoreNoBarrier (s : GcState) (u : ObjId) (idx : Nat) (newWord : Word) : GcState :=
  match s.heap[u]? with
  | some (some objU) =>
    if objU.mutable && idx < objU.words.length then
      let objU' : HeapObj := { objU with words := objU.words.set idx newWord }
      { s with heap := s.heap.set u (some objU') }
    else
      s
  | _ => s

private theorem mem_set_or_mem {α : Type} {xs : List α} {idx : Nat} {x y : α}
    (h : y ∈ xs.set idx x) : y = x ∨ y ∈ xs := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons a as ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | hMem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hMem)
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | hMem
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hMem with rfl | hMem'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hMem')

/-- **Write-Barrier Store Preserves `GenHeapInv` (`gcWriteBarrierStore_preserves_inv`)**:
    Mutating slot `idx` of mutable container `u` with `gcWriteBarrierStore` preserves
    all clauses of `GenHeapInv`, including deduplicated `remset` and `oldToYoung`. -/
theorem gcWriteBarrierStore_preserves_inv (s : GcState) (u : ObjId) (idx : Nat) (newWord : Word)
    (hInv : GenHeapInv s)
    (hValidTarget : ∀ (v : ObjId), newWord = .ptr (some v) → ∃ objV, s.heap[v]? = some (some objV))
    (hMaskIdx : ∀ (objU : HeapObj) (v : ObjId),
      s.heap[u]? = some (some objU) →
      newWord = .ptr (some v) →
      maskCoversWord objU.hdrMask idx = true) :
    GenHeapInv (gcWriteBarrierStore s u idx newWord) := by
  unfold gcWriteBarrierStore
  cases hu : s.heap[u]? with
  | none => exact hInv
  | some optObj =>
    cases optObj with
    | none => exact hInv
    | some objU =>
      dsimp only
      by_cases hMutIdx : (objU.mutable && decide (idx < objU.words.length)) = true
      · simp only [hMutIdx, ↓reduceIte]
        have huLtHeap : u < s.heap.length := lt_len_of_getElem?_some hu
        have huLtRem : u < s.rememberedBit.length := hInv.remBitLen ▸ huLtHeap
        let objU' : HeapObj := { objU with words := objU.words.set idx newWord }
        have hAllocIff : ∀ (w : ObjId),
            (∃ objW, (s.heap.set u (some objU'))[w]? = some (some objW)) ↔
            (∃ objW, s.heap[w]? = some (some objW)) := by
          intro w
          by_cases hwu : w = u
          · subst hwu
            simp [List.getElem?_set_self huLtHeap, hu]
          · simp [List.getElem?_set_ne (Ne.symm hwu)]
        have hObjU'Mask : ObjMaskSound objU' := by
          rcases hInv.maskSound u objU hu with ⟨hLen40, hCover⟩
          refine ⟨?_, ?_⟩
          · intro m hm
            simpa [objU', List.length_set] using hLen40 m hm
          · intro i oid hGet
            by_cases hi : i = idx
            · subst hi
              have hIdxLt : i < objU.words.length := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hMutIdx
                exact hMutIdx.2
              have hEqWord : newWord = .ptr (some oid) := by
                simpa [objU', List.getElem?_set_self hIdxLt] using hGet
              exact hMaskIdx objU oid hu hEqWord
            · simp only [objU', List.getElem?_set_ne (Ne.symm hi)] at hGet
              exact hCover i oid hGet
        have hValidPtrs' : ∀ (w : ObjId) (objW : HeapObj) (v : ObjId),
            (s.heap.set u (some objU'))[w]? = some (some objW) →
            Word.ptr (some v) ∈ objW.words →
            ∃ objV, (s.heap.set u (some objU'))[v]? = some (some objV) := by
          intro w objW v hw hvMem
          rw [hAllocIff v]
          by_cases hwu : w = u
          · subst hwu
            simp only [List.getElem?_set_self huLtHeap, Option.some.injEq] at hw
            subst hw
            rcases mem_set_or_mem hvMem with hEq | hOldMem
            · exact hValidTarget v hEq.symm
            · exact hInv.validPtrs w objU v hu hOldMem
          · simp only [List.getElem?_set_ne (Ne.symm hwu)] at hw
            exact hInv.validPtrs w objW v hw hvMem
        have hMaskSound' : ∀ (w : ObjId) (objW : HeapObj),
            (s.heap.set u (some objU'))[w]? = some (some objW) →
            ObjMaskSound objW := by
          intro w objW hw
          by_cases hwu : w = u
          · subst hwu
            simp only [List.getElem?_set_self huLtHeap, Option.some.injEq] at hw
            subst hw
            exact hObjU'Mask
          · simp only [List.getElem?_set_ne (Ne.symm hwu)] at hw
            exact hInv.maskSound w objW hw
        unfold gcWriteBarrier
        dsimp only
        by_cases hCond : (s.markBits[u]? == some true && s.rememberedBit[u]? == some false) = true
        · simp only [hCond, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          rcases hCond with ⟨_, hRemFalse⟩
          have huNotInRem : u ∉ s.remset := by
            intro hIn
            have hTrue := (hInv.remsetSync u).mp hIn
            rw [hRemFalse] at hTrue
            cases hTrue
          refine
            { markLen     := by simp [hInv.markLen]
              remBitLen   := by simp [hInv.remBitLen]
              validPtrs   := hValidPtrs'
              maskSound   := hMaskSound'
              remsetSync  := ?_
              remsetValid := ?_
              remsetNodup := List.Pairwise.cons (fun x hx hEq => huNotInRem (hEq ▸ hx)) hInv.remsetNodup
              oldToYoung  := ?_ }
          · intro w
            by_cases hwu : w = u
            · subst hwu
              simp [List.getElem?_set_self huLtRem]
            · simp [List.getElem?_set_ne (Ne.symm hwu), hwu, hInv.remsetSync w]
          · intro w hwMem
            dsimp only at hwMem ⊢
            rw [hAllocIff w]
            simp only [List.mem_cons] at hwMem
            rcases hwMem with rfl | hwOld
            · exact ⟨objU, hu⟩
            · exact hInv.remsetValid w hwOld
          · intro w objW v hw hOld hvMem hYoung
            by_cases hwu : w = u
            · subst hwu
              exact List.mem_cons_self ..
            · dsimp only at hw hOld hYoung ⊢
              simp only [List.getElem?_set_ne (Ne.symm hwu)] at hw
              exact List.mem_cons_of_mem u (hInv.oldToYoung w objW v hw hOld hvMem hYoung)
        · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
          refine
            { markLen     := by simp [hInv.markLen]
              remBitLen   := by simp [hInv.remBitLen]
              validPtrs   := hValidPtrs'
              maskSound   := hMaskSound'
              remsetSync  := hInv.remsetSync
              remsetValid := fun w hw => (hAllocIff w).mpr (hInv.remsetValid w hw)
              remsetNodup := hInv.remsetNodup
              oldToYoung  := ?_ }
          intro w objW v hw hOld hvMem hYoung
          dsimp only at hw hOld hYoung ⊢
          by_cases hwu : w = u
          · subst hwu
            have hRemSome : s.rememberedBit[w]? = some (s.rememberedBit[w]) :=
              List.getElem?_eq_getElem huLtRem
            cases hb : s.rememberedBit[w]
            · rw [hb] at hRemSome
              have hBoth : (s.markBits[w]? == some true && s.rememberedBit[w]? == some false) = true := by
                simp [hOld, hRemSome]
              exact False.elim (hCond hBoth)
            · rw [hb] at hRemSome
              exact (hInv.remsetSync w).mpr hRemSome
          · simp only [List.getElem?_set_ne (Ne.symm hwu)] at hw
            exact hInv.oldToYoung w objW v hw hOld hvMem hYoung
      · simp only [hMutIdx, Bool.false_eq_true, ↓reduceIte]
        exact hInv

/-! ## Part 4: Executable Minor & Major GC Collectors and Soundness/Completeness -/

/-! ### Exact Mask-Guided Child Scanning (`scannedChildren`) -/

/-- Scan payload words starting at `idx`, collecting target `ObjId`s at positions
    covered by `hdrMask` (`drainMarkStack` / `scanObjectChildrenOnly` in `runtime/src/gc_mark.sdr`). -/
def scannedChildrenAux (hdrMask : Option Nat) (idx : Nat) : List Word → List ObjId
  | [] => []
  | w :: ws =>
    let rest := scannedChildrenAux hdrMask (idx + 1) ws
    match w with
    | .ptr (some oid) =>
      if maskCoversWord hdrMask idx then oid :: rest else rest
    | _ => rest

/-- Extract all child `ObjId`s scanned by the collector on `obj` under `obj.hdrMask`. -/
def scannedChildren (obj : HeapObj) : List ObjId :=
  scannedChildrenAux obj.hdrMask 0 obj.words

private theorem mem_scannedChildrenAux_iff (hdrMask : Option Nat) (startIdx : Nat)
    (ws : List Word) (v : ObjId) :
    v ∈ scannedChildrenAux hdrMask startIdx ws ↔
      ∃ (i : Nat), ws[i]? = some (.ptr (some v)) ∧ maskCoversWord hdrMask (startIdx + i) = true := by
  induction ws generalizing startIdx with
  | nil =>
    simp [scannedChildrenAux]
  | cons w ws ih =>
    constructor
    · intro hMem
      cases w with
      | scalar _ =>
        simp only [scannedChildrenAux] at hMem
        rcases (ih (startIdx + 1)).mp hMem with ⟨j, hj, hCov⟩
        exact ⟨j + 1, hj, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hCov⟩
      | ptr opt =>
        cases opt with
        | none =>
          simp only [scannedChildrenAux] at hMem
          rcases (ih (startIdx + 1)).mp hMem with ⟨j, hj, hCov⟩
          exact ⟨j + 1, hj, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hCov⟩
        | some oid =>
          by_cases hCov0 : maskCoversWord hdrMask startIdx = true
          · simp only [scannedChildrenAux, hCov0, ↓reduceIte, List.mem_cons] at hMem
            rcases hMem with rfl | hRest
            · exact ⟨0, rfl, by simpa using hCov0⟩
            · rcases (ih (startIdx + 1)).mp hRest with ⟨j, hj, hCov⟩
              exact ⟨j + 1, hj, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hCov⟩
          · simp only [scannedChildrenAux, hCov0, Bool.false_eq_true, ↓reduceIte] at hMem
            rcases (ih (startIdx + 1)).mp hMem with ⟨j, hj, hCov⟩
            exact ⟨j + 1, hj, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hCov⟩
    · rintro ⟨i, hi, hCov⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp only [Nat.add_zero] at hCov
        simp [scannedChildrenAux, hCov]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi
        have hCov' : maskCoversWord hdrMask ((startIdx + 1) + j) = true := by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hCov
        have hRest := (ih (startIdx + 1)).mpr ⟨j, hi, hCov'⟩
        cases w with
        | scalar _ =>
          simpa [scannedChildrenAux] using hRest
        | ptr opt =>
          cases opt with
          | none =>
            simpa [scannedChildrenAux] using hRest
          | some oid =>
            by_cases hCov0 : maskCoversWord hdrMask startIdx = true
            · simp [scannedChildrenAux, hCov0, hRest]
            · simp [scannedChildrenAux, hCov0, hRest]

/-- Exact membership characterization for `scannedChildren`. -/
theorem mem_scannedChildren_iff (obj : HeapObj) (v : ObjId) :
    v ∈ scannedChildren obj ↔
      ∃ (idx : Nat), obj.words[idx]? = some (.ptr (some v)) ∧ maskCoversWord obj.hdrMask idx = true := by
  simpa [scannedChildren] using mem_scannedChildrenAux_iff obj.hdrMask 0 obj.words v

private theorem mem_iff_exists_getElem? {α : Type} (x : α) (xs : List α) :
    x ∈ xs ↔ ∃ (idx : Nat), xs[idx]? = some x := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    constructor
    · intro h
      simp only [List.mem_cons] at h
      rcases h with rfl | hRest
      · exact ⟨0, rfl⟩
      · rcases ih.mp hRest with ⟨j, hj⟩
        exact ⟨j + 1, hj⟩
    · rintro ⟨idx, hIdx⟩
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hIdx
        exact hIdx ▸ List.mem_cons_self ..
      | succ j =>
        simp only [List.getElem?_cons_succ] at hIdx
        exact List.mem_cons_of_mem a (ih.mpr ⟨j, hIdx⟩)

/-- **Pointer-Mask Scanning Completeness (`mem_scannedChildren_of_maskSound`)**:
    Whenever `ObjMaskSound obj` holds, every pointer `Word.ptr (some v) ∈ obj.words`
    is guaranteed to be visited by `scannedChildren obj`. -/
theorem mem_scannedChildren_of_maskSound {obj : HeapObj} {v : ObjId}
    (hMask : ObjMaskSound obj) (hMem : Word.ptr (some v) ∈ obj.words) :
    v ∈ scannedChildren obj := by
  rcases (mem_iff_exists_getElem? _ _).mp hMem with ⟨idx, hIdx⟩
  exact (mem_scannedChildren_iff obj v).mpr ⟨idx, hIdx, hMask.2 idx v hIdx⟩

theorem mem_words_of_mem_scannedChildren {obj : HeapObj} {v : ObjId}
    (hMem : v ∈ scannedChildren obj) :
    Word.ptr (some v) ∈ obj.words := by
  rcases (mem_scannedChildren_iff obj v).mp hMem with ⟨idx, hIdx, _⟩
  exact (mem_iff_exists_getElem? _ _).mpr ⟨idx, hIdx⟩

/-! ### Reusable Monotone Boolean-Vector Fixed-Point Engine -/

/-- Count the number of `true` bits in a mark vector. -/
def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

/-- Iterate a monotone mark-propagation pass `fuel` times. -/
def iterStep (step : List Bool → List Bool) : Nat → List Bool → List Bool
  | 0, m => m
  | k + 1, m => iterStep step k (step m)

private theorem countTrue_le_length (bs : List Bool) :
    countTrue bs ≤ bs.length := by
  induction bs with
  | nil => simp [countTrue]
  | cons b bs ih =>
    cases b <;> simp [countTrue] <;> omega

private theorem countTrue_mono_and_strict {as bs : List Bool}
    (hLen : as.length = bs.length)
    (hImp : ∀ (i : Nat), as[i]? = some true → bs[i]? = some true) :
    countTrue as ≤ countTrue bs ∧ (as ≠ bs → countTrue as < countTrue bs) := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [countTrue]
    | cons _ _ => simp at hLen
  | cons a as ih =>
    cases bs with
    | nil => simp at hLen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      have hHead : a = true → b = true := by
        intro ha
        have h0 := hImp 0 (by simp [ha])
        simpa using h0
      have hTail : ∀ (j : Nat), as[j]? = some true → bs[j]? = some true := by
        intro j hj
        exact hImp (j + 1) hj
      rcases ih hLen hTail with ⟨hLe, hStrict⟩
      cases a <;> cases b
      · refine ⟨by simp [countTrue]; omega, ?_⟩
        intro hNe
        have hTailNe : as ≠ bs := fun hEq => hNe (hEq ▸ rfl)
        have hLt := hStrict hTailNe
        simp [countTrue]; omega
      · refine ⟨by simp [countTrue]; omega, ?_⟩
        intro _
        simp [countTrue]; omega
      · exact False.elim (Bool.noConfusion (hHead rfl))
      · refine ⟨by simp [countTrue]; omega, ?_⟩
        intro hNe
        have hTailNe : as ≠ bs := fun hEq => hNe (hEq ▸ rfl)
        have hLt := hStrict hTailNe
        simp [countTrue]; omega

private theorem iterStep_of_fixpoint {step : List Bool → List Bool} {m : List Bool}
    (hFix : step m = m) (fuel : Nat) :
    iterStep step fuel m = m := by
  induction fuel with
  | zero => rfl
  | succ k ih => simp [iterStep, hFix, ih]

private theorem iterStep_length {step : List Bool → List Bool} {n : Nat}
    (hStepLen : ∀ (m : List Bool), m.length = n → (step m).length = n)
    (fuel : Nat) {m : List Bool} (hm : m.length = n) :
    (iterStep step fuel m).length = n := by
  induction fuel generalizing m with
  | zero => exact hm
  | succ k ih => exact ih (hStepLen m hm)

private theorem iterStep_mono {step : List Bool → List Bool} {n : Nat}
    (hStepLen : ∀ (m : List Bool), m.length = n → (step m).length = n)
    (hStepMono : ∀ (m : List Bool), m.length = n → ∀ (i : Nat), m[i]? = some true → (step m)[i]? = some true)
    (fuel : Nat) {m : List Bool} (hm : m.length = n) {i : Nat}
    (hi : m[i]? = some true) :
    (iterStep step fuel m)[i]? = some true := by
  induction fuel generalizing m with
  | zero => exact hi
  | succ k ih => exact ih (hStepLen m hm) (hStepMono m hm i hi)

private theorem iterStep_inv {step : List Bool → List Bool} {n : Nat} {P : ObjId → Prop}
    (hStepLen : ∀ (m : List Bool), m.length = n → (step m).length = n)
    (hStepInv : ∀ (m : List Bool), m.length = n → (∀ (i : ObjId), m[i]? = some true → P i) →
      ∀ (i : ObjId), (step m)[i]? = some true → P i)
    (fuel : Nat) {m : List Bool} (hm : m.length = n)
    (hInit : ∀ (i : ObjId), m[i]? = some true → P i) :
    ∀ (i : ObjId), (iterStep step fuel m)[i]? = some true → P i := by
  induction fuel generalizing m with
  | zero => exact hInit
  | succ k ih => exact ih (hStepLen m hm) (hStepInv m hm hInit)

private theorem iterStep_fixpoint_aux {step : List Bool → List Bool} {n : Nat}
    (hStepLen : ∀ (m : List Bool), m.length = n → (step m).length = n)
    (hStepMono : ∀ (m : List Bool), m.length = n → ∀ (i : Nat), m[i]? = some true → (step m)[i]? = some true)
    (fuel : Nat) {m : List Bool} (hm : m.length = n)
    (hBudget : n - countTrue m ≤ fuel) :
    step (iterStep step fuel m) = iterStep step fuel m := by
  induction fuel generalizing m with
  | zero =>
    simp only [iterStep]
    by_cases hEq : m = step m
    · exact hEq.symm
    · have hLenStep : (step m).length = n := hStepLen m hm
      have hLt := (countTrue_mono_and_strict (hm.trans hLenStep.symm) (hStepMono m hm)).2 hEq
      have hBoundStep : countTrue (step m) ≤ n := hLenStep ▸ countTrue_le_length (step m)
      omega
  | succ k ih =>
    by_cases hEq : step m = m
    · rw [iterStep_of_fixpoint hEq (k + 1), hEq]
    · have hNe : m ≠ step m := fun h => hEq h.symm
      have hLenStep : (step m).length = n := hStepLen m hm
      have hLt := (countTrue_mono_and_strict (hm.trans hLenStep.symm) (hStepMono m hm)).2 hNe
      exact ih hLenStep (by omega)

/-- Any monotone boolean operator on `List Bool` of length `n` reaches an exact
    fixed point after `n` iterations (`iterStep step n init`). -/
theorem iterStep_fixpoint {step : List Bool → List Bool} {n : Nat}
    (hStepLen : ∀ (m : List Bool), m.length = n → (step m).length = n)
    (hStepMono : ∀ (m : List Bool), m.length = n → ∀ (i : Nat), m[i]? = some true → (step m)[i]? = some true)
    {init : List Bool} (hInitLen : init.length = n) :
    step (iterStep step n init) = iterStep step n init :=
  iterStep_fixpoint_aux hStepLen hStepMono n hInitLen (by omega)

/-! ### Heap Predicates, Sweep, Sticky Minor GC, and Full Major GC -/

/-- Whether slot `oid` currently holds a live allocated `HeapObj`. -/
def isAllocated (heap : List (Option HeapObj)) (oid : ObjId) : Bool :=
  match heap[oid]? with
  | some (some _) => true
  | _ => false

/-- Whether live object `u` scans `v` under `u`'s exact/conservative header mask. -/
def hasScannedEdge (heap : List (Option HeapObj)) (u v : ObjId) : Bool :=
  match heap[u]? with
  | some (some objU) => decide (v ∈ scannedChildren objU)
  | _ => false

/-- Sweep unmarked heap slots to `none` while preserving surviving objects in-place. -/
def sweepHeap (heap : List (Option HeapObj)) (keepBits : List Bool) : List (Option HeapObj) :=
  (List.range heap.length).map fun oid =>
    if decide (keepBits[oid]? = some true) then
      (heap[oid]?).join
    else
      none

/-- Whether `oid` is an allocated Young-generation object (`markBits[oid] = false`). -/
def isYoungObj (s : GcState) (oid : ObjId) : Bool :=
  isAllocated s.heap oid && decide (s.markBits[oid]? = some false)

/-- Whether `oid` is an allocated Old-generation object (`markBits[oid] = true`). -/
def isOldObj (s : GcState) (oid : ObjId) : Bool :=
  isAllocated s.heap oid && decide (s.markBits[oid]? = some true)

/-- Initial Young-generation mark seeds in Sticky Minor GC (`runtime/src/gc_mark.sdr`):
    ONLY Young roots (`tryMarkPtrPush` skips Old roots whose `mark_bit` is already `1`)
    and Young children of remembered Old containers (`scanObjectChildrenOnly` on `remset`). -/
def minorInitYoungMarks (s : GcState) (roots : List ObjId) : List Bool :=
  (List.range s.heap.length).map fun v =>
    isYoungObj s v &&
      (decide (v ∈ roots) || s.remset.any fun u => hasScannedEdge s.heap u v)

/-- One Young-only mark-stack propagation step in Sticky Minor GC (`drain_mark_stack`):
    ONLY newly marked Young objects (`isYoungObj s u`) propagate marks to their
    Young children (`isYoungObj s v`); Old objects outside `remset` are never rescanned! -/
def minorYoungMarkStep (s : GcState) (youngMarks : List Bool) : List Bool :=
  let n := s.heap.length
  (List.range n).map fun v =>
    decide (youngMarks[v]? = some true) ||
      (isYoungObj s v &&
        (List.range n).any fun u =>
          decide (youngMarks[u]? = some true) && isYoungObj s u && hasScannedEdge s.heap u v)

/-- Fixed-point Young mark closure in Sticky Minor GC. -/
def minorYoungMarkClosure (s : GcState) (roots : List ObjId) : List Bool :=
  iterStep (minorYoungMarkStep s) s.heap.length (minorInitYoungMarks s roots)

/-- Final survival/sticky-mark bitmap after Minor GC: Old objects keep their sticky
    `markBit = true`, and marked Young objects survive and promote to Old (`true`). -/
def minorSurvives (s : GcState) (roots : List ObjId) : List Bool :=
  let youngMarked := minorYoungMarkClosure s roots
  (List.range s.heap.length).map fun oid =>
    isOldObj s oid || decide (youngMarked[oid]? = some true)

/-- **Executable Sticky Minor GC (`minorGcCollect`)**, faithfully modeling
    minor collection in `runtime/src/gc_collect.sdr`. -/
def minorGcCollect (s : GcState) (roots : List ObjId) : GcState :=
  let n := s.heap.length
  let survived := minorSurvives s roots
  { heap          := sweepHeap s.heap survived
    markBits      := survived
    rememberedBit := List.replicate n false
    remset        := [] }

/-- Skipping roots that cannot seed the young mark closure has no effect.
    Remembered heap edges remain part of the collector's seed set. -/
theorem minorGc_ignores_nonYoungRoots (s : GcState) (skipped roots : List ObjId)
    (old : ∀ object ∈ skipped, isYoungObj s object = false) :
    minorGcCollect s (skipped ++ roots) = minorGcCollect s roots := by
  have same : minorInitYoungMarks s (skipped ++ roots) = minorInitYoungMarks s roots := by
    unfold minorInitYoungMarks
    apply List.map_congr_left
    intro object _
    cases young : isYoungObj s object with
    | false => simp
    | true =>
      have absent : object ∉ skipped := fun present => by rw [old object present] at young; contradiction
      simp [absent]
  simp only [minorGcCollect, minorSurvives, minorYoungMarkClosure, same]
  rfl

/-- Initial root marks in Full Major GC (`is_major = true`: all `mark_bits` cleared first). -/
def majorInitMarks (heap : List (Option HeapObj)) (roots : List ObjId) : List Bool :=
  (List.range heap.length).map fun oid =>
    decide (oid ∈ roots) && isAllocated heap oid

/-- One full-heap mark-stack propagation step in Major GC. -/
def majorMarkStep (heap : List (Option HeapObj)) (marks : List Bool) : List Bool :=
  let n := heap.length
  (List.range n).map fun v =>
    decide (marks[v]? = some true) ||
      (isAllocated heap v &&
        (List.range n).any fun u =>
          decide (marks[u]? = some true) && hasScannedEdge heap u v)

/-- Fixed-point full-heap mark closure in Major GC. -/
def majorMarkClosure (heap : List (Option HeapObj)) (roots : List ObjId) : List Bool :=
  iterStep (majorMarkStep heap) heap.length (majorInitMarks heap roots)

/-- **Executable Full Major GC (`majorGcCollect`)**, faithfully modeling
    major collection in `runtime/src/gc_collect.sdr`. -/
def majorGcCollect (s : GcState) (roots : List ObjId) : GcState :=
  let n := s.heap.length
  let survived := majorMarkClosure s.heap roots
  { heap          := sweepHeap s.heap survived
    markBits      := survived
    rememberedBit := List.replicate n false
    remset        := [] }

/-! ### Helper Lemmas on `List.range`, `isAllocated`, and `sweepHeap` -/

private theorem getElem?_map_range {α : Type} (n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    ((List.range n).map f)[i]? = some (f i) := by
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem isAllocated_iff (heap : List (Option HeapObj)) (oid : ObjId) :
    isAllocated heap oid = true ↔ ∃ obj, heap[oid]? = some (some obj) := by
  unfold isAllocated
  cases h : heap[oid]? with
  | none => simp
  | some opt =>
    cases opt with
    | none => simp
    | some obj => simp

private theorem hasScannedEdge_iff (heap : List (Option HeapObj)) (u v : ObjId) :
    hasScannedEdge heap u v = true ↔
      ∃ objU, heap[u]? = some (some objU) ∧ v ∈ scannedChildren objU := by
  unfold hasScannedEdge
  cases h : heap[u]? with
  | none => simp
  | some opt =>
    cases opt with
    | none => simp
    | some objU => simp

private theorem sweepHeap_length (heap : List (Option HeapObj)) (keepBits : List Bool) :
    (sweepHeap heap keepBits).length = heap.length := by
  simp [sweepHeap]

private theorem sweepHeap_eq_of_keep {heap : List (Option HeapObj)} {keepBits : List Bool}
    {oid : ObjId} {obj : HeapObj}
    (hObj : heap[oid]? = some (some obj))
    (hKeep : keepBits[oid]? = some true) :
    (sweepHeap heap keepBits)[oid]? = heap[oid]? := by
  have hLt : oid < heap.length := lt_len_of_getElem?_some hObj
  unfold sweepHeap
  rw [getElem?_map_range heap.length _ hLt]
  simp [hKeep, hObj]

private theorem sweepHeap_some_some_iff {heap : List (Option HeapObj)} {keepBits : List Bool}
    {oid : ObjId} {obj : HeapObj} :
    (sweepHeap heap keepBits)[oid]? = some (some obj) ↔
      keepBits[oid]? = some true ∧ heap[oid]? = some (some obj) := by
  constructor
  · intro hSweep
    have hLt : oid < heap.length := by
      have h := lt_len_of_getElem?_some hSweep
      simpa [sweepHeap] using h
    unfold sweepHeap at hSweep
    rw [getElem?_map_range heap.length _ hLt] at hSweep
    simp only [Option.some.injEq] at hSweep
    split at hSweep
    · rename_i hKeep
      have hKeep' : keepBits[oid]? = some true := of_decide_eq_true hKeep
      cases hOrig : heap[oid]? with
      | none => rw [hOrig] at hSweep; cases hSweep
      | some opt =>
        cases opt with
        | none => rw [hOrig] at hSweep; cases hSweep
        | some o =>
          rw [hOrig] at hSweep
          injection hSweep with hEq
          subst hEq
          exact ⟨hKeep', rfl⟩
    · cases hSweep
  · rintro ⟨hKeep, hOrig⟩
    rw [sweepHeap_eq_of_keep hOrig hKeep, hOrig]

private theorem getElem?_replicate_false_ne_true (n u : Nat) :
    (List.replicate n false)[u]? ≠ some true := by
  rw [List.getElem?_replicate]
  split <;> simp

private theorem reachable_of_sweepHeap {heap : List (Option HeapObj)} {keepBits : List Bool}
    {roots : List ObjId} {oid : ObjId}
    (hReach : Reachable (sweepHeap heap keepBits) roots oid) :
    Reachable heap roots oid := by
  induction hReach with
  | root hr hObj =>
    exact Reachable.root hr (sweepHeap_some_some_iff.mp hObj).2
  | step _ hObjU hEdge hObjV ih =>
    exact Reachable.step ih
      (sweepHeap_some_some_iff.mp hObjU).2
      hEdge
      (sweepHeap_some_some_iff.mp hObjV).2

/-! ### Sticky Minor GC Soundness & Invariant Preservation -/

private theorem minorInitYoungMarks_length (s : GcState) (roots : List ObjId) :
    (minorInitYoungMarks s roots).length = s.heap.length := by
  simp [minorInitYoungMarks]

private theorem minorYoungMarkStep_length (s : GcState) (m : List Bool) :
    (minorYoungMarkStep s m).length = s.heap.length := by
  simp [minorYoungMarkStep]

private theorem minorYoungMarkStep_mono (s : GcState) (m : List Bool)
    (hm : m.length = s.heap.length) (i : Nat) (hi : m[i]? = some true) :
    (minorYoungMarkStep s m)[i]? = some true := by
  have hiLt : i < s.heap.length := hm ▸ lt_len_of_getElem?_some hi
  unfold minorYoungMarkStep
  rw [getElem?_map_range s.heap.length _ hiLt]
  simp [hi]

private theorem minorYoungMarkClosure_length (s : GcState) (roots : List ObjId) :
    (minorYoungMarkClosure s roots).length = s.heap.length :=
  iterStep_length (fun m _ => minorYoungMarkStep_length s m)
    s.heap.length (minorInitYoungMarks_length s roots)

private theorem minorYoungMarkClosure_fixpoint (s : GcState) (roots : List ObjId) :
    minorYoungMarkStep s (minorYoungMarkClosure s roots) = minorYoungMarkClosure s roots :=
  iterStep_fixpoint
    (fun m _ => minorYoungMarkStep_length s m)
    (fun m hm i hi => minorYoungMarkStep_mono s m hm i hi)
    (minorInitYoungMarks_length s roots)

private theorem minorYoungMarkClosure_isYoung (s : GcState) (roots : List ObjId) :
    ∀ (i : ObjId), (minorYoungMarkClosure s roots)[i]? = some true → isYoungObj s i = true := by
  unfold minorYoungMarkClosure
  apply iterStep_inv
    (n := s.heap.length)
    (P := fun i => isYoungObj s i = true)
    (hStepLen := fun m _ => minorYoungMarkStep_length s m)
  · intro m _ hPrev i hi
    have hiLt : i < s.heap.length := by
      have h := lt_len_of_getElem?_some hi
      simpa [minorYoungMarkStep] using h
    unfold minorYoungMarkStep at hi
    rw [getElem?_map_range s.heap.length _ hiLt] at hi
    simp only [Option.some.injEq, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hi
    rcases hi with hOldMark | ⟨hYoung, _⟩
    · exact hPrev i hOldMark
    · exact hYoung
  · exact minorInitYoungMarks_length s roots
  · intro i hi
    have hiLt : i < s.heap.length := by
      have h := lt_len_of_getElem?_some hi
      simpa [minorInitYoungMarks] using h
    unfold minorInitYoungMarks at hi
    rw [getElem?_map_range s.heap.length _ hiLt] at hi
    simp only [Option.some.injEq, Bool.and_eq_true] at hi
    exact hi.1

private theorem minorSurvives_length (s : GcState) (roots : List ObjId) :
    (minorSurvives s roots).length = s.heap.length := by
  simp [minorSurvives]

/-- Core edge-closure lemma for Sticky Minor GC: under `GenHeapInv s`, the survival
    set `minorSurvives s roots` is closed under ALL heap pointer edges!
    - Old -> Old & Young -> Old edges hold because Old objects keep their sticky mark;
    - Old -> Young edges hold because `GenHeapInv.oldToYoung` guarantees `u ∈ s.remset`;
    - Young -> Young edges hold by fixed-point closure of `minorYoungMarkClosure`. -/
theorem minorSurvives_edge_closed (s : GcState) (roots : List ObjId)
    (hInv : GenHeapInv s) {u v : ObjId} {objU : HeapObj}
    (huSurv : (minorSurvives s roots)[u]? = some true)
    (huObj : s.heap[u]? = some (some objU))
    (hEdge : Word.ptr (some v) ∈ objU.words) :
    (minorSurvives s roots)[v]? = some true := by
  rcases hInv.validPtrs u objU v huObj hEdge with ⟨objV, hvObj⟩
  have hvLt : v < s.heap.length := lt_len_of_getElem?_some hvObj
  have hvMarkLt : v < s.markBits.length := hInv.markLen ▸ hvLt
  have hvAlloc : isAllocated s.heap v = true := (isAllocated_iff s.heap v).mpr ⟨objV, hvObj⟩
  have huLt : u < s.heap.length := lt_len_of_getElem?_some huObj
  unfold minorSurvives
  rw [getElem?_map_range s.heap.length _ hvLt]
  simp only [Option.some.injEq]
  have hvMarkSome : s.markBits[v]? = some (s.markBits[v]) :=
    List.getElem?_eq_getElem hvMarkLt
  cases hvb : s.markBits[v]
  · rw [hvb] at hvMarkSome
    have hvYoung : isYoungObj s v = true := by
      simp [isYoungObj, hvAlloc, hvMarkSome]
    have hScanned : hasScannedEdge s.heap u v = true :=
      (hasScannedEdge_iff s.heap u v).mpr
        ⟨objU, huObj, mem_scannedChildren_of_maskSound (hInv.maskSound u objU huObj) hEdge⟩
    unfold minorSurvives at huSurv
    rw [getElem?_map_range s.heap.length _ huLt] at huSurv
    simp only [Option.some.injEq, Bool.or_eq_true, decide_eq_true_eq] at huSurv
    rcases huSurv with huOld | huYoungMarked
    · simp only [isOldObj, Bool.and_eq_true, decide_eq_true_eq] at huOld
      have huInRem : u ∈ s.remset :=
        hInv.oldToYoung u objU v huObj huOld.2 hEdge hvMarkSome
      have hvInit : (minorInitYoungMarks s roots)[v]? = some true := by
        unfold minorInitYoungMarks
        rw [getElem?_map_range s.heap.length _ hvLt]
        simp only [Option.some.injEq, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true]
        exact ⟨hvYoung, Or.inr ⟨u, huInRem, hScanned⟩⟩
      have hvMarked : (minorYoungMarkClosure s roots)[v]? = some true :=
        iterStep_mono
          (fun m _ => minorYoungMarkStep_length s m)
          (fun m hm i hi => minorYoungMarkStep_mono s m hm i hi)
          s.heap.length
          (minorInitYoungMarks_length s roots)
          hvInit
      simp [hvMarked]
    · have huYoung : isYoungObj s u = true :=
        minorYoungMarkClosure_isYoung s roots u huYoungMarked
      have hStepV : (minorYoungMarkStep s (minorYoungMarkClosure s roots))[v]? = some true := by
        unfold minorYoungMarkStep
        rw [getElem?_map_range s.heap.length _ hvLt]
        simp only [Option.some.injEq, Bool.or_eq_true, Bool.and_eq_true,
          List.any_eq_true, List.mem_range, decide_eq_true_eq]
        exact Or.inr ⟨hvYoung, u, huLt, ⟨huYoungMarked, huYoung⟩, hScanned⟩
      rw [minorYoungMarkClosure_fixpoint s roots] at hStepV
      simp [hStepV]
  · rw [hvb] at hvMarkSome
    have hvOld : isOldObj s v = true := by
      simp [isOldObj, hvAlloc, hvMarkSome]
    simp [hvOld]

private theorem minorSurvives_of_reachable (s : GcState) (roots : List ObjId)
    (hInv : GenHeapInv s) {oid : ObjId} (hReach : Reachable s.heap roots oid) :
    (minorSurvives s roots)[oid]? = some true := by
  induction hReach with
  | root hr hObj =>
    rename_i r obj
    have hrLt : r < s.heap.length := lt_len_of_getElem?_some hObj
    have hrMarkLt : r < s.markBits.length := hInv.markLen ▸ hrLt
    have hrAlloc : isAllocated s.heap r = true := (isAllocated_iff s.heap r).mpr ⟨obj, hObj⟩
    have hrMarkSome : s.markBits[r]? = some (s.markBits[r]) :=
      List.getElem?_eq_getElem hrMarkLt
    unfold minorSurvives
    rw [getElem?_map_range s.heap.length _ hrLt]
    simp only [Option.some.injEq]
    cases hrb : s.markBits[r]
    · rw [hrb] at hrMarkSome
      have hrYoung : isYoungObj s r = true := by simp [isYoungObj, hrAlloc, hrMarkSome]
      have hrInit : (minorInitYoungMarks s roots)[r]? = some true := by
        unfold minorInitYoungMarks
        rw [getElem?_map_range s.heap.length _ hrLt]
        simp [hrYoung, hr]
      have hrMarked : (minorYoungMarkClosure s roots)[r]? = some true :=
        iterStep_mono
          (fun m _ => minorYoungMarkStep_length s m)
          (fun m hm i hi => minorYoungMarkStep_mono s m hm i hi)
          s.heap.length
          (minorInitYoungMarks_length s roots)
          hrInit
      simp [hrMarked]
    · rw [hrb] at hrMarkSome
      have hrOld : isOldObj s r = true := by simp [isOldObj, hrAlloc, hrMarkSome]
      simp [hrOld]
  | step _ hObjU hEdge _ ih =>
    exact minorSurvives_edge_closed s roots hInv ih hObjU hEdge

/-- **Sticky Minor GC Soundness (`minorGc_sound`)**:
    Under `GenHeapInv s`, `minorGcCollect` NEVER sweeps or corrupts any object
    `Reachable` from `roots`, even though Old objects outside `remset` are never
    rescanned and objects `≤ 40` words are scanned strictly via their 40-bit masks. -/
theorem minorGc_sound (s : GcState) (roots : List ObjId) (oid : ObjId)
    (hInv : GenHeapInv s) (hReach : Reachable s.heap roots oid) :
    (minorGcCollect s roots).heap[oid]? = s.heap[oid]? := by
  rcases hReach.allocated with ⟨obj, hObj⟩
  exact sweepHeap_eq_of_keep hObj (minorSurvives_of_reachable s roots hInv hReach)

/-- **Sticky Minor GC Preserves `GenHeapInv` (`minorGc_preserves_inv`)**:
    After `minorGcCollect`, all surviving objects are promoted to the Old generation
    (`markBits = true`), `remset` is emptied, and `GenHeapInv` holds unconditionally. -/
theorem minorGc_preserves_inv (s : GcState) (roots : List ObjId)
    (hInv : GenHeapInv s) :
    GenHeapInv (minorGcCollect s roots) := by
  refine
    { markLen     := by simp [minorGcCollect, minorSurvives_length, sweepHeap_length]
      remBitLen   := by simp [minorGcCollect, sweepHeap_length]
      validPtrs   := ?_
      maskSound   := ?_
      remsetSync  := fun u => by simp [minorGcCollect, getElem?_replicate_false_ne_true]
      remsetValid := fun _ h => by simp [minorGcCollect] at h
      remsetNodup := List.Pairwise.nil
      oldToYoung  := ?_ }
  · intro u objU v hu hEdge
    rcases sweepHeap_some_some_iff.mp hu with ⟨huSurv, huOrig⟩
    have hvSurv := minorSurvives_edge_closed s roots hInv huSurv huOrig hEdge
    rcases hInv.validPtrs u objU v huOrig hEdge with ⟨objV, hvOrig⟩
    exact ⟨objV, sweepHeap_some_some_iff.mpr ⟨hvSurv, hvOrig⟩⟩
  · intro u objU hu
    exact hInv.maskSound u objU (sweepHeap_some_some_iff.mp hu).2
  · intro u objU v hu _ hEdge hYoung
    rcases sweepHeap_some_some_iff.mp hu with ⟨huSurv, huOrig⟩
    have hvSurv := minorSurvives_edge_closed s roots hInv huSurv huOrig hEdge
    simp only [minorGcCollect] at hYoung
    rw [hvSurv] at hYoung
    cases hYoung

/-- **Sticky Minor GC Preserves Exact Graph Reachability (`minorGc_reachable_iff`)**. -/
theorem minorGc_reachable_iff (s : GcState) (roots : List ObjId) (oid : ObjId)
    (hInv : GenHeapInv s) :
    Reachable (minorGcCollect s roots).heap roots oid ↔ Reachable s.heap roots oid := by
  constructor
  · exact reachable_of_sweepHeap
  · intro hReach
    induction hReach with
    | root hr hObj =>
      have hEq := minorGc_sound s roots _ hInv (Reachable.root hr hObj)
      exact Reachable.root hr (hEq.trans hObj)
    | step hReachU hObjU hEdge hObjV ih =>
      have hEqU := minorGc_sound s roots _ hInv hReachU
      have hEqV := minorGc_sound s roots _ hInv (Reachable.step hReachU hObjU hEdge hObjV)
      exact Reachable.step ih (hEqU.trans hObjU) hEdge (hEqV.trans hObjV)

/-! ### Missing Write-Barrier Unsoundness Counterexample (`missing_write_barrier_unsound`) -/

/-- Pre-mutation 2-object generational heap:
    - `oid 0`: Old-generation mutable `Cell` (`markBit = true`), promoted by a prior Minor GC;
    - `oid 1`: Newly allocated Young immutable scalar box (`markBit = false`). -/
def wbCounterexamplePreState : GcState :=
  let (s1, _) := gcAllocCell emptyGcState (.ptr none)
  let sOld    := minorGcCollect s1 [0]
  (gcAllocImmutable sOld (some 0) [.scalar 42]).1

/-- State after mutating Old `Cell` `0` to point to Young object `1` WITHOUT `gc_write_barrier`. -/
def wbCounterexampleBadState : GcState :=
  rawStoreNoBarrier wbCounterexamplePreState 0 0 (.ptr (some 1))

/-- State after mutating Old `Cell` `0` to point to Young object `1` WITH `gcWriteBarrierStore`. -/
def wbCounterexampleGoodState : GcState :=
  gcWriteBarrierStore wbCounterexamplePreState 0 0 (.ptr (some 1))

/-- **Necessity of the Generational Write Barrier (`missing_write_barrier_unsound`)**:
    1. Before the raw mutation, `wbCounterexamplePreState` satisfies `GenHeapInv`;
    2. After `rawStoreNoBarrier`, Young object `1` IS live (`Reachable ... [0] 1`) from root `0`;
    3. Yet `minorGcCollect` erroneously sweeps live Young object `1` to `none`
       (**Use-After-Free**), whereas `gcWriteBarrierStore` preserves object `1` intact! -/
theorem missing_write_barrier_unsound :
    GenHeapInv wbCounterexamplePreState ∧
    Reachable wbCounterexampleBadState.heap [0] 1 ∧
    (minorGcCollect wbCounterexampleBadState [0]).heap[1]? = some none ∧
    (minorGcCollect wbCounterexampleGoodState [0]).heap[1]? = wbCounterexampleGoodState.heap[1]? := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · have hCellInv : GenHeapInv (gcAllocCell emptyGcState (.ptr none)).1 :=
      gcAllocCell_preserves_inv emptyGcState (.ptr none) emptyGcState_inv (fun _ h => by cases h)
    have hOldInv : GenHeapInv (minorGcCollect (gcAllocCell emptyGcState (.ptr none)).1 [0]) :=
      minorGc_preserves_inv _ [0] hCellInv
    exact gcAllocImmutable_preserves_inv _ (some 0) [.scalar 42] hOldInv
      ⟨fun _ _ => by decide, fun idx _ hGet => by cases idx <;> simp at hGet⟩
      (fun _ hv => by simp at hv)
  · have hRoot0 : Reachable wbCounterexampleBadState.heap [0] 0 :=
      Reachable.root
        (r := 0)
        (obj := { hdrMask := some 1, mutable := true, words := [.ptr (some 1)] })
        (List.mem_cons_self ..)
        rfl
    exact Reachable.step
      (u := 0) (v := 1)
      (objU := { hdrMask := some 1, mutable := true, words := [.ptr (some 1)] })
      (objV := { hdrMask := some 0, mutable := false, words := [.scalar 42] })
      hRoot0
      rfl
      (List.mem_cons_self ..)
      rfl

/-! ### Full Major GC Soundness, Completeness & Invariant Preservation -/

private theorem majorInitMarks_length (heap : List (Option HeapObj)) (roots : List ObjId) :
    (majorInitMarks heap roots).length = heap.length := by
  simp [majorInitMarks]

private theorem majorMarkStep_length (heap : List (Option HeapObj)) (m : List Bool) :
    (majorMarkStep heap m).length = heap.length := by
  simp [majorMarkStep]

private theorem majorMarkStep_mono (heap : List (Option HeapObj)) (m : List Bool)
    (hm : m.length = heap.length) (i : Nat) (hi : m[i]? = some true) :
    (majorMarkStep heap m)[i]? = some true := by
  have hiLt : i < heap.length := hm ▸ lt_len_of_getElem?_some hi
  unfold majorMarkStep
  rw [getElem?_map_range heap.length _ hiLt]
  simp [hi]

private theorem majorMarkClosure_length (heap : List (Option HeapObj)) (roots : List ObjId) :
    (majorMarkClosure heap roots).length = heap.length :=
  iterStep_length (fun m _ => majorMarkStep_length heap m)
    heap.length (majorInitMarks_length heap roots)

private theorem majorMarkClosure_fixpoint (heap : List (Option HeapObj)) (roots : List ObjId) :
    majorMarkStep heap (majorMarkClosure heap roots) = majorMarkClosure heap roots :=
  iterStep_fixpoint
    (fun m _ => majorMarkStep_length heap m)
    (fun m hm i hi => majorMarkStep_mono heap m hm i hi)
    (majorInitMarks_length heap roots)

private theorem majorMarkClosure_edge_closed (s : GcState) (roots : List ObjId)
    (hInv : GenHeapInv s) {u v : ObjId} {objU : HeapObj}
    (huMark : (majorMarkClosure s.heap roots)[u]? = some true)
    (huObj : s.heap[u]? = some (some objU))
    (hEdge : Word.ptr (some v) ∈ objU.words) :
    (majorMarkClosure s.heap roots)[v]? = some true := by
  rcases hInv.validPtrs u objU v huObj hEdge with ⟨objV, hvObj⟩
  have hvLt : v < s.heap.length := lt_len_of_getElem?_some hvObj
  have huLt : u < s.heap.length := lt_len_of_getElem?_some huObj
  have hvAlloc : isAllocated s.heap v = true := (isAllocated_iff s.heap v).mpr ⟨objV, hvObj⟩
  have hScanned : hasScannedEdge s.heap u v = true :=
    (hasScannedEdge_iff s.heap u v).mpr
      ⟨objU, huObj, mem_scannedChildren_of_maskSound (hInv.maskSound u objU huObj) hEdge⟩
  have hStepV : (majorMarkStep s.heap (majorMarkClosure s.heap roots))[v]? = some true := by
    unfold majorMarkStep
    rw [getElem?_map_range s.heap.length _ hvLt]
    simp only [Option.some.injEq, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, List.mem_range, decide_eq_true_eq]
    exact Or.inr ⟨hvAlloc, u, huLt, huMark, hScanned⟩
  rwa [majorMarkClosure_fixpoint s.heap roots] at hStepV

private theorem majorMarkClosure_of_reachable (s : GcState) (roots : List ObjId)
    (hInv : GenHeapInv s) {oid : ObjId} (hReach : Reachable s.heap roots oid) :
    (majorMarkClosure s.heap roots)[oid]? = some true := by
  induction hReach with
  | root hr hObj =>
    rename_i r obj
    have hrLt : r < s.heap.length := lt_len_of_getElem?_some hObj
    have hrAlloc : isAllocated s.heap r = true := (isAllocated_iff s.heap r).mpr ⟨obj, hObj⟩
    have hrInit : (majorInitMarks s.heap roots)[r]? = some true := by
      unfold majorInitMarks
      rw [getElem?_map_range s.heap.length _ hrLt]
      simp [hr, hrAlloc]
    exact iterStep_mono
      (fun m _ => majorMarkStep_length s.heap m)
      (fun m hm i hi => majorMarkStep_mono s.heap m hm i hi)
      s.heap.length
      (majorInitMarks_length s.heap roots)
      hrInit
  | step _ hObjU hEdge _ ih =>
    exact majorMarkClosure_edge_closed s roots hInv ih hObjU hEdge

private theorem reachable_of_majorMarkClosure (heap : List (Option HeapObj)) (roots : List ObjId) :
    ∀ (oid : ObjId), (majorMarkClosure heap roots)[oid]? = some true → Reachable heap roots oid := by
  unfold majorMarkClosure
  apply iterStep_inv
    (n := heap.length)
    (P := fun oid => Reachable heap roots oid)
    (hStepLen := fun m _ => majorMarkStep_length heap m)
  · intro m _ hPrev v hv
    have hvLt : v < heap.length := by
      have h := lt_len_of_getElem?_some hv
      simpa [majorMarkStep] using h
    unfold majorMarkStep at hv
    rw [getElem?_map_range heap.length _ hvLt] at hv
    simp only [Option.some.injEq, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, List.mem_range, decide_eq_true_eq] at hv
    rcases hv with hAlready | ⟨hvAlloc, u, _, huMark, hScanned⟩
    · exact hPrev v hAlready
    · rcases (isAllocated_iff heap v).mp hvAlloc with ⟨objV, hvObj⟩
      rcases (hasScannedEdge_iff heap u v).mp hScanned with ⟨objU, huObj, hvChild⟩
      exact Reachable.step (hPrev u huMark) huObj (mem_words_of_mem_scannedChildren hvChild) hvObj
  · exact majorInitMarks_length heap roots
  · intro r hr
    have hrLt : r < heap.length := by
      have h := lt_len_of_getElem?_some hr
      simpa [majorInitMarks] using h
    unfold majorInitMarks at hr
    rw [getElem?_map_range heap.length _ hrLt] at hr
    simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases (isAllocated_iff heap r).mp hr.2 with ⟨obj, hObj⟩
    exact Reachable.root hr.1 hObj

/-- **Full Major GC Soundness (`majorGc_sound`)**:
    Under `GenHeapInv s`, `majorGcCollect` preserves every `Reachable` object
    identically at its `ObjId`. -/
theorem majorGc_sound (s : GcState) (roots : List ObjId) (oid : ObjId)
    (hInv : GenHeapInv s) (hReach : Reachable s.heap roots oid) :
    (majorGcCollect s roots).heap[oid]? = s.heap[oid]? := by
  rcases hReach.allocated with ⟨obj, hObj⟩
  exact sweepHeap_eq_of_keep hObj (majorMarkClosure_of_reachable s roots hInv hReach)

/-- **Full Major GC Exact Completeness (`majorGc_complete`)**:
    Under `GenHeapInv s`, an object slot remains live after `majorGcCollect`
    if and only if it was `Reachable` from `roots` (zero memory leaks of
    unreachable cycles or floating Old-generation garbage). -/
theorem majorGc_complete (s : GcState) (roots : List ObjId) (oid : ObjId)
    (hInv : GenHeapInv s) :
    (∃ obj, (majorGcCollect s roots).heap[oid]? = some (some obj)) ↔
      Reachable s.heap roots oid := by
  constructor
  · rintro ⟨obj, hSweep⟩
    rcases sweepHeap_some_some_iff.mp hSweep with ⟨hMarked, _⟩
    exact reachable_of_majorMarkClosure s.heap roots oid hMarked
  · intro hReach
    rcases hReach.allocated with ⟨obj, hObj⟩
    exact ⟨obj, (majorGc_sound s roots oid hInv hReach).trans hObj⟩

/-- **Full Major GC Preserves `GenHeapInv` (`majorGc_preserves_inv`)**. -/
theorem majorGc_preserves_inv (s : GcState) (roots : List ObjId)
    (hInv : GenHeapInv s) :
    GenHeapInv (majorGcCollect s roots) := by
  refine
    { markLen     := by simp [majorGcCollect, majorMarkClosure_length, sweepHeap_length]
      remBitLen   := by simp [majorGcCollect, sweepHeap_length]
      validPtrs   := ?_
      maskSound   := ?_
      remsetSync  := fun u => by simp [majorGcCollect, getElem?_replicate_false_ne_true]
      remsetValid := fun _ h => by simp [majorGcCollect] at h
      remsetNodup := List.Pairwise.nil
      oldToYoung  := ?_ }
  · intro u objU v hu hEdge
    rcases sweepHeap_some_some_iff.mp hu with ⟨huMark, huOrig⟩
    have hvMark := majorMarkClosure_edge_closed s roots hInv huMark huOrig hEdge
    rcases hInv.validPtrs u objU v huOrig hEdge with ⟨objV, hvOrig⟩
    exact ⟨objV, sweepHeap_some_some_iff.mpr ⟨hvMark, hvOrig⟩⟩
  · intro u objU hu
    exact hInv.maskSound u objU (sweepHeap_some_some_iff.mp hu).2
  · intro u objU v hu _ hEdge hYoung
    rcases sweepHeap_some_some_iff.mp hu with ⟨huMark, huOrig⟩
    have hvMark := majorMarkClosure_edge_closed s roots hInv huMark huOrig hEdge
    simp only [majorGcCollect] at hYoung
    rw [hvMark] at hYoung
    cases hYoung

/-- **Full Major GC Preserves Exact Graph Reachability (`majorGc_reachable_iff`)**. -/
theorem majorGc_reachable_iff (s : GcState) (roots : List ObjId) (oid : ObjId)
    (hInv : GenHeapInv s) :
    Reachable (majorGcCollect s roots).heap roots oid ↔ Reachable s.heap roots oid := by
  constructor
  · exact reachable_of_sweepHeap
  · intro hReach
    induction hReach with
    | root hr hObj =>
      have hEq := majorGc_sound s roots _ hInv (Reachable.root hr hObj)
      exact Reachable.root hr (hEq.trans hObj)
    | step hReachU hObjU hEdge hObjV ih =>
      have hEqU := majorGc_sound s roots _ hInv hReachU
      have hEqV := majorGc_sound s roots _ hInv (Reachable.step hReachU hObjU hEdge hObjV)
      exact Reachable.step ih (hEqU.trans hObjU) hEdge (hEqV.trans hObjV)

theorem minorGc_survivor_isOld (s : GcState) (roots : List ObjId) {object : ObjId} {value : HeapObj}
    (alive : (minorGcCollect s roots).heap[object]? = some (some value)) :
    isOldObj (minorGcCollect s roots) object = true := by
  have marked := (sweepHeap_some_some_iff.mp alive).1
  have allocated : isAllocated (minorGcCollect s roots).heap object = true :=
    (isAllocated_iff _ _).mpr ⟨value, alive⟩
  rw [isOldObj, allocated]
  simp [minorGcCollect, marked]

theorem majorGc_survivor_isOld (s : GcState) (roots : List ObjId) {object : ObjId} {value : HeapObj}
    (alive : (majorGcCollect s roots).heap[object]? = some (some value)) :
    isOldObj (majorGcCollect s roots) object = true := by
  have marked := (sweepHeap_some_some_iff.mp alive).1
  have allocated : isAllocated (majorGcCollect s roots).heap object = true :=
    (isAllocated_iff _ _).mpr ⟨value, alive⟩
  rw [isOldObj, allocated]
  simp [majorGcCollect, marked]

/-! ## Part 5: Exact LP64 Byte-Offset + Unboxed-ADT `codegen.sdr` GC Mask Verifier -/

/-- Emitted GC allocation strategy for a concrete ADT constructor in `src/codegen.sdr`. -/
inductive VariantGcMaskSpec where
  | staticNullary        : VariantGcMaskSpec
  | nullPointer          : VariantGcMaskSpec
  | unboxedValue         : VariantGcMaskSpec
  | exactMask            : Nat → VariantGcMaskSpec
  | exactTaglessMask     : Nat → VariantGcMaskSpec
  | exactWideMask        : List Nat → VariantGcMaskSpec
  | exactTaglessWideMask : List Nat → VariantGcMaskSpec
  | conservative         : VariantGcMaskSpec
  | taglessConservative  : VariantGcMaskSpec
  deriving Repr, BEq, DecidableEq

/-- Per-ADT emitted GC mask table exported into `(gc-masks ...)` in `.sdrcore`. -/
structure AdtGcMaskSpec where
  adtName   : Ident
  isCStruct : Bool := false
  variants  : List (Nat × VariantGcMaskSpec)
  deriving Repr, BEq

private def abiAlignUp (offset align : Nat) : Nat :=
  if align ≤ 1 then offset
  else
    let rem := offset % align
    if rem == 0 then offset else offset + (align - rem)

def abiCStructAdts (specs : List AdtGcMaskSpec) : List Ident :=
  (specs.filter (·.isCStruct)).map (·.adtName)

/-- Single flat leaf inside an overlapping tagged-union payload decomposition. -/
inductive AbiOverlapLeaf where
  | ptr
  | scalar (sz al : Nat)
  deriving DecidableEq, Repr

/-- Cached LP64 layout summary for a single unboxed ADT, computed once bottom-up
    so shared multi-variant DAGs (`S0..S30`) run in polynomial/linear time rather
    than re-expanding shared children exponentially. -/
structure AbiUnboxedEntry where
  flatFields           : List Ty
  size                 : Nat
  align                : Nat
  ptrOffsets           : List Nat
  isNoscan             : Bool
  isZst                : Bool
  nullNicheBounds      : Option (Nat × Nat)
  scalarNicheCard      : Option Nat
  fieldNicheBounds     : Option (Nat × Nat)
  isTransparentCStruct : Bool
  overlapLeaves        : Option (List AbiOverlapLeaf)
  deriving BEq, Repr

abbrev AbiLayoutCache := List (Ident × AbiUnboxedEntry)

def abiLookupCache (cache : AbiLayoutCache) (nm : Ident) : Option AbiUnboxedEntry :=
  (cache.find? (·.1 == nm)).map Prod.snd

private def abiOverlapAddScalar (sz al : Nat) (st : Nat × Nat × Nat × Bool) : Nat × Nat × Nat × Bool :=
  let (ptrs, off, maxAl, ovf) := st
  if ovf then st
  else
    let aligned := abiAlignUp off al
    let nextOff := aligned + sz
    let nextAl := max maxAl al
    (ptrs, nextOff, nextAl, nextOff > 32)

private def abiOverlapAddPtr (st : Nat × Nat × Nat × Bool) : Nat × Nat × Nat × Bool :=
  let (ptrs, off, maxAl, ovf) := st
  if ovf then st
  else
    let nextP := ptrs + 1
    (nextP, off, maxAl, nextP > 4)

private def abiEvalOverlapLeaves (ls : List AbiOverlapLeaf) : Nat × Nat × Nat × Bool :=
  ls.foldl (fun st leaf =>
    match leaf with
    | .ptr => abiOverlapAddPtr st
    | .scalar sz al => abiOverlapAddScalar sz al st) (0, 0, 1, false)

private def abiIsZstCached (unboxedSet : List Ident) (cache : AbiLayoutCache) : Ty → Option Bool
  | .void => some true
  | .adt n =>
    if !(unboxedSet.contains n) then some false
    else (abiLookupCache cache n).map (·.isZst)
  | _ => some false

private def abiAllZstFieldsCached (unboxedSet : List Ident) (cache : AbiLayoutCache) :
    List Ty → Option Bool
  | [] => some true
  | t :: ts => do
    let z ← abiIsZstCached unboxedSet cache t
    if !z then some false
    else abiAllZstFieldsCached unboxedSet cache ts

private def abiNullNicheBoundsCached (unboxedSet : List Ident) (cache : AbiLayoutCache) :
    Ty → Option (Option (Nat × Nat))
  | .ptr => some (some (0, 0))
  | .str | .foreignPtr | .atomicInt
  | .fn _ _ _
  | .cell _ | .mutArray _ | .immArray _ | .mvar _ | .chan _ | .task _ | .actor _ => some (some (1, 15))
  | .adt n =>
    if !(unboxedSet.contains n) then some (some (1, 15))
    else (abiLookupCache cache n).map (·.nullNicheBounds)
  | _ => some none

private def abiManagedFieldNicheBoundsCached (unboxedSet : List Ident) (cache : AbiLayoutCache)
    (t : Ty) : Option (Option (Nat × Nat)) :=
  (abiNullNicheBoundsCached unboxedSet cache t).map fun
    | some (base, mx) => if base ≥ 1 && mx ≤ 15 then some (base, mx) else none
    | none => none

private def abiFindManagedNicheInListCached (unboxedSet : List Ident) (cache : AbiLayoutCache) :
    List Ty → Option (Option (Nat × Nat))
  | [] => some none
  | t :: ts => do
    match ← abiManagedFieldNicheBoundsCached unboxedSet cache t with
    | some b => some (some b)
    | none => abiFindManagedNicheInListCached unboxedSet cache ts

private def abiScalarNicheCardCached (unboxedSet : List Ident) (cache : AbiLayoutCache) :
    Ty → Option (Option Nat)
  | .bool => some (some 2)
  | .adt n =>
    if !(unboxedSet.contains n) then some none
    else (abiLookupCache cache n).map (·.scalarNicheCard)
  | _ => some none

private def abiFieldNicheBoundsCached (unboxedSet : List Ident) (cache : AbiLayoutCache) :
    Ty → Option (Option (Nat × Nat))
  | .tuple es => abiFindManagedNicheInListCached unboxedSet cache es
  | .adt n =>
    if !(unboxedSet.contains n) then some none
    else (abiLookupCache cache n).map (·.fieldNicheBounds)
  | _ => some none

private def abiIsTransparentCStructCached (unboxedSet cstructSet : List Ident) (cache : AbiLayoutCache) :
    Ty → Option Bool
  | .adt n =>
    if cstructSet.contains n then some true
    else if !(unboxedSet.contains n) then some false
    else (abiLookupCache cache n).map (·.isTransparentCStruct)
  | _ => some false

mutual
/-- Cached fail-closed LP64 `(byteSize, abiAlign)` layout: recurses structurally on
    tuples only and looks up unboxed ADTs in `cache` in O(1), returning `none` if an
    `unboxedSet` ADT is absent from `cache`. -/
def abiTypeSizeAlignCached (unboxedSet : List Ident) (cache : AbiLayoutCache) : Ty → Option (Nat × Nat)
  | .void => some (1, 1)
  | .bool => some (1, 1)
  | .char => some (1, 1)
  | .int => some (8, 8)
  | .float32 => some (4, 4)
  | .int64 => some (8, 8)
  | .float => some (8, 8)
  | .simd128 _ => some (16, 8)
  | .simd256 _ => some (32, 8)
  | .tuple elems => abiStructSizeAlignCached unboxedSet cache elems
  | .adt n =>
    if !(unboxedSet.contains n) then some (8, 8)
    else (abiLookupCache cache n).map (fun e => (e.size, e.align))
  | _ => some (8, 8)
termination_by ty => (sizeOf ty, 2)

def abiStructSizeAlignCached (unboxedSet : List Ident) (cache : AbiLayoutCache) (elems : List Ty) :
    Option (Nat × Nat) :=
  if elems.isEmpty then some (0, 1)
  else
    match abiStructFieldsLoopCached unboxedSet cache elems 0 1 with
    | some (endOff, maxAl) => some (abiAlignUp endOff maxAl, maxAl)
    | none => none
termination_by (sizeOf elems, 1)

def abiStructFieldsLoopCached (unboxedSet : List Ident) (cache : AbiLayoutCache)
    (list : List Ty) (off maxAl : Nat) : Option (Nat × Nat) :=
  match list with
  | [] => some (off, maxAl)
  | el :: rest =>
    match abiTypeSizeAlignCached unboxedSet cache el with
    | none => none
    | some (sz, al) =>
      let aligned := abiAlignUp off al
      let maxAl' := if al > maxAl then al else maxAl
      abiStructFieldsLoopCached unboxedSet cache rest (aligned + sz) maxAl'
termination_by (sizeOf list, 0)
end

mutual
/-- Cached fail-closed GC pointer byte offsets for a value at `offset`. -/
def abiTypePtrOffsetsCached (unboxedSet : List Ident) (cache : AbiLayoutCache) :
    Ty → Nat → Option (List Nat)
  | .void, _ | .bool, _ | .char, _ | .int, _ | .int64, _ | .float, _ | .float32, _
  | .simd128 _, _ | .simd256 _, _ => some []
  | .tuple fields, offset => abiFieldPtrOffsetsCached unboxedSet cache fields offset
  | .adt name, offset =>
    if !(unboxedSet.contains name) then some [offset]
    else (abiLookupCache cache name).map (fun e => e.ptrOffsets.map (· + offset))
  | _, offset => some [offset]
termination_by ty _ => (sizeOf ty, 1)

def abiFieldPtrOffsetsCached (unboxedSet : List Ident) (cache : AbiLayoutCache) :
    List Ty → Nat → Option (List Nat)
  | [], _ => some []
  | field :: fields, offset =>
    match abiTypeSizeAlignCached unboxedSet cache field with
    | none => none
    | some (size, alignment) =>
      let start := abiAlignUp offset alignment
      match abiTypePtrOffsetsCached unboxedSet cache field start,
            abiFieldPtrOffsetsCached unboxedSet cache fields (start + size) with
      | some xs, some ys => some (xs ++ ys)
      | _, _ => none
termination_by fields _ => (sizeOf fields, 0)
end

mutual
/-- Outer `none`: child unboxed ADT not in `cache` yet (defer to later pass).
    Inner `none`: leaf count exceeds 32 (cannot fit in a 32B overlapping tagged union). -/
private def abiCollectOverlapLeavesCached (unboxedSet : List Ident) (cache : AbiLayoutCache) :
    Ty → Option (Option (List AbiOverlapLeaf))
  | .void => some (some [.scalar 1 1])
  | .bool => some (some [.scalar 1 1])
  | .char => some (some [.scalar 1 1])
  | .float32 => some (some [.scalar 4 4])
  | .int => some (some [.scalar 8 8])
  | .int64 => some (some [.scalar 8 8])
  | .float => some (some [.scalar 8 8])
  | .simd128 _ => some (some [.scalar 16 8])
  | .simd256 _ => some (some [.scalar 32 8])
  | .tuple es => abiCollectOverlapLeavesListCached unboxedSet cache es
  | .adt n =>
    if !(unboxedSet.contains n) then some (some [.ptr])
    else (abiLookupCache cache n).map (·.overlapLeaves)
  | _ => some (some [.ptr])
termination_by ty => (sizeOf ty, 1)

private def abiCollectOverlapLeavesListCached (unboxedSet : List Ident) (cache : AbiLayoutCache) :
    List Ty → Option (Option (List AbiOverlapLeaf))
  | [] => some (some [])
  | t :: ts => do
    let l1 ← abiCollectOverlapLeavesCached unboxedSet cache t
    let l2 ← abiCollectOverlapLeavesListCached unboxedSet cache ts
    match l1, l2 with
    | some xs, some ys =>
      if xs.length + ys.length > 32 then some none else some (some (xs ++ ys))
    | _, _ => some none
termination_by ts => (sizeOf ts, 0)
end

private def abiFinalizeEntry (unboxedSet : List Ident) (cache : AbiLayoutCache)
    (flatFields : List Ty) (isZst : Bool) (nullNicheBounds : Option (Nat × Nat))
    (scalarNicheCard : Option Nat) (fieldNicheBounds : Option (Nat × Nat))
    (isTransparentCStruct : Bool) :
    Option AbiUnboxedEntry := do
  let (sz, al) ← abiStructSizeAlignCached unboxedSet cache flatFields
  let ptrs ← abiFieldPtrOffsetsCached unboxedSet cache flatFields 0
  let leavesOpt ← abiCollectOverlapLeavesListCached unboxedSet cache flatFields
  return {
    flatFields := flatFields,
    size := sz,
    align := al,
    ptrOffsets := ptrs,
    isNoscan := ptrs.isEmpty,
    isZst := isZst,
    nullNicheBounds := nullNicheBounds,
    scalarNicheCard := scalarNicheCard,
    fieldNicheBounds := fieldNicheBounds,
    isTransparentCStruct := isTransparentCStruct,
    overlapLeaves := leavesOpt
  }

private def abiComputeEntryFromCache (adts : List AdtDef) (unboxedSet cstructSet : List Ident)
    (cache : AbiLayoutCache) (adtName : Ident) : Option AbiUnboxedEntry := do
  if !(unboxedSet.contains adtName) then none
  else
    let adt ← adts.find? (·.name == adtName)
    let isC := cstructSet.contains adtName
    match adt.variants with
    | [vinfo] =>
      if vinfo.fields.isEmpty then
        if isC then none
        else some {
          flatFields := [.void],
          size := 1,
          align := 1,
          ptrOffsets := [],
          isNoscan := true,
          isZst := true,
          nullNicheBounds := none,
          scalarNicheCard := none,
          fieldNicheBounds := none,
          isTransparentCStruct := false,
          overlapLeaves := some [.scalar 1 1]
        }
      else
        match vinfo.fields with
        | [inner] =>
          if isC then
            abiFinalizeEntry unboxedSet cache [inner] false none none none true
          else
            let zst ← abiIsZstCached unboxedSet cache inner
            let ptrNiche ← abiNullNicheBoundsCached unboxedSet cache inner
            let scCard ← abiScalarNicheCardCached unboxedSet cache inner
            let fldNiche ← abiFieldNicheBoundsCached unboxedSet cache inner
            let transpC ← abiIsTransparentCStructCached unboxedSet cstructSet cache inner
            abiFinalizeEntry unboxedSet cache [inner] zst ptrNiche scCard fldNiche transpC
        | fts =>
          let fldNiche ←
            if isC then some none
            else abiFindManagedNicheInListCached unboxedSet cache fts
          abiFinalizeEntry unboxedSet cache fts false none none fldNiche isC
    | vs =>
      if isC || vs.length < 2 || vs.length > 256 then none
      else
        let rec splitZst : List VariantDef → Option (List VariantDef × Nat)
          | [] => some ([], 0)
          | v :: rest => do
            let z ← abiAllZstFieldsCached unboxedSet cache v.fields
            let (nonZ, zCnt) ← splitZst rest
            if z then some (nonZ, zCnt + 1) else some (v :: nonZ, zCnt)
        let (nonEmpty, nullCnt) ← splitZst vs
        match nonEmpty with
        | [] =>
          let scCard := if vs.length < 256 then some vs.length else none
          some {
            flatFields := [.char],
            size := 1,
            align := 1,
            ptrOffsets := [],
            isNoscan := true,
            isZst := false,
            nullNicheBounds := none,
            scalarNicheCard := scCard,
            fieldNicheBounds := none,
            isTransparentCStruct := false,
            overlapLeaves := some [.scalar 1 1]
          }
        | [vOnly] =>
          if nullCnt == 0 then
            abiFinalizeEntry unboxedSet cache (.char :: vOnly.fields) false none none none false
          else
            match vOnly.fields with
            | [t] =>
              match ← abiNullNicheBoundsCached unboxedSet cache t with
              | some (baseS, maxS) =>
                if baseS ≤ maxS && baseS + nullCnt - 1 ≤ maxS then
                  let nextMax := baseS + nullCnt - 1
                  let nextBounds := if baseS ≥ 1 && nextMax < 15 then some (nextMax + 1, 15) else none
                  abiFinalizeEntry unboxedSet cache [t] false nextBounds none none false
                else
                  match ← abiScalarNicheCardCached unboxedSet cache t with
                  | some card =>
                    if card ≥ 2 && card + nullCnt ≤ 256 then
                      let nextMax := card + nullCnt - 1
                      let nextCard := if nextMax < 255 then some (nextMax + 1) else none
                      some {
                        flatFields := [.char],
                        size := 1,
                        align := 1,
                        ptrOffsets := [],
                        isNoscan := true,
                        isZst := false,
                        nullNicheBounds := none,
                        scalarNicheCard := nextCard,
                        fieldNicheBounds := none,
                        isTransparentCStruct := false,
                        overlapLeaves := some [.scalar 1 1]
                      }
                    else
                      abiFinalizeEntry unboxedSet cache (.char :: [t]) false none none none false
                  | none =>
                    abiFinalizeEntry unboxedSet cache (.char :: [t]) false none none none false
              | none =>
                match ← abiScalarNicheCardCached unboxedSet cache t with
                | some card =>
                  if card ≥ 2 && card + nullCnt ≤ 256 then
                    let nextMax := card + nullCnt - 1
                    let nextCard := if nextMax < 255 then some (nextMax + 1) else none
                    some {
                      flatFields := [.char],
                      size := 1,
                      align := 1,
                      ptrOffsets := [],
                      isNoscan := true,
                      isZst := false,
                      nullNicheBounds := none,
                      scalarNicheCard := nextCard,
                      fieldNicheBounds := none,
                      isTransparentCStruct := false,
                      overlapLeaves := some [.scalar 1 1]
                    }
                  else
                    match ← abiFieldNicheBoundsCached unboxedSet cache t with
                    | some (baseS, maxS) =>
                      if baseS ≥ 1 && baseS ≤ maxS && baseS + nullCnt - 1 ≤ maxS then
                        let nextMax := baseS + nullCnt - 1
                        let nextFld := if nextMax < 15 then some (nextMax + 1, 15) else none
                        abiFinalizeEntry unboxedSet cache [t] false none none nextFld false
                      else
                        abiFinalizeEntry unboxedSet cache (.char :: [t]) false none none none false
                    | none =>
                      abiFinalizeEntry unboxedSet cache (.char :: [t]) false none none none false
                | none =>
                  match ← abiFieldNicheBoundsCached unboxedSet cache t with
                  | some (baseS, maxS) =>
                    if baseS ≥ 1 && baseS ≤ maxS && baseS + nullCnt - 1 ≤ maxS then
                      let nextMax := baseS + nullCnt - 1
                      let nextFld := if nextMax < 15 then some (nextMax + 1, 15) else none
                      abiFinalizeEntry unboxedSet cache [t] false none none nextFld false
                    else
                      abiFinalizeEntry unboxedSet cache (.char :: [t]) false none none none false
                  | none =>
                    abiFinalizeEntry unboxedSet cache (.char :: [t]) false none none none false
            | fts =>
              match ← abiFindManagedNicheInListCached unboxedSet cache fts with
              | some (baseS, maxS) =>
                if baseS ≥ 1 && baseS ≤ maxS && baseS + nullCnt - 1 ≤ maxS then
                  let nextMax := baseS + nullCnt - 1
                  let nextFld := if nextMax < 15 then some (nextMax + 1, 15) else none
                  abiFinalizeEntry unboxedSet cache fts false none none nextFld false
                else
                  abiFinalizeEntry unboxedSet cache (.char :: fts) false none none none false
              | none =>
                abiFinalizeEntry unboxedSet cache (.char :: fts) false none none none false
        | _ =>
          let rec evalVars (mp ms ma : Nat) : List VariantDef → Option (Nat × Nat × Nat)
            | [] => some (mp, ms, ma)
            | v :: rest => do
              let leavesOpt ← abiCollectOverlapLeavesListCached unboxedSet cache v.fields
              match leavesOpt with
              | none => none
              | some ls =>
                let (vp, vsOff, vsAl, vBad) := abiEvalOverlapLeaves ls
                if vBad then none
                else
                  let vSz := abiAlignUp vsOff vsAl
                  evalVars (max mp vp) (max ms vSz) (max ma vsAl) rest
          let (maxPtrs, maxScalarSz, maxScalarAl) ← evalVars 0 0 1 vs
          let scalarTys : List Ty :=
            if maxScalarSz == 0 then []
            else if maxScalarAl ≥ 8 then List.replicate ((maxScalarSz + 7) / 8) .int64
            else if maxScalarAl ≥ 4 then List.replicate ((maxScalarSz + 3) / 4) .float32
            else List.replicate maxScalarSz .char
          let flatFields := .char :: (List.replicate maxPtrs .ptr ++ scalarTys)
          abiFinalizeEntry unboxedSet cache flatFields false none none none false

/-- Bottom-up topological cache builder: resolves each acyclic unboxed ADT at most once
    in at most `unboxedSet.length` passes (terminating early when fixed point is reached).
    Any cyclic or invalid unboxed ADT remains absent from the cache (fail-closed). -/
def buildAbiLayoutCache (adts : List AdtDef) (unboxedSet cstructSet : List Ident) : AbiLayoutCache :=
  let rec loop : Nat → AbiLayoutCache → AbiLayoutCache
    | 0, cache => cache
    | rem + 1, cache =>
      let (nextCache, changed) :=
        unboxedSet.foldl (fun (acc, ch) nm =>
          if (abiLookupCache acc nm).isSome then (acc, ch)
          else
            match abiComputeEntryFromCache adts unboxedSet cstructSet acc nm with
            | some entry => ((nm, entry) :: acc, true)
            | none => (acc, ch)) (cache, false)
      if changed then loop rem nextCache else nextCache
  loop unboxedSet.length []

mutual
private def abiInlineUnboxRefs (unboxedSet : List Ident) : Ty → List Ident → List Ident
  | .adt n, acc =>
    if unboxedSet.contains n && !(acc.contains n) then n :: acc else acc
  | .tuple ts, acc => abiInlineUnboxRefsList unboxedSet ts acc
  | _, acc => acc

private def abiInlineUnboxRefsList (unboxedSet : List Ident) : List Ty → List Ident → List Ident
  | [], acc => acc
  | t :: ts, acc => abiInlineUnboxRefsList unboxedSet ts (abiInlineUnboxRefs unboxedSet t acc)
end

private def abiInlineDirectRefs (adts : List AdtDef) (unboxedSet : List Ident) (curr : Ident) :
    List Ident :=
  match adts.find? (·.name == curr) with
  | none => []
  | some ainfo =>
    ainfo.variants.foldl (fun acc vi => abiInlineUnboxRefsList unboxedSet vi.fields acc) []

private def abiInlineCycleLoop (adts : List AdtDef) (unboxedSet : List Ident) (target : Ident) :
    Nat → List Ident → List Ident → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | fuel + 1, curr :: rest, visited =>
    let refs := abiInlineDirectRefs adts unboxedSet curr
    if refs.contains target then true
    else
      let fresh := refs.filter (fun n => !(visited.contains n))
      abiInlineCycleLoop adts unboxedSet target fuel (fresh ++ rest) (fresh ++ visited)

/-- True iff `nm` transitively embeds itself by value through `unboxedSet` ADTs/tuples. -/
def abiHasInlineUnboxCycle (adts : List AdtDef) (unboxedSet : List Ident) (nm : Ident) : Bool :=
  abiInlineCycleLoop adts unboxedSet nm (adts.length + 1) [nm] []

def abiUnboxedAdts (specs : List AdtGcMaskSpec) : List Ident :=
  (specs.filter (fun spec =>
    !spec.variants.isEmpty && spec.variants.all (fun variant => variant.2 == .unboxedValue))).map (·.adtName)

/-- Set a single pointer-word bit in `[1..39]`, rejecting unaligned, tag-word (`0`), or `≥ 40` offsets. -/
def abiSetPtrWordBit (baseOff : Nat) (maskAcc : Nat) : Option Nat :=
  if baseOff % 8 = 0 then
    let w := baseOff / 8
    if 0 < w ∧ w < maxMaskWords then
      some (maskAcc ||| (1 <<< w))
    else
      none
  else
    none

theorem abiSetPtrWordBit_bounds {baseOff maskAcc m : Nat}
    (hLt : maskAcc < 2 ^ maxMaskWords) (hBit0 : maskAcc.testBit 0 = false)
    (h : abiSetPtrWordBit baseOff maskAcc = some m) :
    m < 2 ^ maxMaskWords ∧ m.testBit 0 = false := by
  unfold abiSetPtrWordBit at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hmod hbounds
      injection h with h; subst h
      have hw_ne0 : baseOff / 8 ≠ 0 := Nat.ne_of_gt hbounds.1
      have hw_lt : baseOff / 8 < maxMaskWords := hbounds.2
      refine ⟨?_, ?_⟩
      · apply Nat.or_lt_two_pow hLt
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by omega) hw_lt
      · rw [Nat.testBit_or, hBit0, Bool.false_or, testBit_one_shiftLeft_eq]
        exact decide_eq_false hw_ne0
    · cases h
  · cases h

/-- Set a single pointer-word bit in `[0..39]` (when `allowWord0 = true`, for tagless
    nullable boxed payloads) or `[1..39]` (when `allowWord0 = false`, preserving tag word 0). -/
def abiSetPtrWordBitAt (allowWord0 : Bool) (baseOff : Nat) (maskAcc : Nat) : Option Nat :=
  if baseOff % 8 = 0 then
    let w := baseOff / 8
    if (allowWord0 = true ∨ 0 < w) ∧ w < maxMaskWords then
      some (maskAcc ||| (1 <<< w))
    else
      none
  else
    none

theorem abiSetPtrWordBitAt_lt {allowWord0 : Bool} {baseOff maskAcc m : Nat}
    (hLt : maskAcc < 2 ^ maxMaskWords)
    (h : abiSetPtrWordBitAt allowWord0 baseOff maskAcc = some m) :
    m < 2 ^ maxMaskWords := by
  unfold abiSetPtrWordBitAt at h
  split at h
  · dsimp only at h
    split at h
    · rename_i _ hbounds
      injection h with h; subst h
      apply Nat.or_lt_two_pow hLt
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by omega) hbounds.2
    · cases h
  · cases h

/-- Set all pointer-word bits for a list of byte offsets into a 40-word header mask. -/
private def abiAccumPtrMaskOffsets (allowWord0 : Bool) : List Nat → Nat → Option Nat
  | [], maskAcc => some maskAcc
  | off :: rest, maskAcc => do
    let m2 ← abiSetPtrWordBitAt allowWord0 off maskAcc
    abiAccumPtrMaskOffsets allowWord0 rest m2

/-- Boxed 2-variant ADT with exactly one nullary variant (`null`)
    and one payload variant stored taglessly starting at byte offset 0.
    (`@repr(C)` is permitted only on 1-variant ADTs, enforced up-front in
    `checkEmittedGcMasks`, so 2-variant ADTs are never C structs.) -/
def abiIsNullableBoxedAdt (unboxedSet : List Ident) (cache : AbiLayoutCache) (adt : AdtDef) : Bool :=
  !unboxedSet.contains adt.name &&
    match adt.variants with
    | [v0, v1] =>
      let z0 := (abiAllZstFieldsCached unboxedSet cache v0.fields).getD false
      let z1 := (abiAllZstFieldsCached unboxedSet cache v1.fields).getD false
      (z0 && !z1) || (!z0 && z1)
    | _ => false

/-- Boxed ADT stored taglessly starting at byte offset 0: either a 2-variant
    nullable boxed ADT or a single-constructor boxed ADT. -/
def abiIsTaglessBoxedAdt (unboxedSet : List Ident) (cache : AbiLayoutCache) (adt : AdtDef) : Bool :=
  abiIsNullableBoxedAdt unboxedSet cache adt ||
    (!unboxedSet.contains adt.name && adt.variants.length == 1)

/-- Build multi-word 64-bit GC pointer bitmap words matching `accumWidePtrFields`. -/
def abiBuildWideMaskWords (bwords : Nat) (offsets : List Nat) : List Nat :=
  (List.range bwords).map fun bw =>
    offsets.foldl (fun acc off =>
      let wordIdx := off / 8
      if wordIdx / 64 == bw then acc ||| (1 <<< (wordIdx % 64)) else acc) 0

/-- Boxed heap allocation byte size matching `getNullableBoxedPayloadLayout` /
    `getAdtStorageLayout` in `src/codegen/ir.sdr`. -/
def abiBoxedByteSizeCached (unboxedSet : List Ident) (cache : AbiLayoutCache)
    (adt : AdtDef) (tagless : Bool) (v : VariantDef) : Option Nat :=
  if tagless then do
    let (rawSz, _) ← abiStructSizeAlignCached unboxedSet cache v.fields
    return max 8 rawSz
  else do
    let (maxBytes, maxAlign) ← adt.variants.foldlM (fun (mb, ma) vi =>
      if vi.fields.isEmpty then some (mb, ma)
      else do
        let (sz, al) ← abiStructSizeAlignCached unboxedSet cache vi.fields
        return (max mb sz, max ma al)) (0, 1)
    if maxBytes == 0 then return 4
    else if maxAlign ≥ 8 then return 8 + ((maxBytes + 7) / 8) * 8
    else return 4 + ((maxBytes + 3) / 4) * 4

/-- Expected wide-descriptor (`gc_alloc_typed`) or conservative fallback when
    a boxed ADT payload exceeds the inline 40-word header mask. -/
def abiExpectedWideVariantMaskCached (unboxedSet : List Ident) (cache : AbiLayoutCache)
    (adt : AdtDef) (tagless : Bool) (v : VariantDef) : Option VariantGcMaskSpec := do
  let startOff := if tagless then 0 else 8
  let byteSz ← abiBoxedByteSizeCached unboxedSet cache adt tagless v
  let totalWords := if byteSz == 0 then 1 else (byteSz + 7) / 8
  let bwords := (totalWords + 63) / 64
  let offsets ← abiFieldPtrOffsetsCached unboxedSet cache v.fields startOff
  if bwords > 0 && offsets.all (fun off => off % 8 == 0 && (tagless || 0 < off / 8) && (off / 8) / 64 < bwords) then
    let words := abiBuildWideMaskWords bwords offsets
    if words.all (· == 0) then
      return if tagless then .exactTaglessMask 0 else .exactMask 0
    else
      return if tagless then .exactTaglessWideMask words else .exactWideMask words
  else
    return if tagless then .taglessConservative else .conservative

/-- Expected GC allocation & pointer-mask spec for a boxed or nullary ADT variant on LP64. -/
def abiExpectedBoxedVariantMaskCached (unboxedSet : List Ident) (cache : AbiLayoutCache)
    (adt : AdtDef) (isNullable tagless : Bool) (v : VariantDef) : Option VariantGcMaskSpec := do
  let isZstNull := isNullable && ((abiAllZstFieldsCached unboxedSet cache v.fields).getD false)
  if v.fields.isEmpty || isZstNull then
    return if isNullable then .nullPointer else .staticNullary
  else
    let startOff := if tagless then 0 else 8
    let offsets ← abiFieldPtrOffsetsCached unboxedSet cache v.fields startOff
    if offsets.isEmpty then
      return if tagless then .exactTaglessMask 0 else .exactMask 0
    else
      match abiAccumPtrMaskOffsets tagless offsets 0 with
      | some m => return if tagless then .exactTaglessMask m else .exactMask m
      | none => abiExpectedWideVariantMaskCached unboxedSet cache adt tagless v

inductive RegionMode where
  | noscan
  | scanned
  deriving Repr, DecidableEq

structure RegionNodeLayout where
  tag : Nat
  words : Nat
  outbound : Nat
  deriving Repr, DecidableEq

structure RegionLayout where
  mode : RegionMode
  nodes : List RegionNodeLayout
  deriving Repr, DecidableEq

/-- Self edges occupy pointer-sized storage, but only ordinary payload slots
    contribute roots. Inline fields are traversed by the cached LP64 oracle. -/
def abiRegionSlots (adts : List AdtDef) (unboxed cstructSet : List Ident) (family : Ident)
    (startOff : Nat) (fields : List Ty) : List Nat :=
  let cache := buildAbiLayoutCache adts unboxed cstructSet
  let payload := fields.map fun ty => if ty == .adt family then .int64 else ty
  (abiFieldPtrOffsetsCached unboxed cache payload startOff).getD []

def regionOutboundMask : List Nat → Nat
  | [] => 0
  | word :: rest => (1 <<< word) ||| regionOutboundMask rest

theorem regionOutboundMask_exact (slots : List Nat) (word : Nat) :
    (regionOutboundMask slots).testBit word = true ↔ word ∈ slots := by
  induction slots with
  | nil => simp [regionOutboundMask]
  | cons index rest ih =>
    simp only [regionOutboundMask, Nat.testBit_or, testBit_one_shiftLeft_eq, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

/-- Boxed variants share storage sized for the largest payload. Nullary
    constructors use static/null values and consume no slab words. -/
def abiRegionNode (adts : List AdtDef) (unboxed cstructSet : List Ident) (family : Ident)
    (tagless : Bool) (words : Nat) (variant : VariantDef) : Option RegionNodeLayout := do
  if variant.fields.isEmpty then return ⟨variant.tag, 0, 0⟩
  let startOff := if tagless then 0 else 8
  let offsets := abiRegionSlots adts unboxed cstructSet family startOff variant.fields
  if offsets.all (fun off => off % 8 == 0 && (tagless || 0 < off / 8) && off / 8 < words) then
    return ⟨variant.tag, words, regionOutboundMask (offsets.map (· / 8))⟩
  else none

def abiExpectedRegionLayout (adts : List AdtDef) (specs : List AdtGcMaskSpec)
    (family : Ident) : Option RegionLayout := do
  let spec ← specs.find? (·.adtName == family)
  let unboxed := abiUnboxedAdts specs
  let cstructs := abiCStructAdts specs
  if spec.isCStruct || unboxed.contains family then none else
    let adt ← adts.find? (·.name == family)
    if !adt.variants.any (fun variant => variant.fields.contains (.adt family)) then none else
      let cache := buildAbiLayoutCache adts unboxed cstructs
      let tagless := abiIsTaglessBoxedAdt unboxed cache adt
      let bytes ← adt.variants.foldlM
        (fun maxBytes variant => do
          let (sz, _) ← abiStructSizeAlignCached unboxed cache variant.fields
          return max maxBytes sz) 0
      let words := if tagless then max 1 ((bytes + 7) / 8) else 1 + (bytes + 7) / 8
      if words > maxMaskWords then none else
        let nodes ← adt.variants.mapM (abiRegionNode adts unboxed cstructs family tagless words)
        return ⟨if nodes.any (fun node => node.outbound != 0) then .scanned else .noscan, nodes⟩

theorem abiRegionNode_outbound_exact {adts unboxed cstructs family tagless words variant node}
    (nonempty : variant.fields.isEmpty = false)
    (expected : abiRegionNode adts unboxed cstructs family tagless words variant = some node) (word : Nat) :
    node.outbound.testBit word = true ↔
      word ∈ (abiRegionSlots adts unboxed cstructs family (if tagless then 0 else 8) variant.fields).map (· / 8) := by
  cases tagless <;> simp only [abiRegionNode, nonempty, Bool.false_eq_true, ↓reduceIte] at expected <;>
    split at expected
  · cases expected
    exact regionOutboundMask_exact _ _
  · contradiction
  · cases expected
    exact regionOutboundMask_exact _ _
  · contradiction

theorem abiRegionNode_scans_outbound {adts unboxed cstructs family tagless words variant node}
    (nonempty : variant.fields.isEmpty = false)
    (expected : abiRegionNode adts unboxed cstructs family tagless words variant = some node)
    (payload : List Word) (object : ObjId) :
    object ∈ scannedChildren ⟨some node.outbound, false, payload⟩ ↔
      ∃ word, payload[word]? = some (.ptr (some object)) ∧ word < maxMaskWords ∧
        word ∈ (abiRegionSlots adts unboxed cstructs family (if tagless then 0 else 8) variant.fields).map (· / 8) := by
  rw [mem_scannedChildren_iff]
  simp [maskCoversWord, abiRegionNode_outbound_exact nonempty expected]

/-! A minor scan sees only the suffix beyond the cursor. Newly appended
    immutable nodes cannot invalidate the prefix's sticky marks. -/

def regionRootTargets (nodes : List (List Word)) : List ObjId :=
  nodes.flatMap fun words => words.filterMap fun
    | .ptr (some object) => some object
    | _ => none

def regionCursorClean (state : GcState) (nodes : List (List Word)) (cursor : Nat) : Prop :=
  ∀ object ∈ regionRootTargets (nodes.take cursor), isOldObj state object = true

theorem regionMinorScan_eq_full (state : GcState) (nodes : List (List Word))
    (cursor : Nat) (roots : List ObjId) (clean : regionCursorClean state nodes cursor) :
    minorGcCollect state (regionRootTargets (nodes.drop cursor) ++ roots) =
      minorGcCollect state (regionRootTargets nodes ++ roots) := by
  have unchanged := minorGc_ignores_nonYoungRoots state (regionRootTargets (nodes.take cursor))
    (regionRootTargets (nodes.drop cursor) ++ roots) (fun object member => by
      have old := clean object member
      simp only [isOldObj, Bool.and_eq_true, decide_eq_true_eq] at old
      simp [isYoungObj, old.2])
  have split : regionRootTargets (nodes.take cursor) ++ regionRootTargets (nodes.drop cursor) =
      regionRootTargets nodes := by
    simp [regionRootTargets, ← List.flatMap_append, List.take_append_drop]
  rw [← List.append_assoc, split] at unchanged
  exact unchanged.symm

theorem regionCollection_advances_cursor (state : GcState) (nodes : List (List Word))
    (roots : List ObjId) (major : Bool) (inv : GenHeapInv state)
    (allocated : ∀ object ∈ regionRootTargets nodes, ∃ value,
      state.heap[object]? = some (some value)) :
    regionCursorClean
      (if major then majorGcCollect state (regionRootTargets nodes ++ roots)
       else minorGcCollect state (regionRootTargets nodes ++ roots)) nodes nodes.length := by
  intro object member
  rw [List.take_length] at member
  obtain ⟨value, found⟩ := allocated object member
  have reaches : Reachable state.heap (regionRootTargets nodes ++ roots) object :=
    .root (List.mem_append_left _ member) found
  cases major
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact minorGc_survivor_isOld _ _ ((minorGc_sound _ _ _ inv reaches).trans found)
  · simp only [↓reduceIte]
    exact majorGc_survivor_isOld _ _ ((majorGc_sound _ _ _ inv reaches).trans found)

/-- Decidable header-bit safety check on any `VariantGcMaskSpec`. -/
def variantGcMaskSpecValid : VariantGcMaskSpec → Bool
  | .staticNullary => true
  | .nullPointer => true
  | .unboxedValue => true
  | .conservative => true
  | .taglessConservative => true
  | .exactMask m => decide (m < 2 ^ maxMaskWords) && !m.testBit 0
  | .exactTaglessMask m => decide (m < 2 ^ maxMaskWords)
  | .exactWideMask words =>
    !words.isEmpty && words.all (fun w => decide (w < 2 ^ 64)) &&
      match words with
      | w0 :: _ => !w0.testBit 0
      | [] => false
  | .exactTaglessWideMask words =>
    !words.isEmpty && words.all (fun w => decide (w < 2 ^ 64))

/-- Verify that every ADT variant's actual `codegen.sdr` GC pointer mask exported
    in `.sdrcore` matches the independent Lean LP64 byte-offset + unboxing oracle
    and satisfies 40-bit header & tag-word safety (`variantGcMaskSpecValid`). -/
def checkEmittedGcMasks (adts : List AdtDef) (hasGcMasks : Bool)
    (specs : List AdtGcMaskSpec) : Except String Unit :=
  if !hasGcMasks then
    .ok ()
  else if specs.length != adts.length then
    .error s!"gc-masks count ({specs.length}) does not match adts count ({adts.length})"
  else
    let unboxedSet := abiUnboxedAdts specs
    let cstructSet := abiCStructAdts specs
    let cache := buildAbiLayoutCache adts unboxedSet cstructSet
    let rec checkAdts : List AdtDef → Except String Unit
      | [] => .ok ()
      | adt :: rest =>
        match specs.find? (·.adtName == adt.name) with
        | none => .error s!"missing gc-masks entry for ADT '{adt.name}'"
        | some spec =>
          if spec.variants.length != adt.variants.length then
            .error s!"gc-masks variant count mismatch on ADT '{adt.name}'"
          else if spec.isCStruct && adt.variants.length != 1 then
            .error s!"invalid cstruct flag on ADT '{adt.name}': @repr(C) requires exactly 1 variant, got {adt.variants.length}"
          else
            let rec checkVars : List VariantDef → Except String Unit
              | [] => .ok ()
              | v :: vs =>
                match spec.variants.find? (·.1 == v.tag) with
                | none => .error s!"missing vmask for ADT '{adt.name}' tag {v.tag}"
                | some (_, .unboxedValue) =>
                  if !(unboxedSet.contains adt.name) then
                    .error s!"inconsistent unboxed status on ADT '{adt.name}': partial variant unboxing"
                  else if abiHasInlineUnboxCycle adts unboxedSet adt.name then
                    .error s!"invalid unboxed ADT '{adt.name}': cyclic inline value layout"
                  else
                    match abiLookupCache cache adt.name with
                    | none =>
                      .error s!"invalid unboxed ADT '{adt.name}': unsupported variant shape for value unboxing"
                    | some entry =>
                      let sz := entry.size
                      let okSize :=
                        if adt.variants.length == 1 then
                          if v.fields.isEmpty then !spec.isCStruct && sz == 1
                          else spec.isCStruct || entry.isTransparentCStruct || (0 < sz && sz ≤ 64)
                        else
                          let payloadVars := (adt.variants.filter (fun vi => !((abiAllZstFieldsCached unboxedSet cache vi.fields).getD false))).length
                          let maxBytes := if payloadVars == 1 then 48 else 32
                          !spec.isCStruct && 0 < sz && sz ≤ maxBytes
                      if !okSize then
                        .error s!"invalid unboxed ADT '{adt.name}': byte size {sz} exceeds unboxed ABI limit"
                      else
                        checkVars vs
                | some (_, actual) =>
                  if unboxedSet.contains adt.name then
                    .error s!"inconsistent unboxed status on ADT '{adt.name}'"
                  else
                    let isNullable := abiIsNullableBoxedAdt unboxedSet cache adt
                    let tagless := abiIsTaglessBoxedAdt unboxedSet cache adt
                    match abiExpectedBoxedVariantMaskCached unboxedSet cache adt isNullable tagless v with
                    | none =>
                      .error s!"failed to compute GC pointer-mask on ADT '{adt.name}' variant {v.tag}: invalid unboxed field layout"
                    | some expected =>
                      if actual != expected then
                        .error s!"GC pointer-mask mismatch on ADT '{adt.name}' variant {v.tag}: codegen emitted {repr actual}, Lean LP64 ABI expects {repr expected}"
                      else if !(variantGcMaskSpecValid actual) then
                        .error s!"invalid 40-bit GC header mask {repr actual} on ADT '{adt.name}' variant {v.tag}"
                      else
                        checkVars vs
            match checkVars adt.variants with
            | .error e => .error e
            | .ok () => checkAdts rest
    checkAdts adts

-- P1-3 regression: 30-level two-branch shared DAG (`S0..S30`, each referencing `S_{k-1}`
-- in both variants) must resolve linearly via `buildAbiLayoutCache` in both forward and
-- reverse declaration orders (`S30` = 32B noscan), and `S31` (33B > 32B) must be rejected.
private def sharedOverlapChainAdts (depth : Nat) : List AdtDef :=
  (List.range (depth + 1)).map fun k =>
    if k == 0 then
      { name := "S0", variants := [{ tag := 0, fields := [.char] }, { tag := 1, fields := [.char] }] }
    else
      let prev := s!"S{k - 1}"
      { name := s!"S{k}", variants := [{ tag := 0, fields := [.adt prev] }, { tag := 1, fields := [.adt prev] }] }

private def sharedOverlapChainSpecs (depth : Nat) : List AdtGcMaskSpec :=
  (List.range (depth + 1)).map fun k =>
    { adtName := s!"S{k}", variants := [(0, .unboxedValue), (1, .unboxedValue)] }

#guard (checkEmittedGcMasks (sharedOverlapChainAdts 30) true (sharedOverlapChainSpecs 30)).isOk == true
#guard (checkEmittedGcMasks (sharedOverlapChainAdts 30).reverse true (sharedOverlapChainSpecs 30).reverse).isOk == true
#guard (checkEmittedGcMasks (sharedOverlapChainAdts 31) true (sharedOverlapChainSpecs 31)).isOk == false

theorem variantGcMaskSpecValid_sound {m : Nat}
    (h : variantGcMaskSpecValid (.exactMask m) = true) :
    m < 2 ^ maxMaskWords ∧ m.testBit 0 = false := by
  simp only [variantGcMaskSpecValid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h

end CoreSidra


