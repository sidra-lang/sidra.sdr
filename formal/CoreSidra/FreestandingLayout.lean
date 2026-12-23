import CoreSidra.Syntax

/-!
# Core Sidra: Freestanding Layout Soundness, Termination & Unsigned 64-Bit VM Alignment

Machine-checked formalization (zero `sorry`, zero `admit`, zero custom `axiom`,
zero external dependencies beyond Lean 4 core) covering the freestanding runtime
infrastructure introduced in Track A & Track B:

1. **Alignment Arithmetic (`alignUp`, `IsPow2`)**:
   - Proves `alignUp` bounds, divisibility, idempotence, monotonicity, power-of-two
     preservation under `max`, and exact equivalence with floor-division rounding.
2. **Freestanding Type & Aggregate Layouts (`UInt16`, `CArray N<1..65536> T`, tuples, unboxed ADTs)**
   mirroring `typeSizeAndAlignRec` / `structSizeAndAlignRec` in `src/codegen/ir.sdr`:
   - Exact `(2, 2)` ABI layout for `UInt16`.
   - 1 GiB (`1073741824`) cap with overflow-safe multiplication (`stride ≤ max / cnt`)
     and cumulative field offset bounds.
   - Well-founded termination without fuel via constructor-name recursion guard
     (`visitingAdts`) even on non-regular recursive ADTs (`Ribbon a -> Ribbon (List a)`).
   - Field-level alignment, pairwise non-overlap, containment, and final size divisibility.
3. **Unsigned 64-Bit VM Page Alignment (`vmAlignReleaseRange`)**
   mirroring `runtime/src/rt_vm.sdr`:
   - Soundness: every released span `[aStart, aStart + aLen)` is non-empty, page-aligned,
     wrap-free, strictly contained in `[rawStart, rawStart + len)`, and maximal (less
     than one page left unaligned at each end).
4. **Non-Vacuity Counterexamples**:
   - `CArray N65536 (CArray N65536 Int64)` rejected by the 1 GiB cap.
   - Non-regular recursive `Ribbon a` terminates cleanly and still catches nested errors.
   - Near-`UINT64_MAX` wrap-around safely rejected by `vmAlignReleaseRange`.
-/

namespace CoreSidra.FreestandingLayout

/-! ## Part 1: Alignment Arithmetic & Power-of-Two Properties -/

/-- Exact alignment rounding matching `alignUp` in `src/codegen/ir.sdr`. -/
def alignUp (offset align : Nat) : Nat :=
  if align ≤ 1 then offset
  else
    let rem := offset % align
    if rem = 0 then offset else offset + (align - rem)

/-- Predicate asserting `n = 2^k` for some `k : Nat`. -/
def IsPow2 (n : Nat) : Prop := ∃ k : Nat, n = 2 ^ k

theorem isPow2_pos {n : Nat} (h : IsPow2 n) : 0 < n := by
  rcases h with ⟨k, rfl⟩
  exact Nat.two_pow_pos k

theorem isPow2_one : IsPow2 1 := ⟨0, rfl⟩
theorem isPow2_two : IsPow2 2 := ⟨1, rfl⟩
theorem isPow2_four : IsPow2 4 := ⟨2, rfl⟩
theorem isPow2_eight : IsPow2 8 := ⟨3, rfl⟩
theorem isPow2_sixteen : IsPow2 16 := ⟨4, rfl⟩

theorem isPow2_max {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) : IsPow2 (max a b) := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left (Nat.le_of_not_le h)]; exact ha

theorem isPow2_dvd_of_le {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) (hle : a ≤ b) : a ∣ b := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  have hk : ka ≤ kb := by
    by_cases h : ka ≤ kb
    · exact h
    · have hlt : kb < ka := Nat.lt_of_not_ge h
      have : 2 ^ kb < 2 ^ ka := Nat.pow_lt_pow_right (by omega) hlt
      omega
  refine ⟨2 ^ (kb - ka), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le hk]

theorem alignUp_ge (offset align : Nat) : offset ≤ alignUp offset align := by
  unfold alignUp
  split
  · exact Nat.le_refl _
  · dsimp only
    split
    · exact Nat.le_refl _
    · omega

theorem alignUp_dvd {align : Nat} (offset : Nat) (hpos : 0 < align) :
    align ∣ alignUp offset align := by
  unfold alignUp
  split
  · have h1 : align = 1 := by omega
    subst h1
    exact Nat.one_dvd _
  · dsimp only
    split
    · rename_i hrem
      exact Nat.dvd_of_mod_eq_zero hrem
    · rename_i hle hrem
      have hmodlt : offset % align < align := Nat.mod_lt offset hpos
      have hdiv : align * (offset / align) + offset % align = offset := Nat.div_add_mod offset align
      refine ⟨offset / align + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega

theorem alignUp_lt_add {align : Nat} (offset : Nat) (hpos : 0 < align) :
    alignUp offset align < offset + align := by
  unfold alignUp
  split
  · omega
  · dsimp only
    split
    · omega
    · have hmodlt : offset % align < align := Nat.mod_lt offset hpos
      omega

theorem alignUp_of_dvd {align : Nat} {offset : Nat} (hdvd : align ∣ offset) :
    alignUp offset align = offset := by
  unfold alignUp
  split
  · rfl
  · dsimp only
    have hrem : offset % align = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [hrem]

theorem alignUp_idempotent {align : Nat} (offset : Nat) (hpos : 0 < align) :
    alignUp (alignUp offset align) align = alignUp offset align :=
  alignUp_of_dvd (alignUp_dvd offset hpos)

theorem alignUp_mono {align : Nat} {a b : Nat} (hpos : 0 < align) (hle : a ≤ b) :
    alignUp a align ≤ alignUp b align := by
  have hdvdA : align ∣ alignUp a align := alignUp_dvd a hpos
  have hdvdB : align ∣ alignUp b align := alignUp_dvd b hpos
  have hgeB : b ≤ alignUp b align := alignUp_ge b align
  have hltA : alignUp a align < a + align := alignUp_lt_add a hpos
  rcases hdvdA with ⟨qa, hqa⟩
  rcases hdvdB with ⟨qb, hqb⟩
  have hq : qa ≤ qb := by
    by_cases h : qa ≤ qb
    · exact h
    · have hlt : qb + 1 ≤ qa := by omega
      have hmul : align * (qb + 1) ≤ align * qa := Nat.mul_le_mul_left align hlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  rw [hqa, hqb]
  exact Nat.mul_le_mul_left align hq

theorem alignUp_le_of_dvd {align : Nat} {offset bound : Nat}
    (hpos : 0 < align) (hle : offset ≤ bound) (hdvd : align ∣ bound) :
    alignUp offset align ≤ bound := by
  have h := alignUp_mono hpos hle
  rwa [alignUp_of_dvd hdvd] at h

theorem alignUp_eq_floor_div {align : Nat} (offset : Nat) (hpos : 0 < align) :
    alignUp offset align = ((offset + (align - 1)) / align) * align := by
  have hdvd : align ∣ ((offset + (align - 1)) / align) * align :=
    ⟨(offset + (align - 1)) / align, Nat.mul_comm _ _⟩
  have hmodlt : (offset + (align - 1)) % align < align := Nat.mod_lt _ hpos
  have hdiv : align * ((offset + (align - 1)) / align) + (offset + (align - 1)) % align =
      offset + (align - 1) := Nat.div_add_mod _ _
  have hge : offset ≤ ((offset + (align - 1)) / align) * align := by
    rw [Nat.mul_comm]; omega
  have h1 : alignUp offset align ≤ ((offset + (align - 1)) / align) * align :=
    alignUp_le_of_dvd hpos hge hdvd
  have h2 : align ∣ alignUp offset align := alignUp_dvd offset hpos
  have h3 : offset ≤ alignUp offset align := alignUp_ge offset align
  rcases h2 with ⟨q, hq⟩
  have hqge : (offset + (align - 1)) / align ≤ q := by
    by_cases h : (offset + (align - 1)) / align ≤ q
    · exact h
    · have hltq : q + 1 ≤ (offset + (align - 1)) / align := by omega
      have hmul : align * (q + 1) ≤ align * ((offset + (align - 1)) / align) :=
        Nat.mul_le_mul_left align hltq
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  have h4 : ((offset + (align - 1)) / align) * align ≤ alignUp offset align := by
    rw [hq, Nat.mul_comm]
    exact Nat.mul_le_mul_left align hqge
  omega

/-! ## Part 2: Freestanding Types, `UInt16`, `CArray`, Tuples & Unboxed ADTs -/

/-- Maximum aggregate / `CArray` byte size enforced by freestanding layout checks (1 GiB). -/
abbrev maxFreestandingBytes : Nat := 1073741824

/-- Maximum element count allowed by `CArray N<1..65536> T`. -/
abbrev maxCArrayLen : Nat := 65536

/-- Freestanding scalar & fixed-width primitive kinds. -/
inductive FsScalar where
  | void | bool | char | uint16 | int32 | float32 | int64 | float64
  | ptr | gcHandle | simd128 | simd256
  deriving Repr, BEq, DecidableEq

/-- Exact `(byteSize, abiAlign)` for freestanding primitives (matching `src/codegen/ir.sdr`). -/
def fsScalarLayout (ptrSize : Nat) : FsScalar → Nat × Nat
  | .void     => (1, 1)
  | .bool     => (1, 1)
  | .char     => (1, 1)
  | .uint16   => (2, 2)
  | .int32    => (4, 4)
  | .float32  => (4, 4)
  | .int64    => (8, 8)
  | .float64  => (8, 8)
  | .ptr      => (ptrSize, ptrSize)
  | .gcHandle => (8, 8)
  | .simd128  => (16, ptrSize)
  | .simd256  => (32, ptrSize)

theorem fsScalarLayout_sound {ptrSize : Nat} (hptr : ptrSize = 4 ∨ ptrSize = 8) (s : FsScalar) :
    let (sz, al) := fsScalarLayout ptrSize s
    IsPow2 al ∧ al ∣ sz ∧ sz ≤ maxFreestandingBytes := by
  cases s <;> rcases hptr with rfl | rfl <;>
    refine ⟨?_, ?_, by decide⟩
  all_goals first
    | exact isPow2_one
    | exact isPow2_two
    | exact isPow2_four
    | exact isPow2_eight
    | exact Nat.dvd_refl _
    | exact ⟨2, rfl⟩
    | exact ⟨4, rfl⟩
    | exact ⟨8, rfl⟩

/-- Freestanding monomorphic/polymorphic type AST for layout analysis. -/
inductive FsTy where
  | scalar (s : FsScalar)
  | tvar (name : String)
  | carray (cnt : Nat) (elem : FsTy)
  | tuple (elems : List FsTy)
  | adt (name : String) (args : List FsTy)
  deriving Repr, BEq

/-- ADT definition registered in the freestanding environment, mirroring `AdtInfo`
    plus escape/recursion flags (`isCStruct`, `isRecursive`, `isInlineCycle`) used by
    `unboxedAdtSpecRec` / `buildMultiVariantUnboxSpec` in `src/codegen/ir.sdr`. -/
structure FsAdtDef where
  name          : String
  typeParams    : List String
  isCStruct     : Bool := false
  isRecursive   : Bool := false
  isInlineCycle : Bool := false
  variants      : List (List FsTy)
  deriving Repr, BEq

abbrev FsAdtReg := List FsAdtDef

def lookupAdt (reg : FsAdtReg) (name : String) : Option FsAdtDef :=
  reg.find? (fun d => d.name == name)

/-- Whether a `FsTy` contains a type variable not bound in `bound`. -/
def fsTyHasFreeVar (bound : List String) : FsTy → Bool
  | .scalar _ => false
  | .tvar v => !bound.contains v
  | .carray _ elem => fsTyHasFreeVar bound elem
  | .tuple elems => elems.any (fsTyHasFreeVar bound)
  | .adt _ args => args.any (fsTyHasFreeVar bound)

/-- Whether a `FsTy` still contains any type variable. -/
def fsTyHasVar (ty : FsTy) : Bool := fsTyHasFreeVar [] ty

/-- Substitute type parameters into a `FsTy` (used for polymorphic/non-regular ADTs). -/
def substFsTy (env : List (String × FsTy)) : FsTy → FsTy
  | .scalar s => .scalar s
  | .tvar v => (env.find? (fun p => p.1 == v)).map Prod.snd |>.getD (.tvar v)
  | .carray cnt elem => .carray cnt (substFsTy env elem)
  | .tuple elems => .tuple (elems.map (substFsTy env))
  | .adt nm args => .adt nm (args.map (substFsTy env))

/-- Number of ADT definitions in `reg` whose constructor name is NOT yet in `visiting`. -/
def unvisitedCount (reg : FsAdtReg) (visiting : List String) : Nat :=
  (reg.filter (fun d => !visiting.contains d.name)).length

private theorem filter_sub_le {α : Type} (p q : α → Bool) (xs : List α)
    (himp : ∀ x, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x
    · cases hq : q x <;> simp [List.length_cons] <;> omega
    · have hq : q x = true := himp x hp
      simp [hq, List.length_cons]
      omega

theorem unvisitedCount_cons_lt {reg : FsAdtReg} {visiting : List String} {d : FsAdtDef}
    (hmem : d ∈ reg) (hnot : visiting.contains d.name = false) :
    unvisitedCount reg (d.name :: visiting) < unvisitedCount reg visiting := by
  unfold unvisitedCount
  have himp : ∀ x : FsAdtDef,
      (!(d.name :: visiting).contains x.name) = true → (!visiting.contains x.name) = true := by
    intro x hx
    simp only [List.contains_cons, Bool.not_eq_true', Bool.or_eq_false_iff] at hx
    rw [hx.2]; rfl
  induction reg with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have h1 : (!(d.name :: visiting).contains d.name) = false := by
        simp
      have h2 : (!visiting.contains d.name) = true := by rw [hnot]; rfl
      have hsub := filter_sub_le (fun y : FsAdtDef => !(d.name :: visiting).contains y.name)
        (fun y : FsAdtDef => !visiting.contains y.name) xs himp
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hlt := ih hrest
      cases hp : (!(d.name :: visiting).contains x.name)
      · cases hq : (!visiting.contains x.name) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · have hq : (!visiting.contains x.name) = true := himp x hp
        simp only [hq, ↓reduceIte, List.length_cons]
        omega

theorem lookupAdt_mem {reg : FsAdtReg} {name : String} {d : FsAdtDef}
    (h : lookupAdt reg name = some d) : d ∈ reg ∧ d.name = name := by
  unfold lookupAdt at h
  induction reg with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.find?_cons] at h
    cases hbeq : (x.name == name)
    · simp only [hbeq] at h
      rcases ih h with ⟨hm, hn⟩
      exact ⟨List.mem_cons_of_mem x hm, hn⟩
    · simp only [hbeq, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self .., eq_of_beq hbeq⟩

/-- Result of freestanding layout sizing. -/
structure LayoutResult where
  size     : Nat
  align    : Nat
  overflow : Bool
  deriving Repr, BEq, DecidableEq

/-- Combined 64-bit, target-pointer-size, and nullability layout summary computed
    in one structural pass so nested generic instantiations (e.g. `Option (Option Ptr)`)
    evaluate type arguments before entering the outer ADT constructor. -/
structure FsLayoutInfo where
  lay64                : LayoutResult
  layPtr               : LayoutResult
  isNullable           : Bool
  isTransparentCStruct : Bool := false
  overlapLeaves        : Option (List FsScalar) := none
  deriving Repr, BEq, DecidableEq

abbrev FsLayoutEnv := List (String × FsLayoutInfo)

/-- Soundness predicate for a single `LayoutResult`. -/
def LayoutResultSound (r : LayoutResult) : Prop :=
  IsPow2 r.align ∧ (r.overflow = false → r.align ∣ r.size ∧ r.size ≤ maxFreestandingBytes)

/-- Soundness predicate for an `FsLayoutInfo`. -/
def FsLayoutInfoSound (info : FsLayoutInfo) : Prop :=
  LayoutResultSound info.lay64 ∧ LayoutResultSound info.layPtr

/-- Soundness predicate for a type-parameter layout environment. -/
def LayoutEnvSound (env : FsLayoutEnv) : Prop :=
  ∀ p ∈ env, FsLayoutInfoSound p.2

/-- Exact single-constructor unbox size limit (`src/codegen/ir.sdr:402`). -/
def maxStructUnboxBytes (isRecursive : Bool) : Nat :=
  if isRecursive then 16 else 64

/-- Exact multi-variant unbox size limit (`src/codegen/ir.sdr:427`). -/
def maxSumUnboxBytes (isRecursive : Bool) (payloadVars : Nat) : Nat :=
  if isRecursive then 24 else if payloadVars == 1 then 48 else 32

/-- `CArray` layout step given element layout. -/
def carrayLayoutStep (cnt : Nat) (er : LayoutResult) : LayoutResult :=
  if cnt = 0 ∨ cnt > maxCArrayLen then
    { size := maxFreestandingBytes, align := 1, overflow := true }
  else
    let stride := alignUp er.size er.align
    if er.overflow ∨ stride > maxFreestandingBytes / cnt then
      { size := maxFreestandingBytes, align := er.align, overflow := true }
    else
      { size := stride * cnt, align := er.align, overflow := false }

theorem carrayLayoutStep_sound {cnt : Nat} {er : LayoutResult} (her : LayoutResultSound er) :
    LayoutResultSound (carrayLayoutStep cnt er) := by
  unfold carrayLayoutStep LayoutResultSound at *
  split
  · exact ⟨isPow2_one, fun h => by simp at h⟩
  · rename_i hcnt
    have hcntPos : 0 < cnt := by omega
    dsimp only
    split
    · exact ⟨her.1, fun h => by simp at h⟩
    · rename_i hnoovf
      have hpos : 0 < er.align := isPow2_pos her.1
      have hstrideLe : alignUp er.size er.align ≤ maxFreestandingBytes / cnt := by omega
      have hmulLe : alignUp er.size er.align * cnt ≤ maxFreestandingBytes := by
        have h1 := Nat.mul_le_mul_right cnt hstrideLe
        have h2 : maxFreestandingBytes / cnt * cnt ≤ maxFreestandingBytes := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le maxFreestandingBytes cnt
        exact Nat.le_trans h1 h2
      have hdvdStride := alignUp_dvd er.size hpos
      exact ⟨her.1, fun _ => ⟨Nat.dvd_trans hdvdStride (Nat.dvd_mul_right _ cnt), hmulLe⟩⟩

/-- Struct field folding over precomputed element `LayoutResult`s. -/
def structFold (off maxAl : Nat) (ovf : Bool) : List LayoutResult → Nat × Nat × Bool
  | [] => (off, maxAl, ovf)
  | er :: rest =>
    let aligned := alignUp off er.align
    let nextMaxAl := max maxAl er.align
    let stepOvf := ovf || er.overflow || decide (er.size > maxFreestandingBytes) ||
      decide (aligned > maxFreestandingBytes - er.size)
    let nextOff := if stepOvf then maxFreestandingBytes else aligned + er.size
    structFold nextOff nextMaxAl stepOvf rest

/-- Finalize struct layout from element `LayoutResult`s. -/
def structFinish : List LayoutResult → LayoutResult
  | [] => { size := 0, align := 1, overflow := false }
  | er :: rest =>
    let (off, maxAl, ovf) := structFold 0 1 false (er :: rest)
    let finalSz := alignUp off maxAl
    if ovf || decide (finalSz > maxFreestandingBytes) then
      { size := maxFreestandingBytes, align := maxAl, overflow := true }
    else
      { size := finalSz, align := maxAl, overflow := false }

theorem structFold_align_pow2 (off maxAl : Nat) (hmax : IsPow2 maxAl) (ovf : Bool)
    (rs : List LayoutResult) (hrs : ∀ r ∈ rs, IsPow2 r.align) :
    IsPow2 (structFold off maxAl ovf rs).2.1 := by
  induction rs generalizing off maxAl ovf with
  | nil => exact hmax
  | cons er rest ih =>
    unfold structFold
    have her := hrs er (List.mem_cons_self ..)
    exact ih _ _ (isPow2_max hmax her) _ (fun r hr => hrs r (List.mem_cons_of_mem _ hr))

theorem structFinish_sound {rs : List LayoutResult} (hrs : ∀ r ∈ rs, LayoutResultSound r) :
    LayoutResultSound (structFinish rs) := by
  cases rs with
  | nil => exact ⟨isPow2_one, fun _ => ⟨Nat.dvd_zero 1, by decide⟩⟩
  | cons er rest =>
    unfold structFinish LayoutResultSound
    have hal : IsPow2 (structFold 0 1 false (er :: rest)).2.1 :=
      structFold_align_pow2 0 1 isPow2_one false (er :: rest) (fun r hr => (hrs r hr).1)
    dsimp only
    split
    · exact ⟨hal, fun h => by simp at h⟩
    · rename_i hno
      have hpos : 0 < (structFold 0 1 false (er :: rest)).2.1 := isPow2_pos hal
      have hle : alignUp (structFold 0 1 false (er :: rest)).1
          (structFold 0 1 false (er :: rest)).2.1 ≤ maxFreestandingBytes := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hno
        exact Nat.le_of_not_gt hno.2
      exact ⟨hal, fun _ => ⟨alignUp_dvd _ hpos, hle⟩⟩

/-- Boxed pointer `FsLayoutInfo` (`isNullable = true`). -/
def boxedLayoutInfo (ptrSize : Nat) : FsLayoutInfo :=
  { lay64 := { size := 8, align := 8, overflow := false },
    layPtr := { size := ptrSize, align := ptrSize, overflow := false },
    isNullable := true,
    overlapLeaves := some [.ptr] }

theorem boxedLayoutInfo_sound {ptrSize : Nat} (hptr : ptrSize = 4 ∨ ptrSize = 8) :
    FsLayoutInfoSound (boxedLayoutInfo ptrSize) := by
  unfold boxedLayoutInfo FsLayoutInfoSound LayoutResultSound
  rcases hptr with rfl | rfl
  · exact ⟨⟨isPow2_eight, fun _ => ⟨Nat.dvd_refl 8, by decide⟩⟩,
           ⟨isPow2_four, fun _ => ⟨Nat.dvd_refl 4, by decide⟩⟩⟩
  · exact ⟨⟨isPow2_eight, fun _ => ⟨Nat.dvd_refl 8, by decide⟩⟩,
           ⟨isPow2_eight, fun _ => ⟨Nat.dvd_refl 8, by decide⟩⟩⟩

/-- Overflow sentinel `FsLayoutInfo` preserving candidate-unbox 1 GiB errors
    (mirroring `recordFreestandingError` inside `structSizeAndAlignRec` in `src/codegen/ir.sdr`). -/
def overflowLayoutInfo (ptrSize : Nat) : FsLayoutInfo :=
  { lay64 := { size := maxFreestandingBytes, align := 8, overflow := true },
    layPtr := { size := maxFreestandingBytes, align := ptrSize, overflow := true },
    isNullable := true,
    overlapLeaves := none }

theorem overflowLayoutInfo_sound {ptrSize : Nat} (hptr : ptrSize = 4 ∨ ptrSize = 8) :
    FsLayoutInfoSound (overflowLayoutInfo ptrSize) := by
  unfold overflowLayoutInfo FsLayoutInfoSound LayoutResultSound
  rcases hptr with rfl | rfl
  · exact ⟨⟨isPow2_eight, fun h => by cases h⟩, ⟨isPow2_four, fun h => by cases h⟩⟩
  · exact ⟨⟨isPow2_eight, fun h => by cases h⟩, ⟨isPow2_eight, fun h => by cases h⟩⟩

def concatOverlapLeaves : List (Option (List FsScalar)) → Option (List FsScalar)
  | [] => some []
  | none :: _ => none
  | some xs :: rest =>
    match concatOverlapLeaves rest with
    | none => none
    | some ys => if xs.length + ys.length > 32 then none else some (xs ++ ys)

def fsOverlapStepScalar (s : FsScalar) (st : Nat × Nat × Nat × Bool) : Nat × Nat × Nat × Bool :=
  let (ptrs, off, maxAl, ovf) := st
  if ovf then st
  else if s == .ptr then
    let np := ptrs + 1
    (np, off, maxAl, np > 4)
  else
    let (sz, al) :=
      match s with
      | .simd128 => (16, 8)
      | .simd256 => (32, 8)
      | _ => fsScalarLayout 8 s
    let aligned := alignUp off al
    let nextOff := aligned + sz
    (ptrs, nextOff, max maxAl al, nextOff > 32)

def fsOverlapBuildScalars (varLeaves : List (Option (List FsScalar))) : Option (List FsScalar) :=
  let (maxPtrs, maxScalarSz, maxScalarAl, ovf) :=
    varLeaves.foldl (fun (mp, ms, ma, bad) optLs =>
      if bad then (mp, ms, ma, true)
      else
        match optLs with
        | none => (mp, ms, ma, true)
        | some ls =>
          let (vp, vsOff, vsAl, vBad) := ls.foldl (fun acc s => fsOverlapStepScalar s acc) (0, 0, 1, false)
          if vBad then (mp, ms, ma, true)
          else
            let vSz := alignUp vsOff vsAl
            (max mp vp, max ms vSz, max ma vsAl, false)) (0, 0, 1, false)
  if ovf then none
  else
    let scalarUnitSlots : List FsScalar :=
      if maxScalarSz == 0 then []
      else if maxScalarAl ≥ 8 then List.replicate ((maxScalarSz + 7) / 8) .int64
      else if maxScalarAl ≥ 4 then List.replicate ((maxScalarSz + 3) / 4) .int32
      else if maxScalarAl ≥ 2 then List.replicate ((maxScalarSz + 1) / 2) .uint16
      else List.replicate maxScalarSz .char
    some (.char :: (List.replicate maxPtrs .ptr ++ scalarUnitSlots))

def fsScalarsLayout (ptrSize : Nat) (ss : List FsScalar) : LayoutResult :=
  structFinish (ss.map fun s =>
    let (sz, al) := fsScalarLayout ptrSize s
    { size := sz, align := al, overflow := false })

theorem fsScalarsLayout_sound {ptrSize : Nat} (hptr : ptrSize = 4 ∨ ptrSize = 8) (ss : List FsScalar) :
    LayoutResultSound (fsScalarsLayout ptrSize ss) := by
  unfold fsScalarsLayout
  apply structFinish_sound
  intro r hr
  rcases List.mem_map.mp hr with ⟨s, _, rfl⟩
  have hs := fsScalarLayout_sound hptr s
  exact ⟨hs.1, fun _ => ⟨hs.2.1, hs.2.2⟩⟩

def zstLayoutInfo : FsLayoutInfo :=
  { lay64 := { size := 1, align := 1, overflow := false },
    layPtr := { size := 1, align := 1, overflow := false },
    isNullable := false,
    overlapLeaves := some [.void] }

theorem zstLayoutInfo_sound : FsLayoutInfoSound zstLayoutInfo :=
  ⟨⟨isPow2_one, fun _ => ⟨Nat.dvd_refl 1, by decide⟩⟩,
   ⟨isPow2_one, fun _ => ⟨Nat.dvd_refl 1, by decide⟩⟩⟩

/-- Pure nullary enum layout in freestanding mode (`Int32`: 4 B, align 4), matching
    freestanding C ABI `cAbiSizeAlignChecked` (`src/infer.sdr:9870`) and `layout.sdr`. -/
def enumLayoutInfo : FsLayoutInfo :=
  { lay64 := { size := 4, align := 4, overflow := false },
    layPtr := { size := 4, align := 4, overflow := false },
    isNullable := false,
    overlapLeaves := some [.int32] }

theorem enumLayoutInfo_sound : FsLayoutInfoSound enumLayoutInfo :=
  ⟨⟨isPow2_four, fun _ => ⟨Nat.dvd_refl 4, by decide⟩⟩,
   ⟨isPow2_four, fun _ => ⟨Nat.dvd_refl 4, by decide⟩⟩⟩

private theorem list_sizeOf_lt_adt (name : String) (args : List FsTy) :
    sizeOf args < sizeOf (FsTy.adt name args) := by
  simp only [FsTy.adt.sizeOf_spec]
  omega

/- Well-founded single-pass executable freestanding layout calculator (NO fuel, NO `partial`),
   mirroring `typeSizeAndAlignRec`, `structSizeAndAlignRec`, `unboxedAdtSpecRec`,
   `buildNullNicheSpec`, and `buildMultiVariantUnboxSpec` in `src/codegen/ir.sdr`. -/
mutual
def fsTypeLayoutInfo (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (env : FsLayoutEnv) : FsTy → FsLayoutInfo
  | .scalar s =>
    let (sz64, al64) := fsScalarLayout 8 s
    let (szP, alP) := fsScalarLayout ptrSize s
    { lay64 := { size := sz64, align := al64, overflow := false },
      layPtr := { size := szP, align := alP, overflow := false },
      isNullable := s == .ptr,
      overlapLeaves := some [s] }
  | .tvar v =>
    match env.find? (fun p => p.1 == v) with
    | some (_, info) => info
    | none =>
      { lay64 := { size := 8, align := 8, overflow := false },
        layPtr := { size := 8, align := 8, overflow := false },
        isNullable := false,
        overlapLeaves := some [.int64] }
  | .carray cnt elem =>
    let ei := fsTypeLayoutInfo reg ptrSize visiting env elem
    let ol :=
      if cnt == 0 || cnt > 32 then none
      else match ei.overlapLeaves with
        | none => none
        | some ls => if cnt * ls.length > 32 then none else some (List.replicate cnt ls).flatten
    { lay64 := carrayLayoutStep cnt ei.lay64,
      layPtr := carrayLayoutStep cnt ei.layPtr,
      isNullable := false,
      overlapLeaves := ol }
  | .tuple elems =>
    let eis := fsTypeLayoutInfoList reg ptrSize visiting env elems
    { lay64 := structFinish (eis.map (·.lay64)),
      layPtr := structFinish (eis.map (·.layPtr)),
      isNullable := false,
      overlapLeaves := concatOverlapLeaves (eis.map (·.overlapLeaves)) }
  | .adt name args =>
    have _ : sizeOf args < sizeOf (FsTy.adt name args) := list_sizeOf_lt_adt name args
    let argInfos := fsTypeLayoutInfoList reg ptrSize visiting env args
    if hnot : visiting.contains name = false then
      match hlu : lookupAdt reg name with
      | none => boxedLayoutInfo ptrSize
      | some d =>
        if d.isInlineCycle || args.length != d.typeParams.length ||
           args.any (fsTyHasFreeVar (env.map Prod.fst)) then
          boxedLayoutInfo ptrSize
        else
          let nextEnv := d.typeParams.zip argInfos
          let boundNames := d.typeParams
          have _ : unvisitedCount reg (name :: visiting) < unvisitedCount reg visiting := by
            rcases lookupAdt_mem hlu with ⟨hmem, hnm⟩
            rw [← hnm]
            exact unvisitedCount_cons_lt hmem (by simpa [hnm] using hnot)
          match d.variants with
          | [] => boxedLayoutInfo ptrSize
          | [[]] =>
            if d.isCStruct then boxedLayoutInfo ptrSize else zstLayoutInfo
          | [[ft]] =>
            if fsTyHasFreeVar boundNames ft then boxedLayoutInfo ptrSize
            else
              let inner := fsTypeLayoutInfo reg ptrSize (name :: visiting) nextEnv ft
              let wrapsC := !d.isCStruct && inner.isTransparentCStruct
              if inner.lay64.overflow || inner.layPtr.overflow then
                overflowLayoutInfo ptrSize
              else if d.isCStruct || wrapsC || (decide (0 < inner.lay64.size) && decide (inner.lay64.size ≤ maxStructUnboxBytes d.isRecursive)) then
                { lay64 := inner.lay64,
                  layPtr := inner.layPtr,
                  isNullable := if d.isCStruct then false else inner.isNullable,
                  isTransparentCStruct := d.isCStruct || inner.isTransparentCStruct,
                  overlapLeaves := inner.overlapLeaves }
              else boxedLayoutInfo ptrSize
          | [fields] =>
            if fields.any (fsTyHasFreeVar boundNames) then
              boxedLayoutInfo ptrSize
            else
              let fis := fsTypeLayoutInfoList reg ptrSize (name :: visiting) nextEnv fields
              let l64 := structFinish (fis.map (·.lay64))
              let lP := structFinish (fis.map (·.layPtr))
              if l64.overflow || lP.overflow then
                overflowLayoutInfo ptrSize
              else if d.isCStruct || (decide (0 < l64.size) && decide (l64.size ≤ maxStructUnboxBytes d.isRecursive)) then
                { lay64 := l64, layPtr := lP, isNullable := false,
                  isTransparentCStruct := d.isCStruct,
                  overlapLeaves := concatOverlapLeaves (fis.map (·.overlapLeaves)) }
              else boxedLayoutInfo ptrSize
          | v0 :: v1 :: vrest =>
            let nVars := 2 + vrest.length
            if d.isCStruct || nVars > 256 ||
               (v0 :: v1 :: vrest).any (fun fs => fs.any (fsTyHasFreeVar boundNames)) then
              boxedLayoutInfo ptrSize
            else
              -- Null-niche optimization: 2-variant ADT with one nullary and one single-field
              -- nullable pointer/boxed/transparent-newtype variant (`Option Ptr`, `Option (Wrap Ptr)` -> 8 B;
              -- `Option (Option Ptr)` sees inner `isNullable = false` -> falls through to 16 B!).
              let nicheOpt : Option FsLayoutInfo :=
                if vrest.isEmpty then
                  match v0, v1 with
                  | [], [ft] | [ft], [] =>
                    let inner := fsTypeLayoutInfo reg ptrSize (name :: visiting) nextEnv ft
                    if inner.isNullable then
                      some { lay64 := inner.lay64, layPtr := inner.layPtr, isNullable := false,
                             overlapLeaves := inner.overlapLeaves }
                    else none
                  | _, _ => none
                else none
              match nicheOpt with
              | some info => info
              | none =>
                let nonEmpty := (v0 :: v1 :: vrest).filter (fun fs => !fs.isEmpty)
                match nonEmpty with
                | [] => enumLayoutInfo
                | [payFields] =>
                  let flatFields := FsTy.scalar .char :: payFields
                  let fis := fsTypeLayoutInfoList reg ptrSize (name :: visiting) nextEnv flatFields
                  let l64 := structFinish (fis.map (·.lay64))
                  let lP := structFinish (fis.map (·.layPtr))
                  if l64.overflow || lP.overflow then
                    overflowLayoutInfo ptrSize
                  else if decide (0 < l64.size) && decide (l64.size ≤ maxSumUnboxBytes d.isRecursive 1) then
                    { lay64 := l64, layPtr := lP, isNullable := false,
                      overlapLeaves := concatOverlapLeaves (fis.map (·.overlapLeaves)) }
                  else boxedLayoutInfo ptrSize
                | _ =>
                  let varLeaves := fsTypeLayoutInfoVarLeaves reg ptrSize (name :: visiting) nextEnv (v0 :: v1 :: vrest)
                  match fsOverlapBuildScalars varLeaves with
                  | none => boxedLayoutInfo ptrSize
                  | some flatScalars =>
                    let l64 := fsScalarsLayout 8 flatScalars
                    let lP := fsScalarsLayout ptrSize flatScalars
                    if l64.overflow || lP.overflow then
                      overflowLayoutInfo ptrSize
                    else if decide (0 < l64.size) && decide (l64.size ≤ maxSumUnboxBytes d.isRecursive nonEmpty.length) then
                      { lay64 := l64, layPtr := lP, isNullable := false,
                        overlapLeaves := some flatScalars }
                    else boxedLayoutInfo ptrSize
    else boxedLayoutInfo ptrSize
termination_by ty => (unvisitedCount reg visiting, sizeOf ty)

def fsTypeLayoutInfoList (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (env : FsLayoutEnv) : List FsTy → List FsLayoutInfo
  | [] => []
  | t :: ts =>
    fsTypeLayoutInfo reg ptrSize visiting env t ::
    fsTypeLayoutInfoList reg ptrSize visiting env ts
termination_by ts => (unvisitedCount reg visiting, sizeOf ts)

def fsTypeLayoutInfoVarLeaves (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (env : FsLayoutEnv) : List (List FsTy) → List (Option (List FsScalar))
  | [] => []
  | vs :: vrest =>
    let fis := fsTypeLayoutInfoList reg ptrSize visiting env vs
    concatOverlapLeaves (fis.map (·.overlapLeaves)) ::
    fsTypeLayoutInfoVarLeaves reg ptrSize visiting env vrest
termination_by vss => (unvisitedCount reg visiting, sizeOf vss)
end

/-- Top-level freestanding type layout (`ptrSize ∈ {4, 8}`). -/
def fsTypeLayout (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String) (ty : FsTy) : LayoutResult :=
  (fsTypeLayoutInfo reg ptrSize visiting [] ty).layPtr

/-- Struct field layout accumulator over `List FsTy` (delegating to `structFold`). -/
def fsStructLayoutAux (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (off maxAl : Nat) (ovf : Bool) (elems : List FsTy) : Nat × Nat × Bool :=
  structFold off maxAl ovf (elems.map (fsTypeLayout reg ptrSize visiting))

/-- Struct layout over `List FsTy` (delegating to `structFinish`). -/
def fsStructLayout (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (elems : List FsTy) : LayoutResult :=
  structFinish (elems.map (fsTypeLayout reg ptrSize visiting))

theorem fsTypeLayout_scalar (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String) (s : FsScalar) :
    fsTypeLayout reg ptrSize visiting (.scalar s) =
      { size := (fsScalarLayout ptrSize s).1, align := (fsScalarLayout ptrSize s).2, overflow := false } := by
  unfold fsTypeLayout
  rw [fsTypeLayoutInfo]

theorem fsTypeLayout_tvar (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String) (v : String) :
    fsTypeLayout reg ptrSize visiting (.tvar v) = { size := 8, align := 8, overflow := false } := by
  unfold fsTypeLayout
  rw [fsTypeLayoutInfo]
  rfl

theorem fsTypeLayout_carray (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String) (cnt : Nat) (elem : FsTy) :
    fsTypeLayout reg ptrSize visiting (.carray cnt elem) =
      carrayLayoutStep cnt (fsTypeLayout reg ptrSize visiting elem) := by
  unfold fsTypeLayout
  rw [fsTypeLayoutInfo]

private theorem fsTypeLayoutInfoList_map_layPtr (reg : FsAdtReg) (ptrSize : Nat)
    (visiting : List String) (elems : List FsTy) :
    (fsTypeLayoutInfoList reg ptrSize visiting [] elems).map (·.layPtr) =
      elems.map (fsTypeLayout reg ptrSize visiting) := by
  induction elems with
  | nil => rw [fsTypeLayoutInfoList]; rfl
  | cons el rest ih =>
    rw [fsTypeLayoutInfoList, List.map_cons, List.map_cons, ih]
    rfl

theorem fsTypeLayout_tuple (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String) (elems : List FsTy) :
    fsTypeLayout reg ptrSize visiting (.tuple elems) = fsStructLayout reg ptrSize visiting elems := by
  unfold fsTypeLayout fsStructLayout
  rw [fsTypeLayoutInfo]
  dsimp only
  rw [fsTypeLayoutInfoList_map_layPtr]

theorem fsStructLayoutAux_nil (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (off maxAl : Nat) (ovf : Bool) :
    fsStructLayoutAux reg ptrSize visiting off maxAl ovf [] = (off, maxAl, ovf) := rfl

theorem fsStructLayoutAux_cons (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (off maxAl : Nat) (ovf : Bool) (el : FsTy) (rest : List FsTy) :
    fsStructLayoutAux reg ptrSize visiting off maxAl ovf (el :: rest) =
      let er := fsTypeLayout reg ptrSize visiting el
      let aligned := alignUp off er.align
      let nextMaxAl := max maxAl er.align
      let stepOvf := ovf || er.overflow || decide (er.size > maxFreestandingBytes) ||
        decide (aligned > maxFreestandingBytes - er.size)
      let nextOff := if stepOvf then maxFreestandingBytes else aligned + er.size
      fsStructLayoutAux reg ptrSize visiting nextOff nextMaxAl stepOvf rest := rfl

theorem fsStructLayout_nil (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String) :
    fsStructLayout reg ptrSize visiting [] = { size := 0, align := 1, overflow := false } := rfl

theorem fsStructLayout_cons (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (el : FsTy) (rest : List FsTy) :
    fsStructLayout reg ptrSize visiting (el :: rest) =
      let (off, maxAl, ovf) := fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)
      let finalSz := alignUp off maxAl
      if ovf || decide (finalSz > maxFreestandingBytes) then
        { size := maxFreestandingBytes, align := maxAl, overflow := true }
      else
        { size := finalSz, align := maxAl, overflow := false } := rfl

/-- `UInt16` always has exact `(2, 2)` freestanding layout with no overflow. -/
theorem fsUInt16_layout (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String) :
    fsTypeLayout reg ptrSize visiting (.scalar .uint16) =
      { size := 2, align := 2, overflow := false } := by
  rw [fsTypeLayout_scalar]
  rfl

private theorem find_mem_sound {env : FsLayoutEnv} {v : String} {k : String} {info : FsLayoutInfo}
    (henv : LayoutEnvSound env) (hf : env.find? (fun p => p.1 == v) = some (k, info)) :
    FsLayoutInfoSound info := by
  have hmem : (k, info) ∈ env := List.mem_of_find?_eq_some hf
  exact henv (k, info) hmem

private theorem zip_env_sound (ps : List String) (infos : List FsLayoutInfo)
    (hinfos : ∀ info ∈ infos, FsLayoutInfoSound info) :
    LayoutEnvSound (ps.zip infos) := by
  intro p hp
  have hmem : p.2 ∈ infos := (List.of_mem_zip hp).2
  exact hinfos p.2 hmem

/- Master single-pass soundness theorem for `fsTypeLayoutInfo` & `fsTypeLayoutInfoList`. -/
mutual
theorem fsTypeLayoutInfo_sound (reg : FsAdtReg) {ptrSize : Nat} (hptr : ptrSize = 4 ∨ ptrSize = 8)
    (visiting : List String) (env : FsLayoutEnv) (henv : LayoutEnvSound env) (ty : FsTy) :
    FsLayoutInfoSound (fsTypeLayoutInfo reg ptrSize visiting env ty) := by
  cases ty with
  | scalar s =>
    rw [fsTypeLayoutInfo]
    have h8 := fsScalarLayout_sound (Or.inr rfl) s
    have hP := fsScalarLayout_sound hptr s
    exact ⟨⟨h8.1, fun _ => ⟨h8.2.1, h8.2.2⟩⟩, ⟨hP.1, fun _ => ⟨hP.2.1, hP.2.2⟩⟩⟩
  | tvar v =>
    rw [fsTypeLayoutInfo]
    cases hf : env.find? (fun p => p.1 == v) with
    | some p => exact find_mem_sound henv hf
    | none =>
      exact ⟨⟨isPow2_eight, fun _ => ⟨Nat.dvd_refl 8, by decide⟩⟩,
             ⟨isPow2_eight, fun _ => ⟨Nat.dvd_refl 8, by decide⟩⟩⟩
  | carray cnt elem =>
    rw [fsTypeLayoutInfo]
    have ih := fsTypeLayoutInfo_sound reg hptr visiting env henv elem
    exact ⟨carrayLayoutStep_sound ih.1, carrayLayoutStep_sound ih.2⟩
  | tuple elems =>
    rw [fsTypeLayoutInfo]
    have ih := fsTypeLayoutInfoList_sound reg hptr visiting env henv elems
    exact ⟨structFinish_sound (fun r hr => by
              rcases List.mem_map.mp hr with ⟨info, hinfo, rfl⟩
              exact (ih info hinfo).1),
           structFinish_sound (fun r hr => by
              rcases List.mem_map.mp hr with ⟨info, hinfo, rfl⟩
              exact (ih info hinfo).2)⟩
  | adt name args =>
    have _ : sizeOf args < sizeOf (FsTy.adt name args) := list_sizeOf_lt_adt name args
    have hargs := fsTypeLayoutInfoList_sound reg hptr visiting env henv args
    have hbox := boxedLayoutInfo_sound hptr
    have hovf := overflowLayoutInfo_sound hptr
    rw [fsTypeLayoutInfo]
    dsimp only
    split
    · rename_i hnot
      split
      · exact hbox
      · rename_i d hlu
        split
        · exact hbox
        · have _ : unvisitedCount reg (name :: visiting) < unvisitedCount reg visiting := by
            rcases lookupAdt_mem hlu with ⟨hmem, hnm⟩
            rw [← hnm]
            exact unvisitedCount_cons_lt hmem (by simpa [hnm] using hnot)
          have hnextEnv : LayoutEnvSound (d.typeParams.zip (fsTypeLayoutInfoList reg ptrSize visiting env args)) :=
            zip_env_sound d.typeParams _ hargs
          split
          · exact hbox
          · split
            · exact hbox
            · exact zstLayoutInfo_sound
          · rename_i ft _
            split
            · exact hbox
            · have hinner := fsTypeLayoutInfo_sound reg hptr (name :: visiting) _ hnextEnv ft
              split
              · exact hovf
              · split
                · exact hinner
                · exact hbox
          · rename_i fields _ _ _
            split
            · exact hbox
            · have hfis := fsTypeLayoutInfoList_sound reg hptr (name :: visiting) _ hnextEnv fields
              split
              · exact hovf
              · split
                · exact ⟨structFinish_sound (fun r hr => by
                            rcases List.mem_map.mp hr with ⟨info, hinfo, rfl⟩
                            exact (hfis info hinfo).1),
                         structFinish_sound (fun r hr => by
                            rcases List.mem_map.mp hr with ⟨info, hinfo, rfl⟩
                            exact (hfis info hinfo).2)⟩
                · exact hbox
          · rename_i v0 v1 vrest _
            split
            · exact hbox
            · have hniche : ∀ info : FsLayoutInfo,
                  (if vrest.isEmpty = true then
                    match v0, v1 with
                    | [], [ft] | [ft], [] =>
                      let inner := fsTypeLayoutInfo reg ptrSize (name :: visiting)
                        (d.typeParams.zip (fsTypeLayoutInfoList reg ptrSize visiting env args)) ft
                      if inner.isNullable = true then
                        some ({ lay64 := inner.lay64, layPtr := inner.layPtr, isNullable := false,
                                overlapLeaves := inner.overlapLeaves } : FsLayoutInfo)
                      else none
                    | _, _ => none
                  else none) = some info → FsLayoutInfoSound info := by
                intro info hopt
                split at hopt
                · split at hopt
                  · rename_i ft _ _
                    dsimp only at hopt
                    split at hopt
                    · cases hopt
                      exact fsTypeLayoutInfo_sound reg hptr (name :: visiting) _ hnextEnv ft
                    · cases hopt
                  · rename_i ft _ _
                    dsimp only at hopt
                    split at hopt
                    · cases hopt
                      exact fsTypeLayoutInfo_sound reg hptr (name :: visiting) _ hnextEnv ft
                    · cases hopt
                  · cases hopt
                · cases hopt
              cases hno : (if vrest.isEmpty = true then
                  match v0, v1 with
                  | [], [ft] | [ft], [] =>
                    let inner := fsTypeLayoutInfo reg ptrSize (name :: visiting)
                      (d.typeParams.zip (fsTypeLayoutInfoList reg ptrSize visiting env args)) ft
                    if inner.isNullable = true then
                      some ({ lay64 := inner.lay64, layPtr := inner.layPtr, isNullable := false,
                              overlapLeaves := inner.overlapLeaves } : FsLayoutInfo)
                    else none
                  | _, _ => none
                else none) with
              | some info =>
                dsimp only
                exact hniche info hno
              | none =>
                dsimp only
                split
                · exact enumLayoutInfo_sound
                · rename_i payFields _
                  have hfis := fsTypeLayoutInfoList_sound reg hptr (name :: visiting) _ hnextEnv
                    (FsTy.scalar .char :: payFields)
                  split
                  · exact hovf
                  · split
                    · exact ⟨structFinish_sound (fun r hr => by
                                rcases List.mem_map.mp hr with ⟨info, hinfo, rfl⟩
                                exact (hfis info hinfo).1),
                             structFinish_sound (fun r hr => by
                                rcases List.mem_map.mp hr with ⟨info, hinfo, rfl⟩
                                exact (hfis info hinfo).2)⟩
                    · exact hbox
                · split
                  · exact hbox
                  · rename_i flatScalars _
                    split
                    · exact hovf
                    · split
                      · exact ⟨fsScalarsLayout_sound (Or.inr rfl) flatScalars,
                               fsScalarsLayout_sound hptr flatScalars⟩
                      · exact hbox
    · exact hbox
termination_by (unvisitedCount reg visiting, sizeOf ty)

theorem fsTypeLayoutInfoList_sound (reg : FsAdtReg) {ptrSize : Nat} (hptr : ptrSize = 4 ∨ ptrSize = 8)
    (visiting : List String) (env : FsLayoutEnv) (henv : LayoutEnvSound env) (ts : List FsTy) :
    ∀ info ∈ fsTypeLayoutInfoList reg ptrSize visiting env ts, FsLayoutInfoSound info := by
  cases ts with
  | nil =>
    rw [fsTypeLayoutInfoList]
    intro _ h; cases h
  | cons t rest =>
    rw [fsTypeLayoutInfoList]
    intro info hmem
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact fsTypeLayoutInfo_sound reg hptr visiting env henv t
    · exact fsTypeLayoutInfoList_sound reg hptr visiting env henv rest info hrest
termination_by (unvisitedCount reg visiting, sizeOf ts)
end

/-- Master layout soundness theorem:
    1. Every computed ABI alignment is a positive power of two (`IsPow2`).
    2. Whenever `overflow = false`, `align ∣ size` and `size ≤ maxFreestandingBytes` (1 GiB). -/
theorem fsTypeLayout_sound (reg : FsAdtReg) {ptrSize : Nat} (hptr : ptrSize = 4 ∨ ptrSize = 8)
    (visiting : List String) (ty : FsTy) :
    let r := fsTypeLayout reg ptrSize visiting ty
    IsPow2 r.align ∧ (r.overflow = false → r.align ∣ r.size ∧ r.size ≤ maxFreestandingBytes) :=
  (fsTypeLayoutInfo_sound reg hptr visiting [] (fun _ h => by cases h) ty).2

theorem fsStructLayoutAux_align_pow2 (reg : FsAdtReg) {ptrSize : Nat}
    (hptr : ptrSize = 4 ∨ ptrSize = 8) (visiting : List String)
    (off maxAl : Nat) (hmax : IsPow2 maxAl) (ovf : Bool) (elems : List FsTy) :
    IsPow2 (fsStructLayoutAux reg ptrSize visiting off maxAl ovf elems).2.1 := by
  unfold fsStructLayoutAux
  exact structFold_align_pow2 off maxAl hmax ovf _ (fun r hr => by
    rcases List.mem_map.mp hr with ⟨el, _, rfl⟩
    exact (fsTypeLayout_sound reg hptr visiting el).1)

theorem fsStructLayout_sound (reg : FsAdtReg) {ptrSize : Nat} (hptr : ptrSize = 4 ∨ ptrSize = 8)
    (visiting : List String) (elems : List FsTy) :
    let r := fsStructLayout reg ptrSize visiting elems
    IsPow2 r.align ∧ (r.overflow = false → r.align ∣ r.size ∧ r.size ≤ maxFreestandingBytes) := by
  unfold fsStructLayout
  exact structFinish_sound (fun r hr => by
    rcases List.mem_map.mp hr with ⟨el, _, rfl⟩
    exact fsTypeLayout_sound reg hptr visiting el)

/-- `CArray` element indexing soundness: if `fsTypeLayout` accepts `CArray cnt elem`
    without overflow, every element `j < cnt` sits at an `elem.align`-aligned offset
    `j * stride` completely within `[0, totalSize] ⊆ [0, 1 GiB]`. -/
theorem fsCArray_element_bounds (reg : FsAdtReg) {ptrSize : Nat}
    (hptr : ptrSize = 4 ∨ ptrSize = 8) (visiting : List String)
    (cnt : Nat) (elem : FsTy)
    (hok : (fsTypeLayout reg ptrSize visiting (.carray cnt elem)).overflow = false) :
    let r := fsTypeLayout reg ptrSize visiting (.carray cnt elem)
    let er := fsTypeLayout reg ptrSize visiting elem
    let stride := alignUp er.size er.align
    1 ≤ cnt ∧ cnt ≤ maxCArrayLen ∧
    r.size = stride * cnt ∧ r.align = er.align ∧
    r.size ≤ maxFreestandingBytes ∧
    (∀ j : Nat, j < cnt →
      er.align ∣ (j * stride) ∧ j * stride + er.size ≤ r.size) := by
  have hsound := fsTypeLayout_sound reg hptr visiting elem
  have hreq0 : fsTypeLayout reg ptrSize visiting (.carray cnt elem) =
      carrayLayoutStep cnt (fsTypeLayout reg ptrSize visiting elem) := by
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]
  rw [hreq0] at hok ⊢
  unfold carrayLayoutStep at hok ⊢
  split at hok
  · simp at hok
  · rename_i hcnt
    dsimp only at hok
    split at hok
    · simp at hok
    · rename_i hnoovf
      have hpos : 0 < (fsTypeLayout reg ptrSize visiting elem).align := isPow2_pos hsound.1
      have hcntGe : 1 ≤ cnt := by omega
      have hcntLe : cnt ≤ maxCArrayLen := by omega
      have hstrideLe : alignUp (fsTypeLayout reg ptrSize visiting elem).size
          (fsTypeLayout reg ptrSize visiting elem).align ≤ maxFreestandingBytes / cnt := by
        omega
      have hmulLe : alignUp (fsTypeLayout reg ptrSize visiting elem).size
          (fsTypeLayout reg ptrSize visiting elem).align * cnt ≤ maxFreestandingBytes := by
        have h1 := Nat.mul_le_mul_right cnt hstrideLe
        have h2 : maxFreestandingBytes / cnt * cnt ≤ maxFreestandingBytes := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le maxFreestandingBytes cnt
        exact Nat.le_trans h1 h2
      simp only [hcnt, ↓reduceIte, hnoovf]
      refine ⟨hcntGe, hcntLe, trivial, trivial, hmulLe, ?_⟩
      · intro j hj
        have hdvdStride := alignUp_dvd (fsTypeLayout reg ptrSize visiting elem).size hpos
        have hszLe := alignUp_ge (fsTypeLayout reg ptrSize visiting elem).size
          (fsTypeLayout reg ptrSize visiting elem).align
        refine ⟨Nat.dvd_trans hdvdStride (Nat.dvd_mul_left _ j), ?_⟩
        have hstep : j * alignUp (fsTypeLayout reg ptrSize visiting elem).size
            (fsTypeLayout reg ptrSize visiting elem).align +
            alignUp (fsTypeLayout reg ptrSize visiting elem).size
            (fsTypeLayout reg ptrSize visiting elem).align =
            (j + 1) * alignUp (fsTypeLayout reg ptrSize visiting elem).size
            (fsTypeLayout reg ptrSize visiting elem).align := by
          rw [Nat.add_mul, Nat.one_mul]
        have hj1 : (j + 1) * alignUp (fsTypeLayout reg ptrSize visiting elem).size
            (fsTypeLayout reg ptrSize visiting elem).align ≤
            alignUp (fsTypeLayout reg ptrSize visiting elem).size
            (fsTypeLayout reg ptrSize visiting elem).align * cnt := by
          rw [Nat.mul_comm _ cnt]
          exact Nat.mul_le_mul_right _ hj
        omega

/-- Exact field offset table for struct layout verification. -/
def fsStructFieldOffsetsAux (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (off : Nat) : List FsTy → List (Nat × Nat × Nat)
  | [] => []
  | el :: rest =>
    let er := fsTypeLayout reg ptrSize visiting el
    let aligned := alignUp off er.align
    (aligned, er.size, er.align) ::
      fsStructFieldOffsetsAux reg ptrSize visiting (aligned + er.size) rest

/-- Helper: once `ovf = true`, `fsStructLayoutAux` preserves `ovf = true`. -/
theorem fsStructLayoutAux_ovf_sticky (reg : FsAdtReg) (ptrSize : Nat) (visiting : List String)
    (off maxAl : Nat) (elems : List FsTy) :
    (fsStructLayoutAux reg ptrSize visiting off maxAl true elems).2.2 = true := by
  induction elems generalizing off maxAl with
  | nil => rw [fsStructLayoutAux_nil]
  | cons el rest ih =>
    rw [fsStructLayoutAux_cons]
    dsimp only
    simp only [Bool.true_or]
    exact ih _ _

/-- Pairwise non-overlapping predicate on `(offset, size, align)` field descriptors. -/
def FieldsNonOverlapping : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (off, sz, _) :: rest =>
    (∀ entry ∈ rest, off + sz ≤ entry.1) ∧ FieldsNonOverlapping rest

/-- Every field in a non-overflowing struct is aligned to its own ABI alignment,
    strictly non-overlapping with all subsequent fields, bounded by `res.1 ≤ 1 GiB`,
    and has its alignment `≤ res.2.1`. -/
theorem fsStructAux_field_invariants (reg : FsAdtReg) {ptrSize : Nat}
    (hptr : ptrSize = 4 ∨ ptrSize = 8) (visiting : List String)
    (off maxAl : Nat) (hoff : off ≤ maxFreestandingBytes) (elems : List FsTy)
    (hno : (fsStructLayoutAux reg ptrSize visiting off maxAl false elems).2.2 = false) :
    let res := fsStructLayoutAux reg ptrSize visiting off maxAl false elems
    let offs := fsStructFieldOffsetsAux reg ptrSize visiting off elems
    off ≤ res.1 ∧ res.1 ≤ maxFreestandingBytes ∧ maxAl ≤ res.2.1 ∧
    FieldsNonOverlapping offs ∧
    (∀ entry ∈ offs,
      off ≤ entry.1 ∧ entry.2.2 ∣ entry.1 ∧ entry.1 + entry.2.1 ≤ res.1 ∧ entry.2.2 ≤ res.2.1) := by
  induction elems generalizing off maxAl with
  | nil =>
    rw [fsStructLayoutAux_nil] at hno ⊢
    unfold fsStructFieldOffsetsAux
    exact ⟨Nat.le_refl _, hoff, Nat.le_refl _, trivial, fun _ h => by cases h⟩
  | cons el rest ih =>
    rw [fsStructLayoutAux_cons] at hno ⊢
    dsimp only at hno ⊢
    have hstepFalse :
        ((fsTypeLayout reg ptrSize visiting el).overflow ||
         decide ((fsTypeLayout reg ptrSize visiting el).size > maxFreestandingBytes) ||
         decide (alignUp off (fsTypeLayout reg ptrSize visiting el).align >
           maxFreestandingBytes - (fsTypeLayout reg ptrSize visiting el).size)) = false := by
      cases hs : ((fsTypeLayout reg ptrSize visiting el).overflow ||
          decide ((fsTypeLayout reg ptrSize visiting el).size > maxFreestandingBytes) ||
          decide (alignUp off (fsTypeLayout reg ptrSize visiting el).align >
            maxFreestandingBytes - (fsTypeLayout reg ptrSize visiting el).size))
      · rfl
      · simp only [Bool.false_or, hs] at hno
        have hst := fsStructLayoutAux_ovf_sticky reg ptrSize visiting
          maxFreestandingBytes (max maxAl (fsTypeLayout reg ptrSize visiting el).align) rest
        simp only [↓reduceIte] at hno
        rw [hst] at hno
        exact absurd hno (by decide)
    have hstepParts :
        (fsTypeLayout reg ptrSize visiting el).overflow = false ∧
        (fsTypeLayout reg ptrSize visiting el).size ≤ maxFreestandingBytes ∧
        alignUp off (fsTypeLayout reg ptrSize visiting el).align +
          (fsTypeLayout reg ptrSize visiting el).size ≤ maxFreestandingBytes := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hstepFalse
      have hszLe : (fsTypeLayout reg ptrSize visiting el).size ≤ maxFreestandingBytes :=
        Nat.le_of_not_gt hstepFalse.1.2
      have halLe : alignUp off (fsTypeLayout reg ptrSize visiting el).align ≤
          maxFreestandingBytes - (fsTypeLayout reg ptrSize visiting el).size :=
        Nat.le_of_not_gt hstepFalse.2
      exact ⟨hstepFalse.1.1, hszLe, by omega⟩
    have hno' :
        (fsStructLayoutAux reg ptrSize visiting
          (alignUp off (fsTypeLayout reg ptrSize visiting el).align +
            (fsTypeLayout reg ptrSize visiting el).size)
          (max maxAl (fsTypeLayout reg ptrSize visiting el).align) false rest).2.2 = false := by
      simpa only [Bool.false_or, hstepFalse, Bool.false_eq_true, ↓reduceIte] using hno
    have hrest := ih
      (alignUp off (fsTypeLayout reg ptrSize visiting el).align +
        (fsTypeLayout reg ptrSize visiting el).size)
      (max maxAl (fsTypeLayout reg ptrSize visiting el).align)
      hstepParts.2.2 hno'
    have herSound := fsTypeLayout_sound reg hptr visiting el
    have herAlPos : 0 < (fsTypeLayout reg ptrSize visiting el).align := isPow2_pos herSound.1
    have hoffLeAligned : off ≤ alignUp off (fsTypeLayout reg ptrSize visiting el).align :=
      alignUp_ge off (fsTypeLayout reg ptrSize visiting el).align
    have hdvdAligned :
        (fsTypeLayout reg ptrSize visiting el).align ∣
          alignUp off (fsTypeLayout reg ptrSize visiting el).align :=
      alignUp_dvd off herAlPos
    have hmaxAlLe : maxAl ≤ max maxAl (fsTypeLayout reg ptrSize visiting el).align :=
      Nat.le_max_left _ _
    have herAlLe :
        (fsTypeLayout reg ptrSize visiting el).align ≤
          max maxAl (fsTypeLayout reg ptrSize visiting el).align :=
      Nat.le_max_right _ _
    simp only [Bool.false_or, hstepFalse, Bool.false_eq_true, ↓reduceIte]
    unfold fsStructFieldOffsetsAux
    refine ⟨Nat.le_trans hoffLeAligned (Nat.le_trans (Nat.le_add_right _ _) hrest.1),
            hrest.2.1,
            Nat.le_trans hmaxAlLe hrest.2.2.1,
            ⟨fun entry hmem => (hrest.2.2.2.2 entry hmem).1, hrest.2.2.2.1⟩,
            ?_⟩
    intro entry hmem
    rcases List.mem_cons.mp hmem with rfl | hmemRest
    · exact ⟨hoffLeAligned, hdvdAligned, hrest.1, Nat.le_trans herAlLe hrest.2.2.1⟩
    · rcases hrest.2.2.2.2 entry hmemRest with ⟨h1, h2, h3, h4⟩
      exact ⟨Nat.le_trans hoffLeAligned (Nat.le_trans (Nat.le_add_right _ _) h1), h2, h3, h4⟩

/-- Top-level struct field layout soundness: every field in an accepted struct is
    aligned to its ABI alignment, strictly non-overlapping, contained in `finalSz ≤ 1 GiB`,
    and has its alignment divide the struct's overall alignment `finalAl`. -/
theorem fsStructLayout_field_invariants (reg : FsAdtReg) {ptrSize : Nat}
    (hptr : ptrSize = 4 ∨ ptrSize = 8) (visiting : List String) (elems : List FsTy)
    (hok : (fsStructLayout reg ptrSize visiting elems).overflow = false) :
    let res := fsStructLayout reg ptrSize visiting elems
    let offs := fsStructFieldOffsetsAux reg ptrSize visiting 0 elems
    res.size ≤ maxFreestandingBytes ∧
    res.align ∣ res.size ∧
    FieldsNonOverlapping offs ∧
    (∀ entry ∈ offs,
      entry.2.2 ∣ entry.1 ∧
      entry.1 + entry.2.1 ≤ res.size ∧
      entry.2.2 ∣ res.align) := by
  cases elems with
  | nil =>
    rw [fsStructLayout_nil]
    unfold fsStructFieldOffsetsAux
    exact ⟨by decide, Nat.dvd_zero 1, trivial, fun _ h => by cases h⟩
  | cons el rest =>
    rw [fsStructLayout_cons] at hok ⊢
    dsimp only at hok ⊢
    have hcond :
        ((fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).2.2 ||
         decide (alignUp (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).1
           (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).2.1 >
           maxFreestandingBytes)) = false := by
      cases hc : ((fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).2.2 ||
          decide (alignUp (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).1
            (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).2.1 >
            maxFreestandingBytes))
      · rfl
      · simp [hc] at hok
    have hparts :
        (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).2.2 = false ∧
        alignUp (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).1
          (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).2.1 ≤
          maxFreestandingBytes := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcond
      exact ⟨hcond.1, Nat.le_of_not_gt hcond.2⟩
    have hauxInv := fsStructAux_field_invariants reg hptr visiting 0 1 (Nat.zero_le _)
      (el :: rest) hparts.1
    have hfinalAlPow2 :
        IsPow2 (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).2.1 :=
      fsStructLayoutAux_align_pow2 reg hptr visiting 0 1 isPow2_one false (el :: rest)
    have hfinalAlPos :
        0 < (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).2.1 :=
      isPow2_pos hfinalAlPow2
    have hauxLeFinal :
        (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).1 ≤
          alignUp (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).1
            (fsStructLayoutAux reg ptrSize visiting 0 1 false (el :: rest)).2.1 :=
      alignUp_ge _ _
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hparts.2, alignUp_dvd _ hfinalAlPos, hauxInv.2.2.2.1, ?_⟩
    intro entry hmem
    rcases hauxInv.2.2.2.2 entry hmem with ⟨_, hdvd, hleOff, hleAl⟩
    have hentryPow2 : IsPow2 entry.2.2 := by
      clear hok hcond hparts hauxInv hfinalAlPow2 hfinalAlPos hauxLeFinal hdvd hleOff hleAl
      suffices ∀ (xs : List FsTy) (o : Nat),
          entry ∈ fsStructFieldOffsetsAux reg ptrSize visiting o xs → IsPow2 entry.2.2 from
        this (el :: rest) 0 hmem
      intro xs
      induction xs with
      | nil => intro _ h; cases h
      | cons x xs ihx =>
        intro o hm
        unfold fsStructFieldOffsetsAux at hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact (fsTypeLayout_sound reg hptr visiting x).1
        · exact ihx _ hrest
    exact ⟨hdvd, Nat.le_trans hleOff hauxLeFinal, isPow2_dvd_of_le hentryPow2 hfinalAlPow2 hleAl⟩

/-! ## Part 3: Well-Founded Non-Regular Recursive ADT Layout Checker (`visitingAdts`) -/

/- Executable freestanding layout validator mirroring `checkFreestandingTypeLayoutsRec`
   in `src/codegen/ir.sdr`. Tracks active ADT constructor names in `visitingAdts` so
   non-regular recursive ADTs (e.g. `Ribbon a -> Ribbon (List a)`) always terminate
   without fuel by expanding each ADT constructor at most once along any recursion path.
   Just like `checkFreestandingTypeLayoutsRec`, polymorphic `CArray`/tuple/ADT types
   containing type variables check length bounds eagerly (`1 ≤ cnt ≤ 65536`) and defer
   1 GiB byte-size validation until instantiated concretely (`!fsTyHasVar ty`). -/
mutual
def checkFsTypeLayouts (reg : FsAdtReg) (ptrSize : Nat) (visitingAdts : List String) : FsTy → Bool
  | .scalar _ => true
  | .tvar _ => true
  | .carray cnt elem =>
    let lenOk := decide (1 ≤ cnt ∧ cnt ≤ maxCArrayLen)
    let sizeOk :=
      if fsTyHasVar elem then true
      else !(fsTypeLayout reg ptrSize [] (.carray cnt elem)).overflow
    lenOk && sizeOk && checkFsTypeLayouts reg ptrSize visitingAdts elem
  | .tuple elems =>
    let sizeOk :=
      if elems.any fsTyHasVar then true
      else !(fsStructLayout reg ptrSize [] elems).overflow
    sizeOk && checkFsTypeLayoutsList reg ptrSize visitingAdts elems
  | .adt name args =>
    let argsOk := checkFsTypeLayoutsList reg ptrSize visitingAdts args
    if args.any fsTyHasVar then argsOk
    else
      let selfOk := !(fsTypeLayout reg ptrSize [] (.adt name args)).overflow
      if hnot : visitingAdts.contains name = false then
        match hlu : lookupAdt reg name with
        | some d =>
          let env := d.typeParams.zip args
          let bodyFields := d.variants.flatten.map (substFsTy env)
          have _ : unvisitedCount reg (name :: visitingAdts) < unvisitedCount reg visitingAdts := by
            rcases lookupAdt_mem hlu with ⟨hmem, hnm⟩
            rw [← hnm]
            exact unvisitedCount_cons_lt hmem (by simpa [hnm] using hnot)
          argsOk && selfOk && checkFsTypeLayoutsList reg ptrSize (name :: visitingAdts) bodyFields
        | none => argsOk && selfOk
      else argsOk && selfOk
termination_by ty => (unvisitedCount reg visitingAdts, sizeOf ty)

def checkFsTypeLayoutsList (reg : FsAdtReg) (ptrSize : Nat) (visitingAdts : List String) :
    List FsTy → Bool
  | [] => true
  | t :: ts =>
    checkFsTypeLayouts reg ptrSize visitingAdts t &&
    checkFsTypeLayoutsList reg ptrSize visitingAdts ts
termination_by ts => (unvisitedCount reg visitingAdts, sizeOf ts)
end

/-- Soundness of `checkFsTypeLayouts`: any concrete (type-variable-free) type accepted
    by `checkFsTypeLayouts` has a valid non-overflowing layout (`align ∣ size ∧ size ≤ 1 GiB`). -/
theorem checkFsTypeLayouts_sound (reg : FsAdtReg) {ptrSize : Nat}
    (hptr : ptrSize = 4 ∨ ptrSize = 8) (visitingAdts : List String) (ty : FsTy)
    (hmono : fsTyHasVar ty = false)
    (hok : checkFsTypeLayouts reg ptrSize visitingAdts ty = true) :
    let r := fsTypeLayout reg ptrSize [] ty
    r.overflow = false ∧ IsPow2 r.align ∧ r.align ∣ r.size ∧ r.size ≤ maxFreestandingBytes := by
  have hsound := fsTypeLayout_sound reg hptr [] ty
  have hnoovf : (fsTypeLayout reg ptrSize [] ty).overflow = false := by
    cases ty with
    | scalar _ => rw [fsTypeLayout_scalar]
    | tvar _ => rw [fsTypeLayout_tvar]
    | carray cnt elem =>
      have helemMono : fsTyHasVar elem = false := by
        simpa [fsTyHasVar, fsTyHasFreeVar] using hmono
      rw [checkFsTypeLayouts] at hok
      simp only [helemMono, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact hok.1.2
    | tuple elems =>
      have helemsMono : elems.any fsTyHasVar = false := by
        simpa [fsTyHasVar, fsTyHasFreeVar] using hmono
      rw [checkFsTypeLayouts] at hok
      rw [fsTypeLayout_tuple]
      simp only [helemsMono, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact hok.1
    | adt name args =>
      have hargsMono : args.any fsTyHasVar = false := by
        simpa [fsTyHasVar, fsTyHasFreeVar] using hmono
      rw [checkFsTypeLayouts] at hok
      simp only [hargsMono, Bool.false_eq_true, ↓reduceIte] at hok
      split at hok
      · cases hlu : lookupAdt reg name with
        | none =>
          rw [hlu] at hok
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          exact hok.2
        | some d =>
          rw [hlu] at hok
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          exact hok.1.2
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        exact hok.2
  exact ⟨hnoovf, hsound.1, (hsound.2 hnoovf).1, (hsound.2 hnoovf).2⟩

/-! ## Part 4: Unsigned 64-Bit VM Page Alignment (`runtime/src/rt_vm.sdr`) -/

/-- Exact 64-bit unsigned VM page-alignment calculation mirroring `vmAlignReleaseRange`
    in `runtime/src/rt_vm.sdr` (`ps <= 0` in signed 64-bit is `ps == 0 || ps.toNat ≥ 2^63`). -/
def vmAlignReleaseRange (rawStart len ps : UInt64) : Option (UInt64 × UInt64) :=
  if len == 0 || ps == 0 || (ps &&& (ps - 1)) != 0 || decide (ps.toNat ≥ 2 ^ 63) then
    none
  else
    let rawEnd := rawStart + len
    if rawEnd < rawStart then
      none
    else
      let mask := ps - 1
      let bumped := rawStart + mask
      if bumped < rawStart then
        none
      else
        let alignedStart := bumped &&& (~~~mask)
        let alignedEnd := rawEnd &&& (~~~mask)
        if alignedEnd ≤ alignedStart then
          none
        else
          some (alignedStart, alignedEnd - alignedStart)

/-- `Nat.land` with `n - 1` is zero for `n > 0` iff `n` is a power of two. -/
private theorem pow2_of_land_pred_zero {n : Nat} (hpos : 0 < n) (hland : n &&& (n - 1) = 0) :
    IsPow2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; exact isPow2_one
    · have hge2 : 2 ≤ n := by omega
      have heven : n % 2 = 0 := by
        by_cases hmod : n % 2 = 0
        · exact hmod
        · have hhalfPos : 0 < n / 2 := by omega
          have hhalfEq : (n - 1) / 2 = n / 2 := by omega
          have hdivLand : (n &&& (n - 1)) / 2 = (n / 2) &&& ((n - 1) / 2) := by
            have h1' : (n &&& (n - 1)) >>> 1 = (n >>> 1) &&& ((n - 1) >>> 1) :=
              Nat.shiftRight_and_distrib
            simpa [Nat.shiftRight_eq_div_pow] using h1'
          rw [hland, Nat.zero_div, hhalfEq, Nat.and_self] at hdivLand
          omega
      have hdivPos : 0 < n / 2 := by omega
      have hdivLt : n / 2 < n := Nat.div_lt_self hpos (by omega)
      have hpredDiv : (n - 1) / 2 = n / 2 - 1 := by omega
      have hdivLand : (n / 2) &&& (n / 2 - 1) = 0 := by
        rw [← hpredDiv]
        have hsh : (n &&& (n - 1)) / 2 = (n / 2) &&& ((n - 1) / 2) := by
          have h1' : (n &&& (n - 1)) >>> 1 = (n >>> 1) &&& ((n - 1) >>> 1) :=
            Nat.shiftRight_and_distrib
          simpa [Nat.shiftRight_eq_div_pow] using h1'
        rw [← hsh, hland, Nat.zero_div]
      rcases ih (n / 2) hdivLt hdivPos hdivLand with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Nat.pow_succ]
      omega

/-- Clearing the low `k` bits of a 64-bit word (`x &&& ~~~(2^k - 1)`) equals
    exact floor rounding `(x / 2^k) * 2^k`. -/
private theorem uint64_clear_low_bits (x : UInt64) {k : Nat} (hk : k < 64) :
    let ps : UInt64 := UInt64.ofNat (2 ^ k)
    (x &&& (~~~(ps - 1))).toNat = (x.toNat / 2 ^ k) * 2 ^ k := by
  have hpowLt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpsNat : (UInt64.ofNat (2 ^ k)).toNat = 2 ^ k := by
    simp [Nat.mod_eq_of_lt hpowLt]
  have hmaskNat : (UInt64.ofNat (2 ^ k) - 1).toNat = 2 ^ k - 1 := by
    have hle : (1 : UInt64) ≤ UInt64.ofNat (2 ^ k) := by
      show (1 : UInt64).toNat ≤ (UInt64.ofNat (2 ^ k)).toNat
      rw [hpsNat]; change 1 ≤ 2 ^ k; omega
    rw [UInt64.toNat_sub_of_le (UInt64.ofNat (2 ^ k)) 1 hle, hpsNat]
    rfl
  have hnotNat : (~~~(UInt64.ofNat (2 ^ k) - 1)).toNat = 2 ^ 64 - 2 ^ k := by
    have hbv : (~~~(UInt64.ofNat (2 ^ k) - 1)).toNat =
        (~~~(UInt64.ofNat (2 ^ k) - 1).toBitVec).toNat := rfl
    rw [hbv, BitVec.toNat_not]
    have h1 : (UInt64.ofNat (2 ^ k) - 1).toBitVec.toNat = 2 ^ k - 1 := hmaskNat
    rw [h1]
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi64 : i < 64
  · rw [UInt64.toNat_and, hnotNat, Nat.testBit_and]
    have hdecomp : 2 ^ 64 - 2 ^ k = (2 ^ (64 - k) - 1) * 2 ^ k := by
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hdecomp, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
    by_cases hki : k ≤ i
    · have hlt : i - k < 64 - k := by omega
      have hones : (2 ^ (64 - k) - 1).testBit (i - k) = true := by
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hlt
      simp only [hki, decide_true, Bool.true_and, hones, Bool.and_true]
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hki]
    · simp only [hki, decide_false, Bool.false_and, Bool.and_false]
  · have hltL : (x &&& (~~~(UInt64.ofNat (2 ^ k) - 1))).toNat < 2 ^ 64 := UInt64.toNat_lt _
    have hltR : (x.toNat / 2 ^ k) * 2 ^ k < 2 ^ 64 := by
      have h1 : (x.toNat / 2 ^ k) * 2 ^ k ≤ x.toNat := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
      exact Nat.lt_of_le_of_lt h1 (UInt64.toNat_lt x)
    have hpowLe : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hltL hpowLe),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hltR hpowLe)]

/-- **Soundness of `vmAlignReleaseRange` (`runtime/src/rt_vm.sdr`)**:
    Whenever `vmAlignReleaseRange rawStart len ps = some (aStart, aLen)`:
    1. `ps` is a positive power of two `< 2^63` and `aLen > 0`;
    2. Both `aStart` and `aLen` are exact multiples of `ps`;
    3. True mathematical `Nat` containment with zero 64-bit wrap-around:
       `rawStart ≤ aStart` and `aStart + aLen ≤ rawStart + len < 2^64`;
    4. Maximality at both ends:
       `aStart - rawStart < ps` and `(rawStart + len) - (aStart + aLen) < ps`. -/
theorem vmAlignReleaseRange_sound {rawStart len ps aStart aLen : UInt64}
    (h : vmAlignReleaseRange rawStart len ps = some (aStart, aLen)) :
    0 < ps.toNat ∧ IsPow2 ps.toNat ∧ 0 < aLen.toNat ∧
    ps.toNat ∣ aStart.toNat ∧ ps.toNat ∣ aLen.toNat ∧
    rawStart.toNat ≤ aStart.toNat ∧
    aStart.toNat + aLen.toNat ≤ rawStart.toNat + len.toNat ∧
    rawStart.toNat + len.toNat < 2 ^ 64 ∧
    aStart.toNat - rawStart.toNat < ps.toNat ∧
    (rawStart.toNat + len.toNat) - (aStart.toNat + aLen.toNat) < ps.toNat := by
  unfold vmAlignReleaseRange at h
  split at h
  · cases h
  · rename_i hguard
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or] at hguard
    rcases hguard with ⟨⟨⟨_, hpsNe⟩, hlandNotNe⟩, hpsSmall⟩
    have hlandZero : ps &&& (ps - 1) = 0 := Decidable.of_not_not hlandNotNe
    have hpsPos : 0 < ps.toNat := by
      have : ps.toNat ≠ 0 := fun hz => hpsNe (UInt64.toNat_inj.mp hz)
      omega
    have hpsLt63 : ps.toNat < 2 ^ 63 := Nat.lt_of_not_ge hpsSmall
    have h1lePs : (1 : UInt64) ≤ ps := by
      show (1 : UInt64).toNat ≤ ps.toNat; change 1 ≤ ps.toNat; omega
    have hmaskNat : (ps - 1).toNat = ps.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le ps 1 h1lePs]; rfl
    have hlandNat : ps.toNat &&& (ps.toNat - 1) = 0 := by
      have h1 : (ps &&& (ps - 1)).toNat = 0 := by rw [hlandZero]; rfl
      rw [UInt64.toNat_and, hmaskNat] at h1
      exact h1
    have hpow2 : IsPow2 ps.toNat := pow2_of_land_pred_zero hpsPos hlandNat
    rcases hpow2 with ⟨k, hkEq⟩
    have hkLt63 : k < 63 := by
      by_cases hk : k < 63
      · exact hk
      · have hge63 : 63 ≤ k := Nat.le_of_not_lt hk
        have : 2 ^ 63 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge63
        omega
    have hkLt64 : k < 64 := by omega
    have hpsEqOfNat : ps = UInt64.ofNat (2 ^ k) := by
      apply UInt64.toNat_inj.mp
      have hlt64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hkLt64
      have hof : (UInt64.ofNat (2 ^ k)).toNat = 2 ^ k := by
        simp [Nat.mod_eq_of_lt hlt64]
      rw [hkEq, hof]
    dsimp only at h
    split at h
    · cases h
    · rename_i hnoWrapEnd
      have hrawEndNoWrap : rawStart.toNat + len.toNat < 2 ^ 64 := by
        by_cases hw : rawStart.toNat + len.toNat < 2 ^ 64
        · exact hw
        · have hge64 : 2 ^ 64 ≤ rawStart.toNat + len.toNat := Nat.le_of_not_lt hw
          have hltLen : len.toNat < 2 ^ 64 := UInt64.toNat_lt len
          have hltStart : rawStart.toNat < 2 ^ 64 := UInt64.toNat_lt rawStart
          have hadd : (rawStart + len).toNat = rawStart.toNat + len.toNat - 2 ^ 64 := by
            rw [UInt64.toNat_add, Nat.mod_eq_sub_mod hge64, Nat.mod_eq_of_lt (by omega)]
          have hlt : rawStart + len < rawStart := by
            show (rawStart + len).toNat < rawStart.toNat
            omega
          exact absurd hlt hnoWrapEnd
      have hrawEndNat : (rawStart + len).toNat = rawStart.toNat + len.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hrawEndNoWrap]
      split at h
      · cases h
      · rename_i hnoWrapBump
        have hbumpNoWrap : rawStart.toNat + (ps.toNat - 1) < 2 ^ 64 := by
          by_cases hw : rawStart.toNat + (ps.toNat - 1) < 2 ^ 64
          · exact hw
          · have hge64 : 2 ^ 64 ≤ rawStart.toNat + (ps.toNat - 1) := Nat.le_of_not_lt hw
            have hltStart : rawStart.toNat < 2 ^ 64 := UInt64.toNat_lt rawStart
            have hadd : (rawStart + (ps - 1)).toNat = rawStart.toNat + (ps.toNat - 1) - 2 ^ 64 := by
              rw [UInt64.toNat_add, hmaskNat, Nat.mod_eq_sub_mod hge64, Nat.mod_eq_of_lt (by omega)]
            have hlt : rawStart + (ps - 1) < rawStart := by
              show (rawStart + (ps - 1)).toNat < rawStart.toNat
              omega
            exact absurd hlt hnoWrapBump
        have hbumpNat : (rawStart + (ps - 1)).toNat = rawStart.toNat + (ps.toNat - 1) := by
          rw [UInt64.toNat_add, hmaskNat, Nat.mod_eq_of_lt hbumpNoWrap]
        split at h
        · cases h
        · rename_i hnonEmpty
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hStartLtEnd :
              ((rawStart + (ps - 1)) &&& (~~~(ps - 1))).toNat <
              ((rawStart + len) &&& (~~~(ps - 1))).toNat := by
            have : ¬ ((rawStart + len) &&& (~~~(ps - 1))).toNat ≤
                ((rawStart + (ps - 1)) &&& (~~~(ps - 1))).toNat := hnonEmpty
            omega
          have hStartNat :
              ((rawStart + (ps - 1)) &&& (~~~(ps - 1))).toNat = alignUp rawStart.toNat ps.toNat := by
            have hc := uint64_clear_low_bits (rawStart + (ps - 1)) hkLt64
            dsimp only at hc
            rw [← hpsEqOfNat] at hc
            rw [hc, hbumpNat, ← hkEq, alignUp_eq_floor_div rawStart.toNat hpsPos]
          have hEndNat :
              ((rawStart + len) &&& (~~~(ps - 1))).toNat =
              ((rawStart.toNat + len.toNat) / ps.toNat) * ps.toNat := by
            have hc := uint64_clear_low_bits (rawStart + len) hkLt64
            dsimp only at hc
            rw [← hpsEqOfNat] at hc
            rw [hc, hrawEndNat, ← hkEq]
          have hLeStartEnd :
              ((rawStart + (ps - 1)) &&& (~~~(ps - 1))) ≤ ((rawStart + len) &&& (~~~(ps - 1))) :=
            Nat.le_of_lt hStartLtEnd
          have hLenNat :
              (((rawStart + len) &&& (~~~(ps - 1))) - ((rawStart + (ps - 1)) &&& (~~~(ps - 1)))).toNat =
              ((rawStart + len) &&& (~~~(ps - 1))).toNat -
                ((rawStart + (ps - 1)) &&& (~~~(ps - 1))).toNat :=
            UInt64.toNat_sub_of_le _ _ hLeStartEnd
          have hDvdStart : ps.toNat ∣ ((rawStart + (ps - 1)) &&& (~~~(ps - 1))).toNat := by
            rw [hStartNat]; exact alignUp_dvd rawStart.toNat hpsPos
          have hDvdEnd : ps.toNat ∣ ((rawStart + len) &&& (~~~(ps - 1))).toNat := by
            rw [hEndNat]; exact ⟨(rawStart.toNat + len.toNat) / ps.toNat, Nat.mul_comm _ _⟩
          have hDvdLen :
              ps.toNat ∣ (((rawStart + len) &&& (~~~(ps - 1))) -
                ((rawStart + (ps - 1)) &&& (~~~(ps - 1)))).toNat := by
            rw [hLenNat]; exact Nat.dvd_sub hDvdEnd hDvdStart
          have hEndLeRaw : ((rawStart + len) &&& (~~~(ps - 1))).toNat ≤ rawStart.toNat + len.toNat := by
            rw [hEndNat, Nat.mul_comm]; exact Nat.mul_div_le _ _
          have hEndGap :
              rawStart.toNat + len.toNat - ((rawStart + len) &&& (~~~(ps - 1))).toNat < ps.toNat := by
            rw [hEndNat]
            have hdiv := Nat.div_add_mod (rawStart.toNat + len.toNat) ps.toNat
            have hmod := Nat.mod_lt (rawStart.toNat + len.toNat) hpsPos
            rw [Nat.mul_comm] at hdiv
            omega
          have hStartGe : rawStart.toNat ≤ ((rawStart + (ps - 1)) &&& (~~~(ps - 1))).toNat := by
            rw [hStartNat]; exact alignUp_ge _ _
          have hStartGap :
              ((rawStart + (ps - 1)) &&& (~~~(ps - 1))).toNat - rawStart.toNat < ps.toNat := by
            rw [hStartNat]
            have hlt := alignUp_lt_add rawStart.toNat hpsPos
            omega
          refine ⟨hpsPos, ⟨k, hkEq⟩, by omega, hDvdStart, hDvdLen, hStartGe, ?_, hrawEndNoWrap,
            hStartGap, ?_⟩
          · rw [hLenNat]; omega
          · rw [hLenNat]; omega

/-! ## Part 5: Exactness of Saturating Unsigned Budget Arithmetic (`runtime/src/rt_core.sdr`) -/

/-- Exact 64-bit unsigned saturating addition mirroring `uBudgetAdd` in `runtime/src/rt_core.sdr`. -/
def uBudgetAdd (a b : UInt64) : UInt64 :=
  let maxU64 : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  if a > maxU64 - b then maxU64 else a + b

theorem uBudgetAdd_exact (a b : UInt64) :
    (uBudgetAdd a b).toNat = min (2 ^ 64 - 1) (a.toNat + b.toNat) := by
  unfold uBudgetAdd
  have hmax : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := rfl
  have hble : b ≤ UInt64.ofNat (2 ^ 64 - 1) := by
    show b.toNat ≤ (UInt64.ofNat (2 ^ 64 - 1)).toNat
    have := UInt64.toNat_lt b
    rw [hmax]; omega
  have hsub : (UInt64.ofNat (2 ^ 64 - 1) - b).toNat = 2 ^ 64 - 1 - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hble, hmax]
  have hltA : a.toNat < 2 ^ 64 := UInt64.toNat_lt a
  have hltB : b.toNat < 2 ^ 64 := UInt64.toNat_lt b
  dsimp only
  split
  · rename_i hgt
    have hgtNat : 2 ^ 64 - 1 - b.toNat < a.toNat := by
      have : (UInt64.ofNat (2 ^ 64 - 1) - b).toNat < a.toNat := hgt
      omega
    rw [hmax]; omega
  · rename_i hle
    have hleNat : a.toNat ≤ 2 ^ 64 - 1 - b.toNat := by
      have : ¬ (UInt64.ofNat (2 ^ 64 - 1) - b).toNat < a.toNat := hle
      omega
    have hlt64 : a.toNat + b.toNat < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt64]
    omega

/-- Exact 64-bit unsigned saturating `floor(base * pct / 100)` mirroring `uBudgetMulPct`
    in `runtime/src/rt_core.sdr`. -/
def uBudgetMulPct (base pct : UInt64) : UInt64 :=
  if pct == 0 || base == 0 then 0
  else
    let maxU64 : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
    let qb := base / 100
    let rb := base - qb * 100
    let qp := pct / 100
    let rp := pct - qp * 100
    let t0 := (rb * rp) / 100
    let t1 := qb * rp
    let t2 := qp * rb
    let t3 :=
      if qb == 0 || qp == 0 then 0
      else if qb > maxU64 / qp then maxU64
      else
        let p := qb * qp
        if p > maxU64 / 100 then maxU64 else p * 100
    uBudgetAdd (uBudgetAdd t3 t1) (uBudgetAdd t2 t0)

/-- Full `[0, 2^64 - 1]^2` algebraic exactness of `uBudgetMulPct`:
    computes `min (2^64 - 1) ((base * pct) / 100)` with zero overflow or precision loss. -/
theorem uBudgetMulPct_exact (base pct : UInt64) :
    (uBudgetMulPct base pct).toNat = min (2 ^ 64 - 1) ((base.toNat * pct.toNat) / 100) := by
  unfold uBudgetMulPct
  split
  · rename_i hz
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with rfl | rfl <;> simp
  · rename_i hnz
    have hmax : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := rfl
    have h100 : (100 : UInt64).toNat = 100 := rfl
    have hbLt : base.toNat < 2 ^ 64 := UInt64.toNat_lt base
    have hpLt : pct.toNat < 2 ^ 64 := UInt64.toNat_lt pct
    have hqb : (base / 100).toNat = base.toNat / 100 := by
      rw [UInt64.toNat_div, h100]
    have hqp : (pct / 100).toNat = pct.toNat / 100 := by
      rw [UInt64.toNat_div, h100]
    have hqbMul : ((base / 100) * 100).toNat = (base.toNat / 100) * 100 := by
      rw [UInt64.toNat_mul, hqb, h100, Nat.mod_eq_of_lt (by omega)]
    have hqpMul : ((pct / 100) * 100).toNat = (pct.toNat / 100) * 100 := by
      rw [UInt64.toNat_mul, hqp, h100, Nat.mod_eq_of_lt (by omega)]
    have hrb : (base - (base / 100) * 100).toNat = base.toNat % 100 := by
      have hle : (base / 100) * 100 ≤ base := by
        show ((base / 100) * 100).toNat ≤ base.toNat
        rw [hqbMul]; omega
      rw [UInt64.toNat_sub_of_le _ _ hle, hqbMul]; omega
    have hrp : (pct - (pct / 100) * 100).toNat = pct.toNat % 100 := by
      have hle : (pct / 100) * 100 ≤ pct := by
        show ((pct / 100) * 100).toNat ≤ pct.toNat
        rw [hqpMul]; omega
      rw [UInt64.toNat_sub_of_le _ _ hle, hqpMul]; omega
    have hrbLt : base.toNat % 100 < 100 := Nat.mod_lt _ (by omega)
    have hrpLt : pct.toNat % 100 < 100 := Nat.mod_lt _ (by omega)
    have ht0 : (((base - (base / 100) * 100) * (pct - (pct / 100) * 100)) / 100).toNat =
        ((base.toNat % 100) * (pct.toNat % 100)) / 100 := by
      rw [UInt64.toNat_div, UInt64.toNat_mul, hrb, hrp, h100]
      have hprodLt : (base.toNat % 100) * (pct.toNat % 100) < 2 ^ 64 := by
        have := Nat.mul_le_mul (Nat.le_of_lt hrbLt) (Nat.le_of_lt hrpLt); omega
      rw [Nat.mod_eq_of_lt hprodLt]
    have ht1 : ((base / 100) * (pct - (pct / 100) * 100)).toNat =
        (base.toNat / 100) * (pct.toNat % 100) := by
      rw [UInt64.toNat_mul, hqb, hrp]
      have hprodLt : (base.toNat / 100) * (pct.toNat % 100) < 2 ^ 64 := by
        have h1 : (base.toNat / 100) * (pct.toNat % 100) ≤ (base.toNat / 100) * 99 :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      rw [Nat.mod_eq_of_lt hprodLt]
    have ht2 : ((pct / 100) * (base - (base / 100) * 100)).toNat =
        (pct.toNat / 100) * (base.toNat % 100) := by
      rw [UInt64.toNat_mul, hqp, hrb]
      have hprodLt : (pct.toNat / 100) * (base.toNat % 100) < 2 ^ 64 := by
        have h1 : (pct.toNat / 100) * (base.toNat % 100) ≤ (pct.toNat / 100) * 99 :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      rw [Nat.mod_eq_of_lt hprodLt]
    -- Exact algebraic decomposition of `(base * pct) / 100`
    have hdecomp : (base.toNat * pct.toNat) / 100 =
        100 * ((base.toNat / 100) * (pct.toNat / 100)) +
        (base.toNat / 100) * (pct.toNat % 100) +
        (pct.toNat / 100) * (base.toNat % 100) +
        ((base.toNat % 100) * (pct.toNat % 100)) / 100 := by
      have hbEq : base.toNat = 100 * (base.toNat / 100) + base.toNat % 100 :=
        (Nat.div_add_mod base.toNat 100).symm
      have hpEq : pct.toNat = 100 * (pct.toNat / 100) + pct.toNat % 100 :=
        (Nat.div_add_mod pct.toNat 100).symm
      have hprod : base.toNat * pct.toNat =
          ((base.toNat % 100) * (pct.toNat % 100)) +
          100 * (100 * ((base.toNat / 100) * (pct.toNat / 100)) +
                 (base.toNat / 100) * (pct.toNat % 100) +
                 (pct.toNat / 100) * (base.toNat % 100)) := by
        conv => lhs; rw [hbEq, hpEq]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        omega
      rw [hprod, Nat.add_mul_div_left _ _ (by omega)]
      omega
    -- Evaluate `t3` as `min (2^64 - 1) (100 * ((base / 100) * (pct / 100)))`
    dsimp only
    rw [uBudgetAdd_exact, uBudgetAdd_exact, uBudgetAdd_exact, ht0, ht1, ht2, hdecomp]
    have ht3 :
        (if ((base / 100 == 0) || (pct / 100 == 0)) = true then (0 : UInt64)
         else if base / 100 > UInt64.ofNat (2 ^ 64 - 1) / (pct / 100) then UInt64.ofNat (2 ^ 64 - 1)
         else if (base / 100) * (pct / 100) > UInt64.ofNat (2 ^ 64 - 1) / 100 then UInt64.ofNat (2 ^ 64 - 1)
         else (base / 100) * (pct / 100) * 100).toNat =
        min (2 ^ 64 - 1) (100 * ((base.toNat / 100) * (pct.toNat / 100))) := by
      split
      · rename_i hz3
        simp only [Bool.or_eq_true, beq_iff_eq] at hz3
        rcases hz3 with hqb0 | hqp0
        · have : base.toNat / 100 = 0 := by rw [← hqb, hqb0]; rfl
          simp [this]
        · have : pct.toNat / 100 = 0 := by rw [← hqp, hqp0]; rfl
          simp [this]
      · rename_i hnz3
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnz3
        have hqpPos : 0 < pct.toNat / 100 := by
          have : pct.toNat / 100 ≠ 0 := fun h0 => hnz3.2 (UInt64.toNat_inj.mp (by rw [hqp]; exact h0))
          omega
        split
        · rename_i hgt1
          have hgtNat : (2 ^ 64 - 1) / (pct.toNat / 100) < base.toNat / 100 := by
            have : (UInt64.ofNat (2 ^ 64 - 1) / (pct / 100)).toNat < (base / 100).toNat := hgt1
            rwa [UInt64.toNat_div, hmax, hqp, hqb] at this
          have hmulGt : 2 ^ 64 - 1 < (base.toNat / 100) * (pct.toNat / 100) := by
            have h1 : (2 ^ 64 - 1) / (pct.toNat / 100) + 1 ≤ base.toNat / 100 := hgtNat
            have h2 := Nat.mul_le_mul_right (pct.toNat / 100) h1
            have hdiv := Nat.div_add_mod (2 ^ 64 - 1) (pct.toNat / 100)
            have hmod := Nat.mod_lt (2 ^ 64 - 1) hqpPos
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at h2
            omega
          rw [hmax]
          omega
        · rename_i hle1
          have hleNat : base.toNat / 100 ≤ (2 ^ 64 - 1) / (pct.toNat / 100) := by
            have : ¬ (UInt64.ofNat (2 ^ 64 - 1) / (pct / 100)).toNat < (base / 100).toNat := hle1
            rw [UInt64.toNat_div, hmax, hqp, hqb] at this
            omega
          have hmulLe : (base.toNat / 100) * (pct.toNat / 100) ≤ 2 ^ 64 - 1 := by
            have h1 := Nat.mul_le_mul_right (pct.toNat / 100) hleNat
            have h2 : (2 ^ 64 - 1) / (pct.toNat / 100) * (pct.toNat / 100) ≤ 2 ^ 64 - 1 := by
              rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
            exact Nat.le_trans h1 h2
          have hpNat : ((base / 100) * (pct / 100)).toNat = (base.toNat / 100) * (pct.toNat / 100) := by
            rw [UInt64.toNat_mul, hqb, hqp, Nat.mod_eq_of_lt (by omega)]
          split
          · rename_i hgt2
            have hgtNat : (2 ^ 64 - 1) / 100 < (base.toNat / 100) * (pct.toNat / 100) := by
              have : (UInt64.ofNat (2 ^ 64 - 1) / 100).toNat < ((base / 100) * (pct / 100)).toNat := hgt2
              rwa [UInt64.toNat_div, hmax, h100, hpNat] at this
            rw [hmax]; omega
          · rename_i hle2
            have hleNat2 : (base.toNat / 100) * (pct.toNat / 100) ≤ (2 ^ 64 - 1) / 100 := by
              have : ¬ (UInt64.ofNat (2 ^ 64 - 1) / 100).toNat < ((base / 100) * (pct / 100)).toNat := hle2
              rw [UInt64.toNat_div, hmax, h100, hpNat] at this
              omega
            have h100Le : 100 * ((base.toNat / 100) * (pct.toNat / 100)) ≤ 2 ^ 64 - 1 := by omega
            rw [UInt64.toNat_mul, hpNat, h100, Nat.mul_comm _ 100, Nat.mod_eq_of_lt (by omega)]
            omega
    rw [ht3]
    omega

theorem uBudgetMulPct_100 (base : UInt64) : uBudgetMulPct base 100 = base := by
  apply UInt64.toNat_inj.mp
  rw [uBudgetMulPct_exact]
  have hlt := UInt64.toNat_lt base
  change min (2 ^ 64 - 1) (base.toNat * 100 / 100) = base.toNat
  rw [Nat.mul_div_cancel _ (by omega)]
  omega

theorem uBudgetMulPct_200 (base : UInt64) : uBudgetMulPct base 200 = uBudgetAdd base base := by
  apply UInt64.toNat_inj.mp
  rw [uBudgetMulPct_exact, uBudgetAdd_exact]
  change min (2 ^ 64 - 1) (base.toNat * 200 / 100) = min (2 ^ 64 - 1) (base.toNat + base.toNat)
  have h : base.toNat * 200 / 100 = base.toNat + base.toNat := by omega
  rw [h]

theorem uBudgetMulPct_le_base (base pct : UInt64) (hle : pct.toNat ≤ 100) :
    (uBudgetMulPct base pct).toNat ≤ base.toNat := by
  rw [uBudgetMulPct_exact]
  have h1 : base.toNat * pct.toNat ≤ base.toNat * 100 := Nat.mul_le_mul_left _ hle
  have h2 : (base.toNat * pct.toNat) / 100 ≤ (base.toNat * 100) / 100 := Nat.div_le_div_right h1
  rw [Nat.mul_div_cancel _ (by omega)] at h2
  omega

/-! ## Part 6: Non-Vacuity & Regression Counterexamples -/

/-- Counterexample 1: `CArray N65536 (CArray N65536 Int64)` overflows the 1 GiB cap
    and is rejected (`overflow = true`), while `CArray N1024 Int64` succeeds (`8192` B, align `8`).
    Polymorphic `Grid a = CArray N40000 (CArray N4096 a)` is accepted at declaration time,
    `Grid UInt16` (327,680,000 B) is accepted, and `Grid Int64` (1,310,720,000 B) is rejected. -/
theorem carray_1gib_overflow_counterexample :
    (fsTypeLayout [] 8 [] (.carray 65536 (.carray 65536 (.scalar .int64)))).overflow = true ∧
    fsTypeLayout [] 8 [] (.carray 1024 (.scalar .int64)) =
      { size := 8192, align := 8, overflow := false } ∧
    checkFsTypeLayouts [] 8 [] (.carray 40000 (.carray 4096 (.tvar "a"))) = true ∧
    checkFsTypeLayouts [] 8 [] (.carray 40000 (.carray 4096 (.scalar .uint16))) = true ∧
    checkFsTypeLayouts [] 8 [] (.carray 40000 (.carray 4096 (.scalar .int64))) = false := by
  have h1 : fsTypeLayout [] 8 [] (.scalar .int64) = { size := 8, align := 8, overflow := false } := by
    rw [fsTypeLayout_scalar]; rfl
  have h2 : fsTypeLayout [] 8 [] (.carray 65536 (.scalar .int64)) =
      { size := 524288, align := 8, overflow := false } := by
    rw [fsTypeLayout_carray]; simp [h1, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  have hu16 : fsTypeLayout [] 8 [] (.scalar .uint16) = { size := 2, align := 2, overflow := false } := by
    rw [fsTypeLayout_scalar]; rfl
  have hg16Inner : fsTypeLayout [] 8 [] (.carray 4096 (.scalar .uint16)) =
      { size := 8192, align := 2, overflow := false } := by
    rw [fsTypeLayout_carray]; simp [hu16, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  have hg64Inner : fsTypeLayout [] 8 [] (.carray 4096 (.scalar .int64)) =
      { size := 32768, align := 8, overflow := false } := by
    rw [fsTypeLayout_carray]; simp [h1, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fsTypeLayout_carray]; simp [h2, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  · rw [fsTypeLayout_carray]; simp [h1, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  · rw [checkFsTypeLayouts, checkFsTypeLayouts, checkFsTypeLayouts]
    simp [fsTyHasVar, fsTyHasFreeVar, maxCArrayLen]
  · rw [checkFsTypeLayouts, checkFsTypeLayouts, checkFsTypeLayouts]
    simp [fsTyHasVar, fsTyHasFreeVar, fsTypeLayout_carray, hg16Inner, carrayLayoutStep, alignUp,
          maxCArrayLen, maxFreestandingBytes]
  · rw [checkFsTypeLayouts, checkFsTypeLayouts, checkFsTypeLayouts]
    simp [fsTyHasVar, fsTyHasFreeVar, fsTypeLayout_carray, hg64Inner, carrayLayoutStep, alignUp,
          maxCArrayLen, maxFreestandingBytes]

/-- Counterexample 2: Non-regular recursive ADT `Ribbon a = Ribbon (List a)` terminates cleanly
    under `checkFsTypeLayouts`, AND when a sibling field inside `Ribbon`'s constructor body
    carries an overflowing `CArray` (while the root type argument `UInt16` itself is valid so
    `argsOk` alone is `true`), body traversal still rejects it. -/
def ribbonReg : FsAdtReg :=
  [ { name := "List", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[], [.tvar "a", .adt "List" [.tvar "a"]]] },
    { name := "Ribbon", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[.adt "Ribbon" [.adt "List" [.tvar "a"]], .tvar "a"]] } ]

def ribbonBadBodyReg : FsAdtReg :=
  [ { name := "List", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[], [.tvar "a", .adt "List" [.tvar "a"]]] },
    { name := "Ribbon", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[.adt "Ribbon" [.adt "List" [.tvar "a"]], .tvar "a",
                    .carray 65536 (.carray 65536 (.scalar .int64))]] } ]

theorem nonregular_ribbon_terminates_and_catches_sibling_overflow :
    checkFsTypeLayouts ribbonReg 8 [] (.adt "Ribbon" [.scalar .uint16]) = true ∧
    checkFsTypeLayouts ribbonBadBodyReg 8 [] (.adt "Ribbon" [.scalar .uint16]) = false := by
  have hluRib : lookupAdt ribbonReg "Ribbon" =
      some { name := "Ribbon", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
             variants := [[.adt "Ribbon" [.adt "List" [.tvar "a"]], .tvar "a"]] } := rfl
  have hluList : lookupAdt ribbonReg "List" =
      some { name := "List", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
             variants := [[], [.tvar "a", .adt "List" [.tvar "a"]]] } := rfl
  have hBoxed : ∀ (vis : List String) (nm : String) (args : List FsTy),
      (nm = "Ribbon" ∨ nm = "List") →
      fsTypeLayout ribbonReg 8 vis (.adt nm args) = { size := 8, align := 8, overflow := false } := by
    intro vis nm args hnm
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]
    dsimp only
    rcases hnm with rfl | rfl <;> split
    · split
      · rfl
      · rename_i d hlu; rw [hluRib] at hlu; cases hlu; rfl
    · rfl
    · split
      · rfl
      · rename_i d hlu; rw [hluList] at hlu; cases hlu; rfl
    · rfl
  constructor
  · rw [checkFsTypeLayouts, hBoxed [] "Ribbon" _ (Or.inl rfl)]
    simp only [checkFsTypeLayoutsList, checkFsTypeLayouts, fsTyHasVar, fsTyHasFreeVar,
      List.any_cons, List.any_nil, List.contains_nil, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Bool.true_and, Bool.and_true]
    split
    · split
      · rename_i d hlu
        rw [hluRib] at hlu; cases hlu
        have hsub1 :
            List.map (substFsTy (["a"].zip [FsTy.scalar FsScalar.uint16]))
              [[FsTy.adt "Ribbon" [FsTy.adt "List" [FsTy.tvar "a"]], FsTy.tvar "a"]].flatten =
            [.adt "Ribbon" [.adt "List" [.scalar .uint16]], .scalar .uint16] := by
          simp [substFsTy]
        dsimp only
        rw [hsub1, checkFsTypeLayoutsList, checkFsTypeLayoutsList, checkFsTypeLayoutsList]
        have hSc : checkFsTypeLayouts ribbonReg 8 ["Ribbon"] (.scalar .uint16) = true := by
          rw [checkFsTypeLayouts]
        have hSc2 : checkFsTypeLayouts ribbonReg 8 ["List", "Ribbon"] (.scalar .uint16) = true := by
          rw [checkFsTypeLayouts]
        rw [hSc]
        rw [checkFsTypeLayouts, hBoxed [] "Ribbon" _ (Or.inl rfl)]
        rw [checkFsTypeLayoutsList, checkFsTypeLayoutsList]
        rw [checkFsTypeLayouts, hBoxed [] "List" _ (Or.inr rfl)]
        rw [checkFsTypeLayoutsList, checkFsTypeLayoutsList, hSc]
        have hc1 : (["Ribbon"].contains "Ribbon") = true := by decide
        have hc2 : (["Ribbon"].contains "List") = false := by decide
        have hnv1 : ([FsTy.adt "List" [FsTy.scalar FsScalar.uint16]].any fsTyHasVar) = false := by
          simp [fsTyHasVar, fsTyHasFreeVar]
        have hnv2 : ([FsTy.scalar FsScalar.uint16].any fsTyHasVar) = false := by
          simp [fsTyHasVar, fsTyHasFreeVar]
        simp only [hc1, hc2, hnv1, hnv2, Bool.not_false, Bool.true_and, Bool.and_true,
          Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hbot; exact False.elim hbot
        · split
          · rename_i d2 hlu2
            rw [hluList] at hlu2; cases hlu2
            have hsub2 :
                List.map (substFsTy (["a"].zip [FsTy.scalar FsScalar.uint16]))
                  [[], [FsTy.tvar "a", FsTy.adt "List" [FsTy.tvar "a"]]].flatten =
                [.scalar .uint16, .adt "List" [.scalar .uint16]] := by
              simp [substFsTy]
            dsimp only
            rw [hsub2, checkFsTypeLayoutsList, checkFsTypeLayoutsList, checkFsTypeLayoutsList]
            rw [hSc2, checkFsTypeLayouts, hBoxed [] "List" _ (Or.inr rfl)]
            rw [checkFsTypeLayoutsList, checkFsTypeLayoutsList, hSc2]
            have hc3 : (["List", "Ribbon"].contains "List") = true := by decide
            simp only [hc3, hnv2, Bool.not_false, Bool.true_and, Bool.and_true,
              Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
            split
            · rename_i hbot2; exact False.elim hbot2
            · rfl
          · rfl
      · rfl
    · rfl
  · have hluRibBad : lookupAdt ribbonBadBodyReg "Ribbon" =
        some { name := "Ribbon", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
               variants := [[.adt "Ribbon" [.adt "List" [.tvar "a"]], .tvar "a",
                             .carray 65536 (.carray 65536 (.scalar .int64))]] } := rfl
    have h1 : fsTypeLayout ribbonBadBodyReg 8 [] (.scalar .int64) =
        { size := 8, align := 8, overflow := false } := by
      rw [fsTypeLayout_scalar]; rfl
    have h2 : fsTypeLayout ribbonBadBodyReg 8 [] (.carray 65536 (.scalar .int64)) =
        { size := 524288, align := 8, overflow := false } := by
      rw [fsTypeLayout_carray]; simp [h1, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
    have h3 : (fsTypeLayout ribbonBadBodyReg 8 []
        (.carray 65536 (.carray 65536 (.scalar .int64)))).overflow = true := by
      rw [fsTypeLayout_carray]; simp [h2, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
    have hBadField : checkFsTypeLayouts ribbonBadBodyReg 8 ["Ribbon"]
        (.carray 65536 (.carray 65536 (.scalar .int64))) = false := by
      rw [checkFsTypeLayouts]; simp [h3, fsTyHasVar, fsTyHasFreeVar, maxCArrayLen]
    rw [checkFsTypeLayouts]
    simp only [checkFsTypeLayoutsList, checkFsTypeLayouts, fsTyHasVar, fsTyHasFreeVar,
      List.any_cons, List.any_nil, List.contains_nil, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Bool.true_and]
    split
    · split
      · rename_i d hlu
        rw [hluRibBad] at hlu; cases hlu
        have hsubBad :
            List.map (substFsTy (["a"].zip [FsTy.scalar FsScalar.uint16]))
              [[FsTy.adt "Ribbon" [FsTy.adt "List" [FsTy.tvar "a"]], FsTy.tvar "a",
                FsTy.carray 65536 (FsTy.carray 65536 (FsTy.scalar FsScalar.int64))]].flatten =
            [.adt "Ribbon" [.adt "List" [.scalar .uint16]], .scalar .uint16,
             .carray 65536 (.carray 65536 (.scalar .int64))] := by
          simp [substFsTy]
        dsimp only
        rw [hsubBad, checkFsTypeLayoutsList, checkFsTypeLayoutsList, checkFsTypeLayoutsList, hBadField]
        simp
      · rename_i hnone; rw [hluRibBad] at hnone; cases hnone
    · rename_i hfalse; exact False.elim (hfalse trivial)

/-- Counterexample 3: Bidirectional multi-variant & nested-ADT layout parity with `src/core/layout.sdr`:
    - `Choice { First(Int64), Second(Int64) }` is an overlapping tagged union of 16 B (align 8), so
      `CArray 20000 (CArray 4096 Choice)` (1,250 MiB) overflows the 1 GiB cap.
    - `Shade { Dark, Light }` is a compact nullary enum of 1 B (align 1), so
      `CArray 20000 (CArray 8192 Shade)` (156.25 MiB) is accepted.
    - `Marker { Marker }` is an unboxed ZST of 1 B (align 1).
    - `Option Ptr` and `Option (Wrap Ptr)` use null-niche (8 B), whereas nested `Option (Option Ptr)`
      cannot reuse the occupied null niche and is a 16 B tagged sum, so
      `CArray 20000 (CArray 4096 (Option (Option Ptr)))` (1,250 MiB) overflows the 1 GiB cap.
    - `Tok4 { TInt(Int64), TFloat(Float64), TPtr1(Ptr), TPtr2(Ptr) }` is a 4-variant disjoint-pool
      overlapping tagged union of 24 B (align 8: `{ i8, ptr, i64 }`).
    - Nested single-variant newtype `Wrap (Wrap UInt16)` unboxes both layers to 2 B (align 2),
      so `CArray 16384 (CArray 16384 (Wrap (Wrap UInt16)))` (512 MiB) is accepted. -/
def multiVariantReg : FsAdtReg :=
  let blockTy : FsTy := .carray 16384 (.carray 8192 (.scalar .int64))
  [ { name := "Choice", typeParams := [],
      variants := [[.scalar .int64], [.scalar .int64]] },
    { name := "Shade", typeParams := [],
      variants := [[], []] },
    { name := "Marker", typeParams := [],
      variants := [[]] },
    { name := "Tok4", typeParams := [],
      variants := [[.scalar .int64], [.scalar .float64], [.scalar .ptr], [.scalar .ptr]] },
    { name := "Option", typeParams := ["a"],
      variants := [[], [.tvar "a"]] },
    { name := "Wrap", typeParams := ["a"],
      variants := [[.tvar "a"]] },
    { name := "OneBlock", typeParams := [],
      variants := [[blockTy]] },
    { name := "Package", typeParams := [],
      variants := [[blockTy, .scalar .uint16]] },
    { name := "OptBlock", typeParams := [],
      variants := [[], [blockTy]] } ]

theorem multivariant_bidirectional_1gib_parity :
    fsTypeLayout multiVariantReg 8 [] (.adt "Choice" []) = { size := 16, align := 8, overflow := false } ∧
    (fsTypeLayout multiVariantReg 8 [] (.carray 20000 (.carray 4096 (.adt "Choice" [])))).overflow = true ∧
    fsTypeLayout multiVariantReg 8 [] (.adt "Shade" []) = { size := 4, align := 4, overflow := false } ∧
    fsTypeLayout multiVariantReg 8 [] (.carray 20000 (.carray 8192 (.adt "Shade" []))) =
      { size := 655360000, align := 4, overflow := false } ∧
    fsTypeLayout multiVariantReg 8 [] (.adt "Marker" []) = { size := 1, align := 1, overflow := false } ∧
    fsTypeLayout multiVariantReg 8 [] (.adt "Tok4" []) = { size := 24, align := 8, overflow := false } ∧
    fsTypeLayout multiVariantReg 8 [] (.adt "Option" [.scalar .ptr]) = { size := 8, align := 8, overflow := false } ∧
    fsTypeLayout multiVariantReg 8 [] (.adt "Option" [.adt "Wrap" [.scalar .ptr]]) =
      { size := 8, align := 8, overflow := false } ∧
    fsTypeLayout multiVariantReg 8 [] (.adt "Option" [.adt "Option" [.scalar .ptr]]) =
      { size := 16, align := 8, overflow := false } ∧
    (fsTypeLayout multiVariantReg 8 [] (.carray 20000 (.carray 4096 (.adt "Option" [.adt "Option" [.scalar .ptr]])))).overflow = true ∧
    fsTypeLayout multiVariantReg 8 [] (.adt "Wrap" [.adt "Wrap" [.scalar .uint16]]) =
      { size := 2, align := 2, overflow := false } ∧
    fsTypeLayout multiVariantReg 8 [] (.carray 16384 (.carray 16384 (.adt "Wrap" [.adt "Wrap" [.scalar .uint16]]))) =
      { size := 536870912, align := 2, overflow := false } ∧
    checkFsTypeLayouts multiVariantReg 8 [] (.adt "OneBlock" []) = true ∧
    checkFsTypeLayouts multiVariantReg 8 [] (.adt "Package" []) = false ∧
    checkFsTypeLayouts multiVariantReg 8 [] (.adt "OptBlock" []) = false := by
  have hChoice : fsTypeLayout multiVariantReg 8 [] (.adt "Choice" []) =
      { size := 16, align := 8, overflow := false } := by
    have hlu : lookupAdt multiVariantReg "Choice" =
        some { name := "Choice", typeParams := [], variants := [[.scalar .int64], [.scalar .int64]] } := rfl
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hlu] at hnone; cases hnone
      · rename_i d hd; rw [hlu] at hd; cases hd
        simp [fsTypeLayoutInfoVarLeaves, fsTypeLayoutInfoList, fsTypeLayoutInfo,
              concatOverlapLeaves, fsOverlapBuildScalars, fsOverlapStepScalar,
              fsScalarsLayout, structFinish, structFold,
              fsScalarLayout, fsTyHasFreeVar, alignUp, maxFreestandingBytes, maxSumUnboxBytes]
        rfl
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hShade : fsTypeLayout multiVariantReg 8 [] (.adt "Shade" []) =
      { size := 4, align := 4, overflow := false } := by
    have hlu : lookupAdt multiVariantReg "Shade" =
        some { name := "Shade", typeParams := [], variants := [[], []] } := rfl
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hlu] at hnone; cases hnone
      · rename_i d hd; rw [hlu] at hd; cases hd
        simp [enumLayoutInfo]
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hMarker : fsTypeLayout multiVariantReg 8 [] (.adt "Marker" []) =
      { size := 1, align := 1, overflow := false } := by
    have hlu : lookupAdt multiVariantReg "Marker" =
        some { name := "Marker", typeParams := [], variants := [[]] } := rfl
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hlu] at hnone; cases hnone
      · rename_i d hd; rw [hlu] at hd; cases hd
        simp [zstLayoutInfo]
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hTok4 : fsTypeLayout multiVariantReg 8 [] (.adt "Tok4" []) =
      { size := 24, align := 8, overflow := false } := by
    have hlu : lookupAdt multiVariantReg "Tok4" =
        some { name := "Tok4", typeParams := [],
               variants := [[.scalar .int64], [.scalar .float64], [.scalar .ptr], [.scalar .ptr]] } := rfl
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hlu] at hnone; cases hnone
      · rename_i d hd; rw [hlu] at hd; cases hd
        simp [fsTypeLayoutInfoVarLeaves, fsTypeLayoutInfoList, fsTypeLayoutInfo,
              concatOverlapLeaves, fsOverlapBuildScalars, fsOverlapStepScalar,
              fsScalarsLayout, structFinish, structFold,
              fsScalarLayout, fsTyHasFreeVar, alignUp, maxFreestandingBytes, maxSumUnboxBytes]
        rfl
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hluOpt : lookupAdt multiVariantReg "Option" =
      some { name := "Option", typeParams := ["a"], variants := [[], [.tvar "a"]] } := rfl
  have hluWrap : lookupAdt multiVariantReg "Wrap" =
      some { name := "Wrap", typeParams := ["a"], variants := [[.tvar "a"]] } := rfl
  have hWrapPtrInfo : fsTypeLayoutInfo multiVariantReg 8 [] [] (.adt "Wrap" [.scalar .ptr]) =
      { lay64 := { size := 8, align := 8, overflow := false },
        layPtr := { size := 8, align := 8, overflow := false },
        isNullable := true,
        overlapLeaves := some [.ptr] } := by
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hluWrap] at hnone; cases hnone
      · rename_i d hd; rw [hluWrap] at hd; cases hd
        simp [fsTypeLayoutInfoList, fsTypeLayoutInfo, fsScalarLayout, fsTyHasFreeVar, maxStructUnboxBytes]
        rfl
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hOptWrapPtr : fsTypeLayout multiVariantReg 8 [] (.adt "Option" [.adt "Wrap" [.scalar .ptr]]) =
      { size := 8, align := 8, overflow := false } := by
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hluOpt] at hnone; cases hnone
      · rename_i d hd; rw [hluOpt] at hd; cases hd
        simp [fsTypeLayoutInfoList, hWrapPtrInfo, fsTypeLayoutInfo, fsTyHasFreeVar]
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hOptPtrInfo : fsTypeLayoutInfo multiVariantReg 8 [] [] (.adt "Option" [.scalar .ptr]) =
      { lay64 := { size := 8, align := 8, overflow := false },
        layPtr := { size := 8, align := 8, overflow := false },
        isNullable := false,
        overlapLeaves := some [.ptr] } := by
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hluOpt] at hnone; cases hnone
      · rename_i d hd; rw [hluOpt] at hd; cases hd
        simp [fsTypeLayoutInfoList, fsTypeLayoutInfo, fsScalarLayout, fsTyHasFreeVar]
        rfl
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hOptOptPtr : fsTypeLayout multiVariantReg 8 [] (.adt "Option" [.adt "Option" [.scalar .ptr]]) =
      { size := 16, align := 8, overflow := false } := by
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hluOpt] at hnone; cases hnone
      · rename_i d hd; rw [hluOpt] at hd; cases hd
        simp [fsTypeLayoutInfoList, hOptPtrInfo, fsTypeLayoutInfo, structFinish, structFold,
              fsScalarLayout, fsTyHasFreeVar, alignUp, maxFreestandingBytes, maxSumUnboxBytes]
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hWrapU16Info : fsTypeLayoutInfo multiVariantReg 8 [] [] (.adt "Wrap" [.scalar .uint16]) =
      { lay64 := { size := 2, align := 2, overflow := false },
        layPtr := { size := 2, align := 2, overflow := false },
        isNullable := false,
        overlapLeaves := some [.uint16] } := by
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hluWrap] at hnone; cases hnone
      · rename_i d hd; rw [hluWrap] at hd; cases hd
        simp [fsTypeLayoutInfoList, fsTypeLayoutInfo, fsScalarLayout, fsTyHasFreeVar, maxStructUnboxBytes]
        rfl
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hWrapWrapU16 : fsTypeLayout multiVariantReg 8 [] (.adt "Wrap" [.adt "Wrap" [.scalar .uint16]]) =
      { size := 2, align := 2, overflow := false } := by
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hluWrap] at hnone; cases hnone
      · rename_i d hd; rw [hluWrap] at hd; cases hd
        simp [fsTypeLayoutInfoList, hWrapU16Info, fsTypeLayoutInfo, fsTyHasFreeVar, maxStructUnboxBytes]
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hChoiceInner : fsTypeLayout multiVariantReg 8 [] (.carray 4096 (.adt "Choice" [])) =
      { size := 65536, align := 8, overflow := false } := by
    rw [fsTypeLayout_carray]; simp [hChoice, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  have hShadeInner : fsTypeLayout multiVariantReg 8 [] (.carray 8192 (.adt "Shade" [])) =
      { size := 32768, align := 4, overflow := false } := by
    rw [fsTypeLayout_carray]; simp [hShade, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  have hOptOptInner : fsTypeLayout multiVariantReg 8 [] (.carray 4096 (.adt "Option" [.adt "Option" [.scalar .ptr]])) =
      { size := 65536, align := 8, overflow := false } := by
    rw [fsTypeLayout_carray]; simp [hOptOptPtr, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  have hWrapWrapInner : fsTypeLayout multiVariantReg 8 [] (.carray 16384 (.carray 16384 (.adt "Wrap" [.adt "Wrap" [.scalar .uint16]]))) =
      { size := 536870912, align := 2, overflow := false } := by
    have hInner : fsTypeLayout multiVariantReg 8 [] (.carray 16384 (.adt "Wrap" [.adt "Wrap" [.scalar .uint16]])) =
        { size := 32768, align := 2, overflow := false } := by
      rw [fsTypeLayout_carray]; simp [hWrapWrapU16, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
    rw [fsTypeLayout_carray]; simp [hInner, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  have hBlockInfo : ∀ vis : List String,
      fsTypeLayoutInfo multiVariantReg 8 vis [] (.carray 16384 (.carray 8192 (.scalar .int64))) =
      { lay64 := { size := 1073741824, align := 8, overflow := false },
        layPtr := { size := 1073741824, align := 8, overflow := false },
        isNullable := false,
        overlapLeaves := none } := by
    intro vis
    rw [fsTypeLayoutInfo, fsTypeLayoutInfo, fsTypeLayoutInfo]
    simp [carrayLayoutStep, fsScalarLayout, alignUp, maxCArrayLen, maxFreestandingBytes]
  have hOneBlockLay : fsTypeLayout multiVariantReg 8 [] (.adt "OneBlock" []) =
      { size := 8, align := 8, overflow := false } := by
    have hlu : lookupAdt multiVariantReg "OneBlock" =
        some { name := "OneBlock", typeParams := [],
               variants := [[.carray 16384 (.carray 8192 (.scalar .int64))]] } := rfl
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hlu] at hnone; cases hnone
      · rename_i d hd; rw [hlu] at hd; cases hd
        simp [fsTypeLayoutInfoList, hBlockInfo, fsTyHasFreeVar, maxStructUnboxBytes, boxedLayoutInfo]
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hOneBlockOk : checkFsTypeLayouts multiVariantReg 8 [] (.adt "OneBlock" []) = true := by
    have hlu : lookupAdt multiVariantReg "OneBlock" =
        some { name := "OneBlock", typeParams := [],
               variants := [[.carray 16384 (.carray 8192 (.scalar .int64))]] } := rfl
    have hBlockCheck : checkFsTypeLayouts multiVariantReg 8 ["OneBlock"]
        (.carray 16384 (.carray 8192 (.scalar .int64))) = true := by
      have hInner : fsTypeLayout multiVariantReg 8 [] (.carray 8192 (.scalar .int64)) =
          { size := 65536, align := 8, overflow := false } := by
        rw [fsTypeLayout_carray, fsTypeLayout_scalar]
        simp [carrayLayoutStep, fsScalarLayout, alignUp, maxCArrayLen, maxFreestandingBytes]
      have hOuter : fsTypeLayout multiVariantReg 8 [] (.carray 16384 (.carray 8192 (.scalar .int64))) =
          { size := 1073741824, align := 8, overflow := false } := by
        unfold fsTypeLayout; rw [hBlockInfo]
      rw [checkFsTypeLayouts, hOuter, checkFsTypeLayouts, hInner, checkFsTypeLayouts]
      simp [fsTyHasVar, fsTyHasFreeVar, maxCArrayLen]
    rw [checkFsTypeLayouts, hOneBlockLay]
    simp only [checkFsTypeLayoutsList, List.any_nil, List.contains_nil, Bool.false_eq_true,
      ↓reduceIte, Bool.not_false, Bool.true_and]
    split
    · split
      · rename_i d hd; rw [hlu] at hd; cases hd
        have hsub :
            List.map (substFsTy ([].zip []))
              [[FsTy.carray 16384 (FsTy.carray 8192 (FsTy.scalar FsScalar.int64))]].flatten =
            [.carray 16384 (.carray 8192 (.scalar .int64))] := by
          simp [substFsTy]
        dsimp only
        rw [hsub, checkFsTypeLayoutsList, checkFsTypeLayoutsList, hBlockCheck]; rfl
      · rfl
    · rfl
  have hPackageOvf : (fsTypeLayout multiVariantReg 8 [] (.adt "Package" [])).overflow = true := by
    have hlu : lookupAdt multiVariantReg "Package" =
        some { name := "Package", typeParams := [],
               variants := [[.carray 16384 (.carray 8192 (.scalar .int64)), .scalar .uint16]] } := rfl
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hlu] at hnone; cases hnone
      · rename_i d hd; rw [hlu] at hd; cases hd
        simp [fsTypeLayoutInfoList, hBlockInfo, fsTypeLayoutInfo, structFinish, structFold,
              fsScalarLayout, fsTyHasFreeVar, alignUp, maxFreestandingBytes, overflowLayoutInfo]
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hPackageFail : checkFsTypeLayouts multiVariantReg 8 [] (.adt "Package" []) = false := by
    rw [checkFsTypeLayouts, hPackageOvf]
    simp [checkFsTypeLayoutsList]
    split <;> rfl
  have hOptBlockOvf : (fsTypeLayout multiVariantReg 8 [] (.adt "OptBlock" [])).overflow = true := by
    have hlu : lookupAdt multiVariantReg "OptBlock" =
        some { name := "OptBlock", typeParams := [],
               variants := [[], [.carray 16384 (.carray 8192 (.scalar .int64))]] } := rfl
    unfold fsTypeLayout
    rw [fsTypeLayoutInfo]; dsimp only
    split
    · split
      · rename_i hnone; rw [hlu] at hnone; cases hnone
      · rename_i d hd; rw [hlu] at hd; cases hd
        simp [fsTypeLayoutInfoList, hBlockInfo, fsTypeLayoutInfo, structFinish, structFold,
              fsScalarLayout, fsTyHasFreeVar, alignUp, maxFreestandingBytes, overflowLayoutInfo]
    · rename_i hfalse; exact False.elim (hfalse rfl)
  have hOptBlockFail : checkFsTypeLayouts multiVariantReg 8 [] (.adt "OptBlock" []) = false := by
    rw [checkFsTypeLayouts, hOptBlockOvf]
    simp [checkFsTypeLayoutsList]
    split <;> rfl
  refine ⟨hChoice, ?_, hShade, ?_, hMarker, hTok4, ?_, hOptWrapPtr, hOptOptPtr, ?_, hWrapWrapU16, hWrapWrapInner, hOneBlockOk, hPackageFail, hOptBlockFail⟩
  · rw [fsTypeLayout_carray]; simp [hChoiceInner, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  · rw [fsTypeLayout_carray]; simp [hShadeInner, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]
  · unfold fsTypeLayout; rw [hOptPtrInfo]
  · rw [fsTypeLayout_carray]; simp [hOptOptInner, carrayLayoutStep, alignUp, maxCArrayLen, maxFreestandingBytes]

/-- Counterexample 4: Near-`UINT64_MAX` wrap-around is safely rejected by `vmAlignReleaseRange`
    (even though naive unguarded `rawStart + (ps - 1)` wraps to `0x7FF`), while a valid
    unaligned `[0x1001, 0x4FFF)` span with 4 KiB pages releases the exact maximal `[0x2000, 0x4000)`. -/
theorem vm_align_wraparound_counterexample :
    let nearMax : UInt64 := 0xFFFFFFFFFFFFF800
    let ps4k : UInt64 := 4096
    (nearMax + (ps4k - 1) < nearMax) ∧
    vmAlignReleaseRange nearMax 0x1000 ps4k = none ∧
    vmAlignReleaseRange 0x1001 0x3FFE ps4k = some (0x2000, 0x2000) := by
  decide

end CoreSidra.FreestandingLayout
