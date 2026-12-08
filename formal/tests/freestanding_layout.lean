import CoreSidra.FreestandingLayout

open CoreSidra.FreestandingLayout

-- 1. Concrete layout checks for UInt16, CArray, mixed padded structs, and 1 GiB overflow boundaries
#guard fsTypeLayout [] 8 [] (.scalar .uint16) == { size := 2, align := 2, overflow := false }
#guard fsTypeLayout [] 8 [] (.carray 16 (.scalar .int64)) == { size := 128, align := 8, overflow := false }
#guard fsTypeLayout [] 8 [] (.carray 0 (.scalar .int64)) == { size := maxFreestandingBytes, align := 1, overflow := true }
#guard fsTypeLayout [] 8 [] (.carray 65537 (.scalar .int64)) == { size := maxFreestandingBytes, align := 1, overflow := true }
#guard (fsTypeLayout [] 8 [] (.carray 65536 (.carray 65536 (.scalar .int64)))).overflow == true

private def mixedHeaderStruct : List FsTy :=
  [.scalar .char, .scalar .uint16, .scalar .int32, .scalar .int64]

#guard fsStructLayout [] 8 [] mixedHeaderStruct == { size := 16, align := 8, overflow := false }
#guard fsStructFieldOffsetsAux [] 8 [] 0 mixedHeaderStruct == [(0, 1, 1), (2, 2, 2), (4, 4, 4), (8, 8, 8)]

-- 2. Mutually recursive non-regular ADTs (`RibA`/`RibB`) terminate cleanly under `checkFsTypeLayouts`
private def mutualNonReg : FsAdtReg :=
  [ { name := "List", typeParams := ["a"], unboxed := false,
      variants := [[], [.tvar "a", .adt "List" [.tvar "a"]]] },
    { name := "RibA", typeParams := ["a"], unboxed := false,
      variants := [[.adt "RibB" [.adt "List" [.tvar "a"]], .tvar "a"]] },
    { name := "RibB", typeParams := ["a"], unboxed := false,
      variants := [[.adt "RibA" [.tvar "a"]]] } ]

#guard checkFsTypeLayouts mutualNonReg 8 [] (.adt "RibA" [.scalar .uint16]) == true
#guard checkFsTypeLayouts mutualNonReg 8 []
  (.adt "RibA" [.carray 65536 (.carray 65536 (.scalar .int64))]) == false

-- 3. VM page alignment across 4/16/64 KiB pages, non-pow2/negative page sizes, and wrap-around
#guard vmAlignReleaseRange 0x1001 0x3FFE 4096 == some (0x2000, 0x2000)
#guard vmAlignReleaseRange 0x4001 0xBFFE 16384 == some (0x8000, 0x4000)
#guard vmAlignReleaseRange 0x10000 0x20000 65536 == some (0x10000, 0x20000)
#guard vmAlignReleaseRange 0x1000 0x1000 3000 == none
#guard vmAlignReleaseRange 0x1000 0x1000 (UInt64.ofNat (2 ^ 63)) == none
#guard vmAlignReleaseRange 0xFFFFFFFFFFFFF800 0x1000 4096 == none
#guard vmAlignReleaseRange 0xFFFFFFFFFFFFF000 0x2000 4096 == none

-- 4. Exact saturating `uBudgetMulPct` checks at boundaries & `UINT64_MAX`
private def u64Max : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
#guard uBudgetMulPct 0 150 == 0
#guard uBudgetMulPct u64Max 0 == 0
#guard uBudgetMulPct u64Max 100 == u64Max
#guard uBudgetMulPct u64Max 101 == u64Max
#guard uBudgetMulPct 123456789 50 == 61728394
#guard uBudgetMulPct (UInt64.ofNat (2 ^ 63)) 200 == u64Max

-- 5. Confirm key theorems typecheck directly against the Lean kernel
example : ∀ (base pct : UInt64),
    (uBudgetMulPct base pct).toNat = min (2 ^ 64 - 1) ((base.toNat * pct.toNat) / 100) :=
  uBudgetMulPct_exact

example : ∀ (rawStart len ps aStart aLen : UInt64),
    vmAlignReleaseRange rawStart len ps = some (aStart, aLen) →
    ps.toNat ∣ aStart.toNat ∧ ps.toNat ∣ aLen.toNat ∧
    rawStart.toNat ≤ aStart.toNat ∧
    aStart.toNat + aLen.toNat ≤ rawStart.toNat + len.toNat := by
  intro rawStart len ps aStart aLen h
  have hs := vmAlignReleaseRange_sound h
  exact ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩

example : ∀ (reg : FsAdtReg) (visiting : List String) (ty : FsTy),
    checkFsTypeLayouts reg 8 visiting ty = true →
    (fsTypeLayout reg 8 visiting ty).size ≤ maxFreestandingBytes := by
  intro reg visiting ty h
  exact (checkFsTypeLayouts_sound reg (Or.inr rfl) visiting ty h).2.2.2
