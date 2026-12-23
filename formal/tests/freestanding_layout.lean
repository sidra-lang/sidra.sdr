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

-- 2. Bidirectional multi-variant ADT layout parity with `src/codegen/ir.sdr`
private def adtParityReg : FsAdtReg :=
  [ { name := "Choice", typeParams := [],
      variants := [[.scalar .int64], [.scalar .int64]] },
    { name := "Shade", typeParams := [],
      variants := [[], []] },
    { name := "Marker", typeParams := [],
      variants := [[]] },
    { name := "Option", typeParams := ["a"],
      variants := [[], [.tvar "a"]] },
    { name := "BigSum", typeParams := [],
      variants := [[.scalar .int64, .scalar .int64], [.scalar .int64, .scalar .int64]] },
    { name := "HugeSum", typeParams := [],
      variants := [ [.scalar .int64, .scalar .int64, .scalar .int64, .scalar .int64],
                    [.scalar .int64, .scalar .int64, .scalar .int64, .scalar .int64] ] } ]

-- Overlapping unboxed 2-payload sum: 16 B (align 8); 20000 x 4096 = 1,250 MiB > 1 GiB -> rejected
#guard fsTypeLayout adtParityReg 8 [] (.adt "Choice" []) == { size := 16, align := 8, overflow := false }
#guard (fsTypeLayout adtParityReg 8 [] (.carray 20000 (.carray 4096 (.adt "Choice" [])))).overflow == true
-- Pure 2-variant nullary enum in freestanding C ABI: 4 B (align 4); 20000 x 8192 = 625 MiB <= 1 GiB -> accepted
#guard fsTypeLayout adtParityReg 8 [] (.adt "Shade" []) == { size := 4, align := 4, overflow := false }
#guard fsTypeLayout adtParityReg 8 [] (.carray 20000 (.carray 8192 (.adt "Shade" []))) ==
  { size := 655360000, align := 4, overflow := false }
-- ZST single-ctor nullary ADT: 1 B (align 1)
#guard fsTypeLayout adtParityReg 8 [] (.adt "Marker" []) == { size := 1, align := 1, overflow := false }
-- Null-niche Option Ptr (8 B), Option (Wrap Ptr) (8 B via transparent newtype),
-- nested Option (Option Ptr) (16 B, 20000 x 4096 overflows 1 GiB),
-- Option (Option (Option Ptr)) (24 B), Option Int64 (16 B), Option (Option Int64) (24 B),
-- Option (List Int64) (8 B null-niche), Option (Option (List Int64)) (16 B),
-- overlapping BigSum (24 B unboxed), boxed HugeSum (8 B)
private def adtParityReg2 : FsAdtReg :=
  adtParityReg ++
  [ { name := "List", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[], [.tvar "a", .adt "List" [.tvar "a"]]] },
    { name := "Wrap", typeParams := ["a"],
      variants := [[.tvar "a"]] } ]

#guard fsTypeLayout adtParityReg2 8 [] (.adt "Option" [.scalar .ptr]) == { size := 8, align := 8, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.adt "Option" [.adt "Wrap" [.scalar .ptr]]) == { size := 8, align := 8, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.adt "Option" [.adt "Option" [.scalar .ptr]]) == { size := 16, align := 8, overflow := false }
#guard (fsTypeLayout adtParityReg2 8 [] (.carray 20000 (.carray 4096 (.adt "Option" [.adt "Option" [.scalar .ptr]])))).overflow == true
#guard fsTypeLayout adtParityReg2 8 [] (.adt "Option" [.adt "Option" [.adt "Option" [.scalar .ptr]]]) == { size := 24, align := 8, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.adt "Option" [.scalar .int64]) == { size := 16, align := 8, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.adt "Option" [.adt "Option" [.scalar .int64]]) == { size := 24, align := 8, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.adt "Option" [.adt "List" [.scalar .int64]]) == { size := 8, align := 8, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.adt "Option" [.adt "Option" [.adt "List" [.scalar .int64]]]) == { size := 16, align := 8, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.adt "Wrap" [.adt "Wrap" [.scalar .uint16]]) == { size := 2, align := 2, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.carray 16384 (.carray 16384 (.adt "Wrap" [.adt "Wrap" [.scalar .uint16]]))) ==
  { size := 536870912, align := 2, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.adt "BigSum" []) == { size := 24, align := 8, overflow := false }
#guard fsTypeLayout adtParityReg2 8 [] (.adt "HugeSum" []) == { size := 8, align := 8, overflow := false }

-- P1-4 parity: transparent newtype wrapping a >64B @repr(C) struct stays unboxed (72 B),
-- while a transparent newtype wrapping a >64B ordinary tuple stays boxed (8 B).
private def bigCStructReg : FsAdtReg :=
  [ { name := "BigCStruct", typeParams := [], isCStruct := true,
      variants := [List.replicate 9 (.scalar .int64)] },
    { name := "WrapBigC", typeParams := [],
      variants := [[.adt "BigCStruct" []]] },
    { name := "WrapBigC2", typeParams := [],
      variants := [[.adt "WrapBigC" []]] },
    { name := "WrapBigTuple", typeParams := [],
      variants := [[.tuple (List.replicate 9 (.scalar .int64))]] } ]

#guard fsTypeLayout bigCStructReg 8 [] (.adt "BigCStruct" []) == { size := 72, align := 8, overflow := false }
#guard fsTypeLayout bigCStructReg 8 [] (.adt "WrapBigC" []) == { size := 72, align := 8, overflow := false }
#guard fsTypeLayout bigCStructReg 8 [] (.adt "WrapBigC2" []) == { size := 72, align := 8, overflow := false }
#guard fsTypeLayout bigCStructReg 8 [] (.adt "WrapBigTuple" []) == { size := 8, align := 8, overflow := false }

-- Candidate-unbox 1 GiB boundary parity:
-- `OneBlock(Block)` (exact 1 GiB) boxes cleanly; `Package(Block, UInt16)` and `OptBlock = Empty | Full(Block)`
-- exceed 1 GiB during candidate unbox layout and are rejected, matching `sidra check --freestanding`.
#guard checkFsTypeLayouts multiVariantReg 8 [] (.adt "OneBlock" []) == true
#guard fsTypeLayout multiVariantReg 8 [] (.adt "OneBlock" []) == { size := 8, align := 8, overflow := false }
#guard checkFsTypeLayouts multiVariantReg 8 [] (.adt "Package" []) == false
#guard checkFsTypeLayouts multiVariantReg 8 [] (.adt "OptBlock" []) == false

-- Polymorphic Grid a = CArray N40000 (CArray N4096 a): defers 1 GiB check until instantiated
#guard checkFsTypeLayouts [] 8 [] (.carray 40000 (.carray 4096 (.tvar "a"))) == true
#guard checkFsTypeLayouts [] 8 [] (.carray 65537 (.tvar "a")) == false
#guard checkFsTypeLayouts [] 8 [] (.carray 40000 (.carray 4096 (.scalar .uint16))) == true
#guard checkFsTypeLayouts [] 8 [] (.carray 40000 (.carray 4096 (.scalar .int64))) == false

-- 3. Mutually recursive non-regular ADTs (`RibA`/`RibB`) terminate cleanly under `checkFsTypeLayouts`
--    and catch sibling-field overflow even when the root type argument (`UInt16`) is valid
private def mutualNonReg : FsAdtReg :=
  [ { name := "List", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[], [.tvar "a", .adt "List" [.tvar "a"]]] },
    { name := "RibA", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[.adt "RibB" [.adt "List" [.tvar "a"]], .tvar "a"]] },
    { name := "RibB", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[.adt "RibA" [.tvar "a"]]] } ]

private def mutualNonRegBadSibling : FsAdtReg :=
  [ { name := "List", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[], [.tvar "a", .adt "List" [.tvar "a"]]] },
    { name := "RibA", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[.adt "RibB" [.adt "List" [.tvar "a"]], .tvar "a"]] },
    { name := "RibB", typeParams := ["a"], isRecursive := true, isInlineCycle := true,
      variants := [[.adt "RibA" [.tvar "a"], .carray 65536 (.carray 65536 (.scalar .int64))]] } ]

#guard checkFsTypeLayouts mutualNonReg 8 [] (.adt "RibA" [.scalar .uint16]) == true
#guard checkFsTypeLayouts mutualNonRegBadSibling 8 [] (.adt "RibA" [.scalar .uint16]) == false
#guard checkFsTypeLayouts ribbonReg 8 [] (.adt "Ribbon" [.scalar .uint16]) == true
#guard checkFsTypeLayouts ribbonBadBodyReg 8 [] (.adt "Ribbon" [.scalar .uint16]) == false

-- 4. VM page alignment across 4/16/64 KiB pages, non-pow2/negative page sizes, and wrap-around
#guard vmAlignReleaseRange 0x1001 0x3FFE 4096 == some (0x2000, 0x2000)
#guard vmAlignReleaseRange 0x4001 0xBFFE 16384 == some (0x8000, 0x4000)
#guard vmAlignReleaseRange 0x10000 0x20000 65536 == some (0x10000, 0x20000)
#guard vmAlignReleaseRange 0x1000 0x1000 3000 == none
#guard vmAlignReleaseRange 0x1000 0x1000 (UInt64.ofNat (2 ^ 63)) == none
#guard vmAlignReleaseRange 0xFFFFFFFFFFFFF800 0x1000 4096 == none
#guard vmAlignReleaseRange 0xFFFFFFFFFFFFF000 0x2000 4096 == none

-- 5. Exact saturating `uBudgetMulPct` checks at boundaries & `UINT64_MAX`
private def u64Max : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
#guard uBudgetMulPct 0 150 == 0
#guard uBudgetMulPct u64Max 0 == 0
#guard uBudgetMulPct u64Max 100 == u64Max
#guard uBudgetMulPct u64Max 101 == u64Max
#guard uBudgetMulPct 123456789 50 == 61728394
#guard uBudgetMulPct (UInt64.ofNat (2 ^ 63)) 200 == u64Max

-- 6. Confirm key theorems typecheck directly against the Lean kernel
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
    fsTyHasVar ty = false →
    checkFsTypeLayouts reg 8 visiting ty = true →
    (fsTypeLayout reg 8 [] ty).size ≤ maxFreestandingBytes := by
  intro reg visiting ty hmono h
  exact (checkFsTypeLayouts_sound reg (Or.inr rfl) visiting ty hmono h).2.2.2
