
import NutzV9_Types
import NutzV9_LoCertData
import NutzV9_CanonFast
import NutzV9_PSD
import NutzV9_LoGramPart1
import NutzV9_LoGramPart2
import NutzV9_LoGramPart3

namespace NutzV9.LoGram
open NutzV9 NutzV9.LoCertData NutzV9.Fast NutzV9.PSD

-- Pure-kernel `rfl` symmetry verification for `extra = 2` (blocks 2..7) and `extra = 3` (blocks 0, 1)!
def checkSym2 (k : Nat) (fm : NatTree) : Bool :=
  let lim := Nat.pow 2 k
  allLt lim fun rA => allLt lim fun rB => allLt 2 fun eAB =>
    Nat.beq (fm.get (rA + lim * rB + lim * lim * eAB))
            (fm.get (rB + lim * rA + lim * lim * eAB))

def checkSym3_k0 (fm : NatTree) : Bool :=
  allLt 2 fun e01 => allLt 2 fun e02 => allLt 2 fun e12 =>
    let orig := fm.get (e01 + 2 * e02 + 4 * e12)
    Nat.beq orig (fm.get (e01 + 2 * e12 + 4 * e02)) &&
    Nat.beq orig (fm.get (e02 + 2 * e01 + 4 * e12))

def checkSym3_k1 (fm : NatTree) : Bool :=
  allLt 2 fun r0 => allLt 2 fun r1 => allLt 2 fun r2 =>
  allLt 2 fun e01 => allLt 2 fun e02 => allLt 2 fun e12 =>
    let orig := fm.get (r0 + 2 * r1 + 4 * r2 + 8 * e01 + 16 * e02 + 32 * e12)
    Nat.beq orig (fm.get (r1 + 2 * r0 + 4 * r2 + 8 * e01 + 16 * e12 + 32 * e02)) &&
    Nat.beq orig (fm.get (r0 + 2 * r2 + 4 * r1 + 8 * e02 + 16 * e01 + 32 * e12))

theorem loFM_sym_0 : checkSym3_k0 loFM_0 = true := rfl
theorem loFM_sym_1 : checkSym3_k1 loFM_1 = true := rfl
theorem loFM_sym_2 : checkSym2 1 loFM_2 = true := rfl
theorem loFM_sym_3 : checkSym2 2 loFM_3 = true := rfl
theorem loFM_sym_4 : checkSym2 2 loFM_4 = true := rfl
theorem loFM_sym_5 : checkSym2 2 loFM_5 = true := rfl
theorem loFM_sym_6 : checkSym2 2 loFM_6 = true := rfl
theorem loFM_sym_7 : checkSym2 3 loFM_7 = true := rfl

end NutzV9.LoGram
