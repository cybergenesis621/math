/-
  AUTONOMOUSLY COMPILED BY GODEL-ASCENSION R2 (0-LLM, Modular Universal CoreKernel)
  Certificate kind: ldlt_gram (bit-packed sparse-precomputed modular proof)
  G=112, B=0, denom=1, blocks=3, shards=2
  Target rational bound: 10904321558951461511/288230376151711744
  Kernel guarantee: ZERO Mathlib, ZERO sorry, ZERO native_decide!
-/
import GodelAscension.Cayley_AC_6_3_Cert_Base
import GodelAscension.Cayley_AC_6_3_Cert_P0
import GodelAscension.Cayley_AC_6_3_Cert_P1

namespace GodelAscension.Cayley_AC_6_3_Cert

open GodelAscension.CoreKernel
open GodelAscension.Cayley_AC_6_3_Cert_Base

theorem cayley_ac_6_3_ub37_check :
    ∀ g : Fin 112, fastTrace g ≤ 0 * 1 - certObj g := by
  intro g
  by_cases hc0 : g.val < 16
  ·
    have hidx : g.val - 0 < 16 := by have := g.isLt; omega
    have hres := of_decide_eq_true ((allFin_true_iff.mp GodelAscension.Cayley_AC_6_3_Cert_P0.cayley_ac_6_3_ub37_check_c0) ⟨g.val - 0, hidx⟩)
    have hfg : (⟨0 + (g.val - 0), by have := g.isLt; omega⟩ : Fin 112) = g := Fin.ext (by dsimp; omega)
    simpa [hfg] using hres
  by_cases hc1 : g.val < 32
  ·
    have hidx : g.val - 16 < 16 := by have := g.isLt; omega
    have hres := of_decide_eq_true ((allFin_true_iff.mp GodelAscension.Cayley_AC_6_3_Cert_P0.cayley_ac_6_3_ub37_check_c1) ⟨g.val - 16, hidx⟩)
    have hfg : (⟨16 + (g.val - 16), by have := g.isLt; omega⟩ : Fin 112) = g := Fin.ext (by dsimp; omega)
    simpa [hfg] using hres
  by_cases hc2 : g.val < 48
  ·
    have hidx : g.val - 32 < 16 := by have := g.isLt; omega
    have hres := of_decide_eq_true ((allFin_true_iff.mp GodelAscension.Cayley_AC_6_3_Cert_P0.cayley_ac_6_3_ub37_check_c2) ⟨g.val - 32, hidx⟩)
    have hfg : (⟨32 + (g.val - 32), by have := g.isLt; omega⟩ : Fin 112) = g := Fin.ext (by dsimp; omega)
    simpa [hfg] using hres
  by_cases hc3 : g.val < 64
  ·
    have hidx : g.val - 48 < 16 := by have := g.isLt; omega
    have hres := of_decide_eq_true ((allFin_true_iff.mp GodelAscension.Cayley_AC_6_3_Cert_P0.cayley_ac_6_3_ub37_check_c3) ⟨g.val - 48, hidx⟩)
    have hfg : (⟨48 + (g.val - 48), by have := g.isLt; omega⟩ : Fin 112) = g := Fin.ext (by dsimp; omega)
    simpa [hfg] using hres
  by_cases hc4 : g.val < 80
  ·
    have hidx : g.val - 64 < 16 := by have := g.isLt; omega
    have hres := of_decide_eq_true ((allFin_true_iff.mp GodelAscension.Cayley_AC_6_3_Cert_P1.cayley_ac_6_3_ub37_check_c4) ⟨g.val - 64, hidx⟩)
    have hfg : (⟨64 + (g.val - 64), by have := g.isLt; omega⟩ : Fin 112) = g := Fin.ext (by dsimp; omega)
    simpa [hfg] using hres
  by_cases hc5 : g.val < 96
  ·
    have hidx : g.val - 80 < 16 := by have := g.isLt; omega
    have hres := of_decide_eq_true ((allFin_true_iff.mp GodelAscension.Cayley_AC_6_3_Cert_P1.cayley_ac_6_3_ub37_check_c5) ⟨g.val - 80, hidx⟩)
    have hfg : (⟨80 + (g.val - 80), by have := g.isLt; omega⟩ : Fin 112) = g := Fin.ext (by dsimp; omega)
    simpa [hfg] using hres
  ·
    have hidx : g.val - 96 < 16 := by have := g.isLt; omega
    have hres := of_decide_eq_true ((allFin_true_iff.mp GodelAscension.Cayley_AC_6_3_Cert_P1.cayley_ac_6_3_ub37_check_c6) ⟨g.val - 96, hidx⟩)
    have hfg : (⟨96 + (g.val - 96), by have := g.isLt; omega⟩ : Fin 112) = g := Fin.ext (by dsimp; omega)
    simpa [hfg] using hres

theorem cayley_ac_6_3_ub37_hslack :
    ∀ g : Fin 112, sumMatBlockTrace certBlocks g ≤ 0 * 1 - certObj g := by
  intro g
  rw [GodelAscension.Cayley_AC_6_3_Cert_Base.cayley_ac_6_3_ub37_trace_eq g]
  exact cayley_ac_6_3_ub37_check g

theorem cayley_ac_6_3_ub37_bound {α : Type u} [OrderedCommRing α]
    (p : Fin 112 → α)
    (hp : ∀ g : Fin 112, OrderedCommRing.le OrderedCommRing.zero (p g))
    (hgram : ∀ b ∈ certBlocks, IsGramPSD b p) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (certObj g))))
      (OrderedCommRing.mul (rIntCast (0 * 1)) (sumRing p)) :=
  sdp_gram_upper_bound 0 1 certObj certBlocks
    GodelAscension.Cayley_AC_6_3_Cert_Base.cayley_ac_6_3_ub37_hD_all cayley_ac_6_3_ub37_hslack p hp hgram

end GodelAscension.Cayley_AC_6_3_Cert
