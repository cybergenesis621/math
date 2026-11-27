module

public import Mathlib.Analysis.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kernel-Verified Proof of `Green35.green_35.lower`

Inlined byte-exact definitions from `FormalConjectures/GreensOpenProblems/35.lean`
(upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`).

Fourier-free direct `ℝ≥0∞` variational `L²` dual certificate (`M = 128`, `h = 1/256`)
using base-`2³²` Kronecker integer packing and global Cauchy-Schwarz (`1143/2000 > 4/7`).
-/

@[expose] public section

namespace Green35

open MeasureTheory
open scoped Convolution ENNReal

/-- A nonnegative integrable function on $[0,1]$ with total integral $1$. -/
def IsUnitIntervalDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ .Icc (0 : ℝ) 1 ∧ ∫ x, f x = 1

/-- The infimum of $\|f \ast f\|_p$ over unit-interval densities. -/
noncomputable def c (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r | ∃ f, IsUnitIntervalDensity f ∧ r = eLpNorm (f ⋆ f) p }

noncomputable def green_35.lower.answer : ℝ≥0∞ → ℝ≥0∞ :=
  fun p ↦ if p = 2 then ENNReal.ofReal (Real.sqrt (1143 / 2000)) else 0

end Green35

namespace Green35Proof

open MeasureTheory Set
open scoped Convolution ENNReal NNReal BigOperators

-- ===========================================================================
-- SECTION 1: Pure ℝ≥0∞ Convolution & Variational Dual Bound
-- ===========================================================================

private lemma vol_map_mul {c : ℝ} (hc : c ≠ 0) :
    Measure.map (fun x : ℝ => c * x) volume = ENNReal.ofReal |c⁻¹| • volume := by
  ext s hs; rw [Measure.map_apply (measurable_const_mul c) hs, Real.volume_preimage_mul_left hc s]; simp [Measure.smul_apply]

local instance volume_isNegInvariant : (volume : Measure ℝ).IsNegInvariant where
  neg_eq_self := by rw [Measure.neg, show (Neg.neg : ℝ → ℝ) = fun x => (-1 : ℝ) * x by funext x; ring, vol_map_mul (by norm_num)]; norm_num

private lemma lintegral_neg_eq (f : ℝ → ℝ≥0∞) : (∫⁻ x, f (-x)) = ∫⁻ x, f x := by
  have h := lintegral_map_equiv (μ := volume) f (MeasurableEquiv.neg ℝ)
  have hm : Measure.map (⇑(MeasurableEquiv.neg ℝ)) (volume : Measure ℝ) = volume := volume_isNegInvariant.neg_eq_self
  rw [hm] at h; simpa using h.symm

noncomputable def lconv (F G : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∫⁻ x, F x * G (t - x)

private lemma lconv_meas {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) : Measurable (lconv F G) :=
  ((hF.comp measurable_snd).mul (hG.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'

private lemma lintegral_cs {P Q : ℝ → ℝ≥0∞} (hP : Measurable P) (hQ : Measurable Q) :
    (∫⁻ x, P x * Q x) ^ 2 ≤ (∫⁻ x, P x ^ 2) * (∫⁻ x, Q x ^ 2) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hP.aemeasurable hQ.aemeasurable
  have hsq : ∀ f : ℝ → ℝ≥0∞, (∫⁻ x, f x ^ (2 : ℝ)) = ∫⁻ x, f x ^ 2 := fun f => by congr 1; ext x; exact ENNReal.rpow_two _
  rw [hsq P, hsq Q] at h
  exact (pow_le_pow_left' h 2).trans_eq (by rw [mul_pow]; simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num)

private lemma lconv_sq_triple {A B : ℝ → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) :
    (∫⁻ t, (lconv A B t) ^ 2) = ∫⁻ x, ∫⁻ y, ∫⁻ t, A x * A y * (B (t - x) * B (t - y)) := by
  have hsq : ∀ t, (lconv A B t) ^ 2 = ∫⁻ x, ∫⁻ y, A x * A y * (B (t - x) * B (t - y)) := fun t => by
    rw [sq, lconv, ← lintegral_mul_const (f := fun x => A x * B (t - x)) _ (hA.mul (hB.comp (measurable_const.sub measurable_id)))]
    congr 1; ext x
    rw [← lintegral_const_mul (f := fun y => A y * B (t - y)) _ (hA.mul (hB.comp (measurable_const.sub measurable_id)))]
    congr 1; ext y; ring
  simp_rw [hsq]
  rw [lintegral_lintegral_swap ((((hA.comp (measurable_snd.comp measurable_fst)).mul (hA.comp measurable_snd)).mul
    ((hB.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))).mul
      (hB.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)))).lintegral_prod_right'.aemeasurable)]
  congr 1; ext x
  exact lintegral_lintegral_swap (((measurable_const.mul (hA.comp measurable_snd)).mul
    ((hB.comp (measurable_fst.sub measurable_const)).mul (hB.comp (measurable_fst.sub measurable_snd)))).aemeasurable)

private lemma variational_dual_bound {G F₀ V : ℝ → ℝ≥0∞} {m : ℝ≥0∞}
    (hG : Measurable G) (hF₀ : Measurable F₀) (hV : Measurable V)
    (hG_supp : ∀ x, x ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) → G x = 0) (hG_mass : (∫⁻ x, G x) = 1)
    (hF₀_even : ∀ x, F₀ (-x) = F₀ x) (hm : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), m ≤ lconv F₀ V x) :
    m ^ 4 ≤ (∫⁻ t, (lconv G G t) ^ 2) * (∫⁻ s, (lconv F₀ F₀ s) ^ 2) * (∫⁻ t, V t ^ 2) ^ 2 := by
  have hadj : (∫⁻ x, G x * lconv F₀ V x) = ∫⁻ t, lconv G F₀ t * V t := by
    have hL : (∫⁻ x, G x * lconv F₀ V x) = ∫⁻ x, ∫⁻ t, G x * F₀ (t - x) * V t := by
      congr 1; ext x; unfold lconv
      rw [← lintegral_const_mul (f := fun s => F₀ s * V (x - s)) _ (hF₀.mul (hV.comp (measurable_const.sub measurable_id))),
        ← lintegral_sub_left_eq_self (fun t => G x * F₀ (t - x) * V t) x]
      congr 1; ext s; rw [show x - s - x = -s by ring, hF₀_even s]; ring
    have hR : (∫⁻ t, lconv G F₀ t * V t) = ∫⁻ t, ∫⁻ x, G x * F₀ (t - x) * V t := by
      congr 1; ext t; exact (lintegral_mul_const (f := fun x => G x * F₀ (t - x)) _ (hG.mul (hF₀.comp (measurable_const.sub measurable_id)))).symm
    rw [hL, hR]
    exact lintegral_lintegral_swap ((((hG.comp measurable_fst).mul (hF₀.comp (measurable_snd.sub measurable_fst))).mul (hV.comp measurable_snd)).aemeasurable)
  have hrefl : (∫⁻ t, (lconv G (fun x => G (-x)) t) ^ 2) = ∫⁻ t, (lconv G G t) ^ 2 := by
    rw [lconv_sq_triple hG (show Measurable (fun x => G (-x)) from hG.comp measurable_neg), lconv_sq_triple hG hG]
    congr 1; ext x; congr 1; ext y
    rw [← lintegral_sub_left_eq_self (fun t => G x * G y * (G (t - x) * G (t - y))) (x + y)]
    congr 1; ext s; rw [show x + y - s - x = -(s - y) by ring, show x + y - s - y = -(s - x) by ring]; ring
  have hinner : (∫⁻ t, (lconv G F₀ t) ^ 2) = ∫⁻ s, lconv G (fun z => G (-z)) s * lconv F₀ F₀ s := by
    rw [lconv_sq_triple hG hF₀]
    have h1 : (∫⁻ x, ∫⁻ y, ∫⁻ t, G x * G y * (F₀ (t - x) * F₀ (t - y))) = ∫⁻ x, ∫⁻ s, G x * G (-(s - x)) * lconv F₀ F₀ s := by
      congr 1; ext x
      rw [← lintegral_neg_eq (fun y => ∫⁻ t, G x * G y * (F₀ (t - x) * F₀ (t - y))),
        ← lintegral_sub_right_eq_self (fun y' => ∫⁻ t, G x * G (-y') * (F₀ (t - x) * F₀ (t - -y'))) x]
      congr 1; ext s
      rw [lintegral_const_mul (f := fun t => F₀ (t - x) * F₀ (t - -(s - x))) _ ((hF₀.comp (measurable_id.sub measurable_const)).mul (hF₀.comp (measurable_id.sub measurable_const)))]
      congr 1; rw [← lintegral_sub_right_eq_self (fun t => F₀ (t - x) * F₀ (t - -(s - x))) (s - x)]
      unfold lconv; congr 1; ext w; rw [show w - (s - x) - x = -(s - w) by ring, show w - (s - x) - -(s - x) = w by ring, hF₀_even (s - w)]; ring
    rw [h1, lintegral_lintegral_swap ((((hG.comp measurable_fst).mul (hG.comp (measurable_snd.sub measurable_fst).neg)).mul ((lconv_meas hF₀ hF₀).comp measurable_snd)).aemeasurable)]
    congr 1; ext s; rw [lintegral_mul_const (f := fun x => G x * G (-(s - x))) _ (hG.mul (hG.comp (measurable_const.sub measurable_id).neg))]; rfl
  have hstep1 : m ≤ ∫⁻ t, lconv G F₀ t * V t := by
    rw [← hadj]; calc m = ∫⁻ x, G x * m := by rw [lintegral_mul_const _ hG, hG_mass, one_mul]
      _ ≤ _ := lintegral_mono fun x => by by_cases hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2); exacts [mul_le_mul_of_nonneg_left (hm x hx) zero_le, by simp [hG_supp x hx]]
  have hcs1 : m ^ 2 ≤ (∫⁻ t, (lconv G F₀ t) ^ 2) * (∫⁻ t, V t ^ 2) := (pow_le_pow_left' hstep1 2).trans (lintegral_cs (lconv_meas hG hF₀) hV)
  have hcs2 : (∫⁻ t, (lconv G F₀ t) ^ 2) ^ 2 ≤ (∫⁻ s, (lconv G G s) ^ 2) * (∫⁻ s, (lconv F₀ F₀ s) ^ 2) := by
    rw [hinner, ← hrefl]; exact lintegral_cs (lconv_meas hG (hG.comp measurable_neg)) (lconv_meas hF₀ hF₀)
  calc m ^ 4 = (m ^ 2) ^ 2 := by ring
    _ ≤ ((∫⁻ t, (lconv G F₀ t) ^ 2) * (∫⁻ t, V t ^ 2)) ^ 2 := pow_le_pow_left' hcs1 2
    _ = (∫⁻ t, (lconv G F₀ t) ^ 2) ^ 2 * (∫⁻ t, V t ^ 2) ^ 2 := mul_pow _ _ 2
    _ ≤ _ := mul_le_mul_of_nonneg_right hcs2 zero_le

private lemma exists_shifted_lconv {f : ℝ → ℝ} (hf : Green35.IsUnitIntervalDensity f) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ x, x ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) → G x = 0) ∧
      (∫⁻ x, G x) = 1 ∧ (∫⁻ t, (lconv G G t) ^ 2) = (eLpNorm (f ⋆ f) 2 volume) ^ 2 := by
  rcases hf with ⟨hf_int, hf_nn, hf_supp, hf_mass⟩
  set F_raw : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  have hF_aem : AEMeasurable F_raw volume := hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  set F : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator (hF_aem.mk F_raw)
  have hF_m : Measurable F := hF_aem.measurable_mk.indicator measurableSet_Icc
  have hF_ae : F =ᵐ[volume] F_raw := by
    filter_upwards [hF_aem.ae_eq_mk] with x hx
    by_cases hmem : x ∈ Icc (0 : ℝ) 1
    · simp [F, hmem, hx]
    · have hfx : f x = 0 := by by_contra hne; exact hmem (hf_supp (Function.mem_support.mpr hne))
      simp [F, F_raw, hmem, hfx]
  have hF_mass : (∫⁻ x, F x) = 1 := by
    rw [lintegral_congr_ae hF_ae, ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn)]; simp [hf_mass]
  have h_prod_fin : (∫⁻ t, lconv F F t) = 1 := by
    unfold lconv; rw [lintegral_lintegral_swap (((hF_m.comp measurable_snd).mul (hF_m.comp (measurable_fst.sub measurable_snd))).aemeasurable)]
    have h1 : ∀ x, (∫⁻ t, F x * F (t - x)) = F x := fun x => by
      rw [lintegral_const_mul (f := fun t => F (t - x)) _ (hF_m.comp (measurable_id.sub measurable_const)), lintegral_sub_right_eq_self F x, hF_mass, mul_one]
    simp_rw [h1]; exact hF_mass
  have h_ae_eq : (fun t => lconv F F t) =ᵐ[volume] (fun t => ‖(f ⋆ f) t‖ₑ) := by
    filter_upwards [ae_lt_top (lconv_meas hF_m hF_m) (h_prod_fin ▸ ENNReal.one_ne_top)] with t ht
    have h_ae_x : (fun x => F x * F (t - x)) =ᵐ[volume] (fun x => ENNReal.ofReal (f x * f (t - x))) := by
      filter_upwards [hF_ae, (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae_eq_comp hF_ae] with x hx1 hx2
      dsimp only [Function.comp_apply] at hx2; rw [hx1, hx2]; exact (ENNReal.ofReal_mul (hf_nn x)).symm
    have h_int_t : Integrable (fun x => f x * f (t - x)) volume :=
      ⟨hf_int.aestronglyMeasurable.mul (hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving),
        by rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => mul_nonneg (hf_nn x) (hf_nn (t - x))), ← lintegral_congr_ae h_ae_x]⟩
    have h_nn_t : 0 ≤ (f ⋆ f) t := integral_nonneg fun x => mul_nonneg (hf_nn x) (hf_nn (t - x))
    rw [Real.enorm_eq_ofReal h_nn_t, show (f ⋆ f) t = ∫ x, f x * f (t - x) from rfl,
      ofReal_integral_eq_lintegral_ofReal h_int_t (Filter.Eventually.of_forall fun x => mul_nonneg (hf_nn x) (hf_nn (t - x))), ← lintegral_congr_ae h_ae_x]; rfl
  refine ⟨fun x => F (x + 1 / 2), hF_m.comp (measurable_id.add measurable_const),
    fun x hx => Set.indicator_of_notMem (fun (h : x + 1 / 2 ∈ Icc (0 : ℝ) 1) => hx ⟨by linarith [h.1], by linarith [h.2]⟩) _,
    (lintegral_add_right_eq_self F (1 / 2)).trans hF_mass, ?_⟩
  have hsh : ∀ t, lconv (fun x => F (x + 1 / 2)) (fun x => F (x + 1 / 2)) t = lconv F F (t + 1) := fun t => by
    unfold lconv; rw [← lintegral_add_right_eq_self (fun s => F s * F (t + 1 - s)) (1 / 2)]
    congr 1; ext x; rw [show t + 1 - (x + 1 / 2) = t - x + 1 / 2 by ring]
  simp_rw [hsh]; rw [lintegral_add_right_eq_self (fun t => (lconv F F t) ^ 2) 1,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  exact lintegral_congr_ae (by filter_upwards [h_ae_eq] with t ht; rw [ht])

-- ===========================================================================
-- SECTION 2: Grid-Hat Partition of Unity & Global Cauchy-Schwarz
-- ===========================================================================

private noncomputable def hStep : ℝ := (1 : ℝ) / 256
private lemma hStep_pos : (0 : ℝ) < hStep := by unfold hStep; norm_num
private def gridBox (k : ℤ) : Set ℝ := Set.Ioo ((k : ℝ) * hStep) (((k : ℝ) + 1) * hStep)
private lemma mGridBox (k : ℤ) : MeasurableSet (gridBox k) := measurableSet_Ioo
private noncomputable def gridHat (k : ℤ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (hStep - |x - (k : ℝ) * hStep|)

private lemma gridBox_neg (k : ℤ) (x : ℝ) : -x ∈ gridBox k ↔ x ∈ gridBox (-1 - k) := by
  simp only [gridBox, Set.mem_Ioo, Int.cast_sub, Int.cast_neg, Int.cast_one]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma gridBox_disjoint {i j : ℤ} (hne : i ≠ j) : Disjoint (gridBox i) (gridBox j) := by
  rw [Set.disjoint_left]; intro x hi hj
  rcases lt_or_gt_of_ne hne with h | h
  · have : ((i : ℝ) + 1) * hStep ≤ (j : ℝ) * hStep := mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr h) hStep_pos.le
    linarith [hi.2, hj.1]
  · have : ((j : ℝ) + 1) * hStep ≤ (i : ℝ) * hStep := mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr h) hStep_pos.le
    linarith [hj.2, hi.1]

private lemma lconv_gridBox (i j : ℤ) (x : ℝ) :
    lconv ((gridBox i).indicator (fun _ => (1 : ℝ≥0∞))) ((gridBox j).indicator (fun _ => (1 : ℝ≥0∞))) x = gridHat (i + j + 1) x := by
  unfold lconv gridBox gridHat; set a : ℝ := (i : ℝ) * hStep; set b : ℝ := (j : ℝ) * hStep
  have hind : ∀ t, (Ioo a (a + hStep)).indicator (fun _ => (1 : ℝ≥0∞)) t * (Ioo b (b + hStep)).indicator (fun _ => (1 : ℝ≥0∞)) (x - t) =
      (Ioo (max a (x - b - hStep)) (min (a + hStep) (x - b))).indicator (fun _ => (1 : ℝ≥0∞)) t := fun t => by
    by_cases h1 : t ∈ Ioo a (a + hStep)
    · by_cases h2 : x - t ∈ Ioo b (b + hStep)
      · have hm : t ∈ Ioo (max a (x - b - hStep)) (min (a + hStep) (x - b)) := ⟨max_lt h1.1 (by linarith [h2.2]), lt_min h1.2 (by linarith [h2.1])⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hm, one_mul]
      · have hnm : t ∉ Ioo (max a (x - b - hStep)) (min (a + hStep) (x - b)) := fun m => h2 ⟨by linarith [(lt_min_iff.mp m.2).2], by linarith [(max_lt_iff.mp m.1).2]⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hnm, mul_zero]
    · have hnm : t ∉ Ioo (max a (x - b - hStep)) (min (a + hStep) (x - b)) := fun m => h1 ⟨(max_lt_iff.mp m.1).1, (lt_min_iff.mp m.2).1⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnm, zero_mul]
  rw [show ((i : ℝ) + 1) * hStep = a + hStep by ring, show ((j : ℝ) + 1) * hStep = b + hStep by ring]
  simp_rw [hind]; rw [lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo]
  congr 1; rw [show ((i + j + 1 : ℤ) : ℝ) * hStep = a + b + hStep by push_cast; ring]
  set d := x - (a + b + hStep)
  rw [show x - b - hStep = a + d by ring, show x - b = a + hStep + d by ring]
  rcases le_or_gt 0 d with hd | hd
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hd]; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg hd]; ring

private lemma gridHat_add_succ (k : ℤ) {x : ℝ} (hx1 : (k : ℝ) * hStep ≤ x) (hx2 : x ≤ ((k : ℝ) + 1) * hStep) :
    gridHat k x + gridHat (k + 1) x = ENNReal.ofReal hStep := by
  unfold gridHat
  rw [abs_of_nonneg (sub_nonneg.mpr hx1), abs_of_nonpos (by push_cast; linarith),
    ← ENNReal.ofReal_add (by linarith) (by push_cast; linarith)]; congr 1; push_cast; ring

private lemma gridHat_zero_ne {k m : ℤ} {x : ℝ} (hx1 : (k : ℝ) * hStep ≤ x) (hx2 : x ≤ ((k : ℝ) + 1) * hStep)
    (hm1 : m ≠ k) (hm2 : m ≠ k + 1) : gridHat m x = 0 := by
  unfold gridHat; rw [ENNReal.ofReal_eq_zero]
  rcases (by omega : m ≤ k - 1 ∨ k + 2 ≤ m) with hle | hge
  · have : (m : ℝ) * hStep ≤ ((k : ℝ) - 1) * hStep := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hStep_pos.le
    rw [abs_of_nonneg (by linarith [hStep_pos])]; linarith
  · have : ((k : ℝ) + 2) * hStep ≤ (m : ℝ) * hStep := mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hStep_pos.le
    rw [abs_of_nonpos (by linarith [hStep_pos])]; linarith

private lemma sum_gridHat_le (S : Finset ℕ) (off : ℤ) (s : ℝ) :
    ∑ r ∈ S, gridHat ((r : ℤ) - off) s ≤ ENNReal.ofReal hStep := by
  set m : ℤ := ⌊s * 256⌋
  have hm1 : (m : ℝ) * hStep ≤ s := by have h := Int.floor_le (s * 256); unfold hStep; linarith
  have hm2 : s ≤ ((m : ℝ) + 1) * hStep := by have h := (Int.lt_floor_add_one (s * 256)).le; unfold hStep; linarith
  have himg : (∑ r ∈ S, gridHat ((r : ℤ) - off) s) = ∑ k ∈ S.image (fun r : ℕ => (r : ℤ) - off), gridHat k s :=
    (Finset.sum_image (f := fun k : ℤ => gridHat k s) (g := fun r : ℕ => (r : ℤ) - off) (fun a _ b _ h => by dsimp only at h; omega)).symm
  rw [himg, ← Finset.sum_filter_add_sum_filter_not (S.image (fun r : ℕ => (r : ℤ) - off)) (fun k => k = m ∨ k = m + 1)]
  have hz : (∑ k ∈ (S.image (fun r : ℕ => (r : ℤ) - off)).filter (fun k => ¬(k = m ∨ k = m + 1)), gridHat k s) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      simp only [Finset.mem_filter, not_or] at hk
      exact gridHat_zero_ne hm1 hm2 hk.2.1 hk.2.2
  rw [hz, add_zero]
  calc _ ≤ ∑ k ∈ ({m, m + 1} : Finset ℤ), gridHat k s :=
        Finset.sum_le_sum_of_subset fun k hk => by simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; exact hk.2
    _ = gridHat m s + gridHat (m + 1) s := Finset.sum_pair (by omega)
    _ = ENNReal.ofReal hStep := gridHat_add_succ m hm1 hm2

private lemma sq_sum_mul_le (S : Finset ℕ) (b : ℕ → ℕ) (g : ℕ → ℝ≥0∞) :
    (∑ k ∈ S, (b k : ℝ≥0∞) * g k) ^ 2 ≤ (∑ k ∈ S, g k) * (∑ k ∈ S, (b k : ℝ≥0∞) ^ 2 * g k) := by
  have h2ab : ∀ x y : ℕ, 2 * (x * y) ≤ x ^ 2 + y ^ 2 := fun x y => by
    rcases le_total x y with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact le_of_le_of_eq (Nat.le_add_right _ (d ^ 2)) (by ring)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact le_of_le_of_eq (Nat.le_add_right _ (d ^ 2)) (by ring)
  have hmul : (2 : ℝ≥0∞) * (∑ k ∈ S, (b k : ℝ≥0∞) * g k) ^ 2 ≤ (2 : ℝ≥0∞) * ((∑ k ∈ S, g k) * (∑ k ∈ S, (b k : ℝ≥0∞) ^ 2 * g k)) := by
    have hL0 : (2 : ℝ≥0∞) * (∑ k ∈ S, (b k : ℝ≥0∞) * g k) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, (2 : ℝ≥0∞) * ((b i : ℝ≥0∞) * g i * ((b j : ℝ≥0∞) * g j)) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
    have hL : (∑ i ∈ S, ∑ j ∈ S, (2 : ℝ≥0∞) * ((b i : ℝ≥0∞) * g i * ((b j : ℝ≥0∞) * g j))) ≤
        ∑ i ∈ S, ∑ j ∈ S, (((b i : ℝ≥0∞) ^ 2 + (b j : ℝ≥0∞) ^ 2) * (g i * g j)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [show (2 : ℝ≥0∞) * ((b i : ℝ≥0∞) * g i * ((b j : ℝ≥0∞) * g j)) = ((2 * (b i * b j) : ℕ) : ℝ≥0∞) * (g i * g j) by push_cast; ring]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2ab (b i) (b j)) zero_le
    rw [hL0]; refine hL.trans_eq ?_
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ S, ∑ j ∈ S, (b i : ℝ≥0∞) ^ 2 * (g i * g j)) = (∑ k ∈ S, g k) * (∑ k ∈ S, (b k : ℝ≥0∞) ^ 2 * g k) := by
      rw [mul_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ i ∈ S, ∑ j ∈ S, (b j : ℝ≥0∞) ^ 2 * (g i * g j)) = (∑ k ∈ S, g k) * (∑ k ∈ S, (b k : ℝ≥0∞) ^ 2 * g k) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, ← two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hmul

private lemma lintegral_gridHat (k : ℤ) : (∫⁻ s, gridHat k s) = ENNReal.ofReal (hStep ^ 2) := by
  have h1 : ∀ s, gridHat k s = lconv ((gridBox 0).indicator (fun _ => (1 : ℝ≥0∞))) ((gridBox (k - 1)).indicator (fun _ => (1 : ℝ≥0∞))) s := fun s => by
    rw [lconv_gridBox]; congr 1; omega
  simp_rw [h1]; unfold lconv
  rw [lintegral_lintegral_swap (((measurable_const.indicator (mGridBox 0)).comp measurable_snd).mul
    ((measurable_const.indicator (mGridBox (k - 1))).comp (measurable_fst.sub measurable_snd))).aemeasurable]
  have hvol : ∀ j : ℤ, volume (gridBox j) = ENNReal.ofReal hStep := fun j => by
    unfold gridBox; rw [Real.volume_Ioo]; congr 1; ring
  have hin : ∀ x, (∫⁻ s, (gridBox 0).indicator (fun _ => (1 : ℝ≥0∞)) x * (gridBox (k - 1)).indicator (fun _ => (1 : ℝ≥0∞)) (s - x)) =
      (gridBox 0).indicator (fun _ => (1 : ℝ≥0∞)) x * ENNReal.ofReal hStep := fun x => by
    rw [lintegral_const_mul (f := fun s => (gridBox (k - 1)).indicator (fun _ => (1 : ℝ≥0∞)) (s - x)) _ ((measurable_const.indicator (mGridBox _)).comp (measurable_id.sub measurable_const)),
      lintegral_sub_right_eq_self ((gridBox (k - 1)).indicator (fun _ => (1 : ℝ≥0∞))) x, lintegral_indicator (mGridBox _), setLIntegral_one, hvol]
  simp_rw [hin]; rw [lintegral_mul_const _ (measurable_const.indicator (mGridBox 0)), lintegral_indicator (mGridBox 0), setLIntegral_one, hvol, ← ENNReal.ofReal_mul hStep_pos.le, sq]

-- ===========================================================================
-- SECTION 3: Base-2^32 Kronecker Integer Certificate (M = 128)
-- ===========================================================================

private def KBASE : ℕ := 4294967296
private def aPoly : ℕ := 1015838362022095682432729844487726460237943686349237404649055538324334549476870456880616069303275607525339509864513998184058044853502588008048081837456027154600377926967139170982254703691582221232479874052984319759190969976269955186240808648824732704757207512867448580284037484908746246597202488325570971967149196446318823444076431626952858888629108093868152642950176635227011816387488349006247758588338166064642831378209712617168620611515538135856446823843776429520941579094968080481310354245928786266545603541528709130915266345410507781030398909799043995892200167487424690015414717600935172854757579109598865618688422253371472279874231733918326651117077347955283905465771568343815884730668176070008603196298284742552893143684280445265290863543967084195969234405913665140623674068877528237697677529560710206019943063173074404293395807289021991552305780497719018104907928962153396832187600849937718858156708095155682054528241202542439968882634961483161607765027704497797999371379706857795641071921390386656765821069935748382024132385162906551810536474568928058737923488734139537196810799529725772930324525016324827113539401353354206736858467920394357059981946290169466424525938064135454262657105932546662917004759632083827581018597769648475101369875690044247012595128447647584914088667910679133777782200782692804784938124271948924144055723300160535091981819031655675670022028931007147282721007135886694683386122406368800852266701580701590594171102138065439099443693903871681879166160362822968271472029626180844108171391842028998346732175260295932808994550294463796376110664685729765443611120165186195284118040532604007770434179051858167605227433272991283732776508868118702257849859278588061351438393621829870743375391152861699199995080604466416516266974504324850726143944516541126737180952860288285892370404355593759976843384485817226974523374611661972787494921784496522075626316407091317957516100419673327183231754866299622132485045933933039369484500452264120053875618694430125502990390363952908775953693718834407745213882931618450966631311373951939332048692353539557217704347579563244154285076707752277203845738022421135389395777907171449030940190113379417780623824763092282851952248204614584500069052481018075399938014347626327366000081668347292541793229503199714615935688995217876875921839077957611848306391282783256318416066785096280615169319275514324089121067367529591628218864631083937090435220476927261707676309179089600347280090921866610281539788869536
private def cPoly : ℕ := 191688117309953629274668706356231702352124830895502257666374396116058638555523364813126978274123431678889748059405458496153257800964792490689192250406955924305052266601510603268509960983715867069299497504086658652078494111379874218694073104157722335472150465061112902712723491670741376083138668520267723975474992570579328882442444786836606403828761435325951640819428696091777901464956590531047151416753115298814217029445198780038541419983389913855839678772915216316039848710167703771289378869104225080834651147940071222596788411735881022219567388327707025922291669263700489304757375268347744314591026302435756849943086430911964677207188954632165306133834743897799317346183993372755174010018408021645233345587565216250439006406656673992110934185596377979075401040897803211984506942685114180660611723905481717509279519446975660815310674127590022238734222317108612252333605018850179067582860320812123874230684675141549220993715000987047269498384264139121906897112780299849436183039893963814173396173504176710558301107782331510269767527724076956111904835449686879750707531842049716807343631639265273078200434811040328016214536644047748528458507454617698519316329717744649387770348376698204346923347912127321400283312592830391617187472922800782141438535260016542724808064442823996835097357697848416260212537836102942102262753464781139129626048803617362194285415142893618881409142054641697467404149154080304676218785475477683597036476573007647340563933692226637945788380898992834508352486453109346573333012450611585670912702680176032269727161264934961142672178021200186243613827060038785655287894564380763115755894066518757077670778463649325471015348471633776393098411855381017422955862286477082993726587867221830543402746302895226754527550600793974005966756073980001761361379975516914770905719084155980184563906499937279890586027642296556539261023734190126612998781940470966968640112760369582196531512662975803930678431938517008548982066283164567720142946230282182755298725730692937261778670750195165848652175537202844566124168986470982894924702811959023328965983938567985972991875307669254087314060981307299493918062260455436919112965545811604266326118275226513692876890148381983406800161356994043737718029897640261675347050229335863513845602566347525979296476874186753764604038439596708513630306535382469806194094379777928805996745568773661578282258921248614529910270768921599010597176911449771826767729688115691613378515083384523740562637031757460958309805530698931551476282519297760717366468913314700866026797377182233643505448046854097494952805436434623818860165402324613508083173107218982216041502748863514219889982686849629502247227560168414952706082650324904863216941103151953583736700921578190862991087917982586923581876579019522407146518568460389577482685300449176142786864531995755033665164721953524639815688275943617570326083495104899665669398050898808695669977507059031007679294121759009133642694862757099155987643949724439012619709136802421275925904887229329978293856996805306391784789004353618522821386680754089403684335716371446166240883209277727823270278175272729145052942025370514059901297780191092844351092483214493522992402995952907812619456072658197461653850535830460049929835322764629629149628910133831284821704811502433752116858682261131592148055388059509068061894518949726230412513483534417991130295016733206180523476231244375375704422890330553903851320786784656364933980878907922725612597585632772843153877162132562856934451342917499913546798126123989340928005029517066028423167299333530044861311852904200380894069451363439446312055444526928018874231959141645751661212364914916747935071837739668667758518268173428324480293017465160448065479962623951141764280628445971189824656589412521766876201739857586566408378059840972120718373198264824485737694008258026084185931260683518526218563107160675895900096978510300314904927094507366139661607666703093626758133855564857922158055835483158329289391181751852467379864685733062618450165276217759161123522901519060991255147499277733960284239855109403014892909105378474644568500469417131675971148028625463045945787672827733255401673971052328253946265360652891832611066264248697332607462150693320867460288539837635033548106252850911294338859607616644954746732548503915824171972723633166273909611487315734078665089327770644325926196140964900996811094868396121486359156979297760312572920242878058629992807692485017374526743846837793966626747203732288260232888983211605868484097015702201937969196288302268233945792417670130843503310212596932973695756670567239075822222265788139146685291218919835815679908961444598789402730323052366429182358010663434887201765640024410265887609324469911147540927099769545448344535757933113689987521021026864021868678865183240699930440630105939318013040337504502141150182320693026537461510207208380492835024177984023326741997454705109821003612177183573632056456572672597061952109198366387879228400484135540989537682123735855875337085780660
private def bPoly : ℕ := 1031927577755734327699961140008021599203017321025680592575368755633717499478537021445759395647716857422656008699756386566897674480292585679208724181633455438487882766616562619070123114831245150165883337707207504233985659150077597202721236203338670704164423495916085113917919886354187280094842466204234376242370429504345137662688383614823083275940543334096996925961577415702774569902276605156153767781305584156059085044881494883821519975055086000390901979757392744820138622306139451750600269850702955167298632902360417047461101810319770094158170196506314591707411045855260830925181927026303955968064538004680582707318301133018331140507147202560391616786690138152423543377728956057148733498366390364726313725157804707521281534828927624345762381562556089179472963033441755910140875370611262128090757580438855532871006987508478879077444631710703038793853500374631616288143181707828279619173145498309727723124411273756813858259929954821925688363946392155721892684416277627359199082502245190625677715984277575416928210495726553836778951287811023398047115999807266003704948398103899157553607901196714471952863264887511354830077691306537139494390935481955155952093453386597223564851927586955902572167159070191518368880568732016430719647411716554569726752900101939865978602501448242109743024074168396865858579899170509127394464489492148487691253205011504717493259665276297330459627233271132748833903074361237451504495509688370192681481092028090419159509748486223483031716098859960228729960231398060567420465593784490799333100899958912043500620408454621853181547056529032241145430436778520266951538402789747356830710943781466569305499659597151614455452343878493412184363018753046217061263925458849290818804407642189180434131398790131908016593049271444989070071689920986613911842301034612551569521191533439000809966962924794472913874726971170685084597835121667759792782644822034382441877845425487411277567532802809289525204632718463120359255731366071826768557920894305573964631769555128267315278342146973208651149158211509916826783973119920959622246644491037177759360957711228761349985160518846428184790039150950407838769405460896781273306741684684797745544227489761893285937607414465010295053787322449644750274527078025577716606923992068181788837160779180372522783780700943940655045067751959499146208722413036552909871101034316268607677717745645624225195447446264069267713170003258062270154917367348133787568259182587923861936222766348927574159923391621960727018859263110590183101333478796237273741126197626245256973193905463257345253054213854092370132763933777006153517643273578028020760808632122524670732318382608528710869474983357595881910880655573706576357767932484835292770614301991595739819175696047390451284108832807644421070370341502389285520555399828661635242219391197947679072412960201906340820618056909403049724870360433974978412765008594344175523141004268847604649973547977293290771072908225417582223276523585090451937429245992700436617752505443496372936365925663743091114628832706957899386689089134096554915986194613356693445565144183855790541805636411092766155479262147438235464134521076864054872520298865483230122148801853552550441997487973223303284638615037562823265762459213772339614463241192487494879096010915506297843809404712709894388737209980191623269585072992543099756027732706892472973191309420097631149152979428255712402816271506184440615083961790575963256992688316954478422904519021008050733070527710505490281191015889465966214236672725126550668059976806760898390969948271975660385531546181118760330535974266901206326356796159205447242272022270886417331928354032948241622522883140834813437092437954255501516844420762504914155390398288001289049936896830326998905773938005999641503301927502997574071211236763123008128492726176577466847353867334385547325397063908966436608074473622825050486081301582689033329271045176598395035728262144773754814009139204944097593603557867635402768122161075976234667875717668401761380408983922932538671572137523907565961302720638286926212347229728237641460592254891314627491946759642137750288731554359462411716582248844481805886094547431079657287028179193517258725185944929261540557557270952370819137680329502244723976656318151880627870161377215222061507417546120693544868239394134528371002142236559659172894880071770892423955573671853692838450090597971569072185875120608714062810952509493861120220075299843731170327324558829655488265145174132006539526953925632556814174191234994217278599144909616703108124615017592636109720102952363555996193389921265537157437855176138705520739190717015951331180528434993280565548234509819471961061821402100705776518043573846467702269606284387190600627525542096947112633424432082660749604460181437127418291315480944355690149460647445843996225863476607052556265406659267351631666691782673646757948757532524829712266899429145694819752630124998457083393715071437307573027692752945223660145417510674013681482437563282246294421902622906952828855296

private def allLt (B : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.beq x 0
  | n + 1, x => Nat.blt (Nat.mod x KBASE) B && allLt B n (Nat.div x KBASE)

private def allGe (B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => Nat.ble B (Nat.mod x KBASE) && allGe B n (Nat.div x KBASE)

private def revBase (acc : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => acc
  | n + 1, x => revBase (Nat.add (Nat.mul acc KBASE) (Nat.mod x KBASE)) n (Nat.div x KBASE)

private def sumSqPoly (acc : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => acc
  | n + 1, x => sumSqPoly (Nat.add acc (Nat.mul (Nat.mod x KBASE) (Nat.mod x KBASE))) n (Nat.div x KBASE)

private theorem hCerts :
    aPoly * aPoly = bPoly ∧
    allLt 4001 256 aPoly = true ∧ allLt 2001 512 cPoly = true ∧ revBase 0 256 aPoly = aPoly ∧
    sumSqPoly 0 512 cPoly = 237406277 ∧ sumSqPoly 0 511 bPoly = 244841840412726792 ∧
    allGe 74508086 257 ((aPoly * cPoly) / (KBASE ^ 128 * KBASE ^ 127)) = true ∧
    1143 * (237406277 ^ 2) * 244841840412726792 ≤ 2000 * 256 * (74508086 ^ 4) := by decide +kernel

attribute [irreducible] aPoly cPoly bPoly

private def aNat (i : ℕ) : ℕ := (aPoly / KBASE ^ i) % KBASE
private def cNat (j : ℕ) : ℕ := (cPoly / KBASE ^ j) % KBASE
private def bNat (r : ℕ) : ℕ := (bPoly / KBASE ^ r) % KBASE
private lemma hK_pos : 0 < KBASE := by decide

private lemma nat_eq_sum_digits : ∀ N x, x / KBASE ^ N = 0 → x = ∑ i ∈ Finset.range N, ((x / KBASE ^ i) % KBASE) * KBASE ^ i
  | 0, x, hx => by simpa using hx
  | N + 1, x, hx => by
    have ih := nat_eq_sum_digits N (x / KBASE) (by rwa [Nat.div_div_eq_div_mul, ← pow_succ'])
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]; conv_lhs => rw [← Nat.div_add_mod x KBASE, ih]
    rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Nat.div_div_eq_div_mul, ← pow_succ', pow_succ']; ring

private lemma sum_base_lt (N : ℕ) {f : ℕ → ℕ} (hf : ∀ i < N, f i < KBASE) : (∑ i ∈ Finset.range N, f i * KBASE ^ i) < KBASE ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc _ < KBASE ^ n + f n * KBASE ^ n := Nat.add_lt_add_right (ih fun i hi => hf i (by omega)) _
      _ = (f n + 1) * KBASE ^ n := by ring
      _ ≤ KBASE * KBASE ^ n := Nat.mul_le_mul_right _ (hf n (by omega))
      _ = _ := Nat.mul_comm _ _

private lemma digit_of_sum_base (N k : ℕ) {f : ℕ → ℕ} (hk : k < N) (hf : ∀ i < N, f i < KBASE) :
    ((∑ i ∈ Finset.range N, f i * KBASE ^ i) / KBASE ^ k) % KBASE = f k := by
  have hsplit : (∑ i ∈ Finset.range N, f i * KBASE ^ i) = (∑ i ∈ Finset.range k, f i * KBASE ^ i) +
      KBASE ^ k * (f k + KBASE * ∑ j ∈ Finset.range (N - k - 1), f (k + 1 + j) * KBASE ^ j) := by
    conv_lhs => rw [show N = k + (1 + (N - k - 1)) by omega, Finset.sum_range_add]
    congr 1; rw [Finset.sum_range_add, Finset.sum_range_one, add_zero, mul_add, Finset.mul_sum]
    congr 1; · exact Nat.mul_comm _ _
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [show k + (1 + j) = k + 1 + j by omega, pow_add, pow_add, pow_one]; ring
  rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos hK_pos k), Nat.div_eq_of_lt (sum_base_lt k fun i hi => hf i (by omega)),
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf k hk)]

private lemma sum_mul_conv (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (f g : ℕ → ℕ) :
    (∑ i ∈ Finset.range m, f i * KBASE ^ i) * (∑ j ∈ Finset.range n, g j * KBASE ^ j) =
    ∑ k ∈ Finset.range (m + n - 1), (∑ i ∈ Finset.range m, if i ≤ k ∧ k - i < n then f i * g (k - i) else 0) * KBASE ^ k := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; symm; simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_; simp only [Finset.mem_range] at hi; rw [← Finset.sum_filter]; symm
  exact Finset.sum_bij (fun j _ => i + j) (fun j hj => by simp at hj ⊢; omega) (fun _ _ _ _ h => by omega)
    (fun k hk => by simp at hk; exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun j _ => by simp only [Nat.add_sub_cancel_left, pow_add]; ring)

private lemma allLt_spec {B : ℕ} : ∀ N x, allLt B N x = true → x / KBASE ^ N = 0 ∧ ∀ i < N, (x / KBASE ^ i) % KBASE < B
  | 0, x, h => ⟨by simpa [allLt] using h, fun _ hi => by omega⟩
  | N + 1, x, h => by
    simp only [allLt, Bool.and_eq_true, Nat.blt_eq] at h
    have ⟨hdiv, hdig⟩ := allLt_spec N (x / KBASE) h.2
    refine ⟨by rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hdiv, fun i hi => ?_⟩
    cases i with | zero => rw [pow_zero, Nat.div_one]; exact h.1 | succ k => have hk := hdig k (by omega); rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hk

private lemma allGe_spec {B : ℕ} : ∀ N x r, r < N → allGe B N x = true → B ≤ (x / KBASE ^ r) % KBASE
  | 0, _, _, hr, _ => by omega
  | N + 1, x, 0, _, h => by simp only [allGe, Bool.and_eq_true, Nat.ble_eq, pow_zero, Nat.div_one] at h ⊢; exact h.1
  | N + 1, x, r + 1, hr, h => by simp only [allGe, Bool.and_eq_true] at h; have ih := allGe_spec N (x / KBASE) r (by omega) h.2; rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at ih

private lemma revBase_spec : ∀ N acc x, revBase acc N x = acc * KBASE ^ N + ∑ i ∈ Finset.range N, ((x / KBASE ^ i) % KBASE) * KBASE ^ (N - 1 - i)
  | 0, acc, _ => by simp [revBase]
  | N + 1, acc, x => by
    change revBase (acc * KBASE + x % KBASE) N (x / KBASE) = _
    rw [revBase_spec N, Finset.sum_range_succ', add_mul, mul_assoc, ← pow_succ', add_assoc]
    congr 1; simp only [pow_zero, Nat.div_one, Nat.sub_zero, Nat.add_sub_cancel]; rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.div_div_eq_div_mul, ← pow_succ', show N - 1 - i = N - (i + 1) by omega]

private lemma sumSqPoly_spec : ∀ N acc x, sumSqPoly acc N x = acc + ∑ i ∈ Finset.range N, ((x / KBASE ^ i) % KBASE) ^ 2
  | 0, acc, _ => by simp [sumSqPoly]
  | N + 1, acc, x => by
    change sumSqPoly (acc + (x % KBASE) * (x % KBASE)) N (x / KBASE) = _
    rw [sumSqPoly_spec N, Finset.sum_range_succ', pow_zero, Nat.div_one, sq, add_assoc, add_comm ((x % KBASE) * (x % KBASE))]
    congr 2; exact Finset.sum_congr rfl fun i _ => by rw [Nat.div_div_eq_div_mul, ← pow_succ']

attribute [irreducible] allLt allGe revBase sumSqPoly

private lemma aNat_lt {i : ℕ} (hi : i < 256) : aNat i < 4001 := (allLt_spec 256 aPoly hCerts.2.1).2 i hi
private lemma cNat_lt {j : ℕ} (hj : j < 512) : cNat j < 2001 := (allLt_spec 512 cPoly hCerts.2.2.1).2 j hj
private lemma aPoly_eq : aPoly = ∑ i ∈ Finset.range 256, aNat i * KBASE ^ i := nat_eq_sum_digits 256 aPoly (allLt_spec 256 aPoly hCerts.2.1).1
private lemma cPoly_eq : cPoly = ∑ j ∈ Finset.range 512, cNat j * KBASE ^ j := nat_eq_sum_digits 512 cPoly (allLt_spec 512 cPoly hCerts.2.2.1).1

private lemma aNat_symm {i : ℕ} (hi : i < 256) : aNat (255 - i) = aNat i := by
  have hrev : aPoly = ∑ j ∈ Finset.range 256, aNat (255 - j) * KBASE ^ j := by
    have h := revBase_spec 256 0 aPoly; rw [hCerts.2.2.2.1, Nat.zero_mul, Nat.zero_add] at h
    rw [h]; exact Finset.sum_bij (fun j _ => 255 - j) (fun j hj => by simp at hj ⊢; omega) (fun _ h1 _ h2 _ => by simp at h1 h2; omega)
      (fun k hk => by simp at hk; exact ⟨255 - k, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j hj => by simp at hj; simp only [aNat, show 256 - 1 - j = 255 - j by omega, show 255 - (255 - j) = j by omega])
  have hd := digit_of_sum_base 256 i hi (f := fun j => aNat (255 - j)) fun j hj => lt_trans (aNat_lt (by omega)) (by decide)
  rw [← hrev] at hd; exact hd.symm

private lemma bNat_eq_conv (r : ℕ) (hr : r < 511) :
    bNat r = ∑ i ∈ Finset.range 256, if i ≤ r ∧ r - i < 256 then aNat i * aNat (r - i) else 0 := by
  have hlt : ∀ s < 511, (∑ i ∈ Finset.range 256, if i ≤ s ∧ s - i < 256 then aNat i * aNat (s - i) else 0) < KBASE := fun s _ => by
    have hle : (∑ i ∈ Finset.range 256, if i ≤ s ∧ s - i < 256 then aNat i * aNat (s - i) else 0) ≤ ∑ _ ∈ Finset.range 256, 4001 * 4001 :=
      Finset.sum_le_sum fun i hi => by simp only [Finset.mem_range] at hi; split_ifs with h; exacts [Nat.mul_le_mul (aNat_lt hi).le (aNat_lt h.2).le, Nat.zero_le _]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle; unfold KBASE at *; omega
  have hb_eq : bPoly = ∑ s ∈ Finset.range 511, (∑ i ∈ Finset.range 256, if i ≤ s ∧ s - i < 256 then aNat i * aNat (s - i) else 0) * KBASE ^ s := by
    rw [← hCerts.1, aPoly_eq]; exact sum_mul_conv 256 256 (by omega) (by omega) aNat aNat
  have hd := digit_of_sum_base 511 r hr hlt; rw [← hb_eq] at hd; exact hd

private lemma d_sum_ge_Dmin (r : ℕ) (hr : r ≤ 256) : 74508086 ≤ ∑ i ∈ Finset.range 256, aNat i * cNat (256 + r - 1 - i) := by
  have hlt : ∀ s < 767, (∑ i ∈ Finset.range 256, if i ≤ s ∧ s - i < 512 then aNat i * cNat (s - i) else 0) < KBASE := fun s _ => by
    have hle : (∑ i ∈ Finset.range 256, if i ≤ s ∧ s - i < 512 then aNat i * cNat (s - i) else 0) ≤ ∑ _ ∈ Finset.range 256, 4001 * 2001 :=
      Finset.sum_le_sum fun i hi => by simp only [Finset.mem_range] at hi; split_ifs with h; exacts [Nat.mul_le_mul (aNat_lt hi).le (cNat_lt h.2).le, Nat.zero_le _]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle; unfold KBASE at *; omega
  have hd_eq : aPoly * cPoly = ∑ s ∈ Finset.range 767, (∑ i ∈ Finset.range 256, if i ≤ s ∧ s - i < 512 then aNat i * cNat (s - i) else 0) * KBASE ^ s := by
    rw [aPoly_eq, cPoly_eq]; exact sum_mul_conv 256 512 (by omega) (by omega) aNat cNat
  have hd := digit_of_sum_base 767 (255 + r) (by omega) hlt; rw [← hd_eq] at hd
  rw [show (∑ i ∈ Finset.range 256, aNat i * cNat (256 + r - 1 - i)) = ((aPoly * cPoly) / KBASE ^ (255 + r)) % KBASE by
    rw [hd]; exact Finset.sum_congr rfl fun i hi => by simp only [Finset.mem_range] at hi; simp only [show i ≤ 255 + r ∧ 255 + r - i < 512 by omega, and_self, ↓reduceIte, show 256 + r - 1 - i = 255 + r - i by omega]]
  have hge := allGe_spec 257 ((aPoly * cPoly) / (KBASE ^ 128 * KBASE ^ 127)) r (by omega) hCerts.2.2.2.2.2.2.1
  rwa [← pow_add, Nat.div_div_eq_div_mul, ← pow_add] at hge

-- ===========================================================================
-- SECTION 4: Step-Function Convolution & Proof of `Green35.green_35.lower`
-- ===========================================================================

private noncomputable def stepFun (N : ℕ) (off : ℤ) (w : ℕ → ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, (w i : ℝ≥0∞) * (gridBox ((i : ℤ) - off)).indicator (fun _ => (1 : ℝ≥0∞)) x

private lemma stepFun_meas (N : ℕ) (off : ℤ) (w : ℕ → ℕ) : Measurable (stepFun N off w) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_const.indicator measurableSet_Ioo)

private lemma lconv_stepFun (N1 N2 : ℕ) (o1 o2 : ℤ) (w1 w2 : ℕ → ℕ) (x : ℝ) :
    lconv (stepFun N1 o1 w1) (stepFun N2 o2 w2) x =
      ∑ i ∈ Finset.range N1, ∑ j ∈ Finset.range N2, ((w1 i * w2 j : ℕ) : ℝ≥0∞) * gridHat (((i : ℤ) - o1) + ((j : ℤ) - o2) + 1) x := by
  have h1 : lconv (stepFun N1 o1 w1) (stepFun N2 o2 w2) x =
      ∑ i ∈ Finset.range N1, (w1 i : ℝ≥0∞) * lconv ((gridBox ((i : ℤ) - o1)).indicator (fun _ => (1 : ℝ≥0∞))) (stepFun N2 o2 w2) x := by
    unfold lconv; change (∫⁻ t, (∑ i ∈ Finset.range N1, (w1 i : ℝ≥0∞) * (gridBox ((i : ℤ) - o1)).indicator (fun _ => (1 : ℝ≥0∞)) t) * stepFun N2 o2 w2 (x - t)) = _
    simp_rw [Finset.sum_mul]
    rw [lintegral_finsetSum (f := fun i t => (w1 i : ℝ≥0∞) * (gridBox ((i : ℤ) - o1)).indicator (fun _ => (1 : ℝ≥0∞)) t * stepFun N2 o2 w2 (x - t))
      _ fun _ _ => (measurable_const.mul (measurable_const.indicator measurableSet_Ioo)).mul ((stepFun_meas N2 o2 w2).comp (measurable_const.sub measurable_id))]
    refine Finset.sum_congr rfl fun i _ => ?_; simp_rw [mul_assoc]
    exact lintegral_const_mul (f := fun t => (gridBox ((i : ℤ) - o1)).indicator (fun _ => (1 : ℝ≥0∞)) t * stepFun N2 o2 w2 (x - t))
      _ ((measurable_const.indicator measurableSet_Ioo).mul ((stepFun_meas N2 o2 w2).comp (measurable_const.sub measurable_id)))
  rw [h1]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [show lconv ((gridBox ((i : ℤ) - o1)).indicator (fun _ => (1 : ℝ≥0∞))) (stepFun N2 o2 w2) x =
      ∑ j ∈ Finset.range N2, (w2 j : ℝ≥0∞) * gridHat (((i : ℤ) - o1) + ((j : ℤ) - o2) + 1) x by
    unfold lconv; change (∫⁻ t, (gridBox ((i : ℤ) - o1)).indicator (fun _ => (1 : ℝ≥0∞)) t * (∑ j ∈ Finset.range N2, (w2 j : ℝ≥0∞) * (gridBox ((j : ℤ) - o2)).indicator (fun _ => (1 : ℝ≥0∞)) (x - t))) = _
    simp_rw [Finset.mul_sum]
    rw [lintegral_finsetSum (f := fun j t => (gridBox ((i : ℤ) - o1)).indicator (fun _ => (1 : ℝ≥0∞)) t * ((w2 j : ℝ≥0∞) * (gridBox ((j : ℤ) - o2)).indicator (fun _ => (1 : ℝ≥0∞)) (x - t)))
      _ fun _ _ => (measurable_const.indicator measurableSet_Ioo).mul (measurable_const.mul ((measurable_const.indicator measurableSet_Ioo).comp (measurable_const.sub measurable_id)))]
    refine Finset.sum_congr rfl fun j _ => ?_; simp_rw [mul_left_comm ((gridBox ((i : ℤ) - o1)).indicator (fun _ => (1 : ℝ≥0∞)) _)]
    rw [lintegral_const_mul (f := fun t => (gridBox ((i : ℤ) - o1)).indicator (fun _ => (1 : ℝ≥0∞)) t * (gridBox ((j : ℤ) - o2)).indicator (fun _ => (1 : ℝ≥0∞)) (x - t))
      _ ((measurable_const.indicator measurableSet_Ioo).mul ((measurable_const.indicator measurableSet_Ioo).comp (measurable_const.sub measurable_id)))]
    exact congrArg (_ * ·) (lconv_gridBox ((i : ℤ) - o1) ((j : ℤ) - o2) x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Nat.cast_mul]

private noncomputable def F₀ : ℝ → ℝ≥0∞ := stepFun 256 128 aNat
private noncomputable def V₀ : ℝ → ℝ≥0∞ := stepFun 512 256 cNat

private lemma F₀_even (x : ℝ) : F₀ (-x) = F₀ x := by
  unfold F₀ stepFun
  refine Finset.sum_bij (fun i _ => 255 - i) (fun i hi => by simp at hi ⊢; omega) (fun _ h1 _ h2 _ => by simp at h1 h2; omega)
    (fun j hj => by simp at hj; exact ⟨255 - j, Finset.mem_range.mpr (by omega), by omega⟩) fun i hi => ?_
  simp only [Finset.mem_range] at hi; rw [aNat_symm hi]; congr 1
  have hiff : -x ∈ gridBox ((i : ℤ) - 128) ↔ x ∈ gridBox (((255 - i : ℕ) : ℤ) - 128) := by
    rw [gridBox_neg]; exact Iff.of_eq (congrArg (x ∈ gridBox ·) (by omega))
  by_cases hm : -x ∈ gridBox ((i : ℤ) - 128) <;> simp [hm, hiff.mp, mt hiff.mpr]

private lemma lintegral_sq_V₀ : (∫⁻ t, V₀ t ^ 2) = ENNReal.ofReal hStep * (237406277 : ℝ≥0∞) := by
  have hsq : ∀ t, V₀ t ^ 2 = ∑ j ∈ Finset.range 512, ((cNat j : ℝ≥0∞) ^ 2) * (gridBox ((j : ℤ) - 256)).indicator (fun _ => (1 : ℝ≥0∞)) t := fun t => by
    unfold V₀ stepFun
    by_cases hex : ∃ j₀ ∈ Finset.range 512, t ∈ gridBox ((j₀ : ℤ) - 256)
    · rcases hex with ⟨j₀, hj₀, hmem⟩
      have ho : ∀ j ∈ Finset.range 512, j ≠ j₀ → t ∉ gridBox ((j : ℤ) - 256) := fun j _ hne hm => Set.disjoint_left.mp (gridBox_disjoint (by omega : (j : ℤ) - 256 ≠ (j₀ : ℤ) - 256)) hm hmem
      rw [Finset.sum_eq_single j₀ (fun j hj hne => by simp [ho j hj hne]) (fun h => absurd hj₀ h),
        Finset.sum_eq_single j₀ (fun j hj hne => by simp [ho j hj hne]) (fun h => absurd hj₀ h)]; simp [hmem]
    · push Not at hex; rw [Finset.sum_eq_zero fun j hj => by simp [hex j hj], Finset.sum_eq_zero fun j hj => by simp [hex j hj]]; simp
  simp_rw [hsq]
  rw [lintegral_finsetSum (f := fun j t => (cNat j : ℝ≥0∞) ^ 2 * (gridBox ((j : ℤ) - 256)).indicator (fun _ => (1 : ℝ≥0∞)) t) _ fun _ _ => measurable_const.mul (measurable_const.indicator measurableSet_Ioo)]
  have hterm : ∀ j ∈ Finset.range 512, (∫⁻ t, (cNat j : ℝ≥0∞) ^ 2 * (gridBox ((j : ℤ) - 256)).indicator (fun _ => (1 : ℝ≥0∞)) t) = ENNReal.ofReal hStep * (cNat j : ℝ≥0∞) ^ 2 := fun j _ => by
    rw [lintegral_const_mul (f := fun t => (gridBox ((j : ℤ) - 256)).indicator (fun _ => (1 : ℝ≥0∞)) t) _ (measurable_const.indicator (mGridBox _)),
      lintegral_indicator (mGridBox _), setLIntegral_one, gridBox, Real.volume_Ioo,
      show (((((j : ℤ) - 256 : ℤ) : ℝ) + 1) * hStep - (((j : ℤ) - 256 : ℤ) : ℝ) * hStep) = hStep by ring, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  apply congrArg (ENNReal.ofReal hStep * ·)
  have hsum : (∑ j ∈ Finset.range 512, (cNat j) ^ 2) = 237406277 := by have h := sumSqPoly_spec 512 0 cPoly; rw [hCerts.2.2.2.2.1, Nat.zero_add] at h; exact h.symm
  exact_mod_cast hsum

private lemma lconv_F₀_F₀ (s : ℝ) : lconv F₀ F₀ s = ∑ r ∈ Finset.range 511, (bNat r : ℝ≥0∞) * gridHat ((r : ℤ) - 255) s := by
  rw [F₀, lconv_stepFun]
  have hgroup : (∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256, ((aNat i * aNat j : ℕ) : ℝ≥0∞) * gridHat (((i : ℤ) - 128) + ((j : ℤ) - 128) + 1) s) =
      ∑ r ∈ Finset.range 511, (∑ i ∈ Finset.range 256, if i ≤ r ∧ r - i < 256 then ((aNat i * aNat (r - i) : ℕ) : ℝ≥0∞) else 0) * gridHat ((r : ℤ) - 255) s := by
    symm; simp_rw [Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_; simp only [Finset.mem_range] at hi; rw [← Finset.sum_filter]; symm
    exact Finset.sum_bij (fun j _ => i + j) (fun j hj => by simp at hj ⊢; omega) (fun _ _ _ _ h => by omega)
      (fun r hr => by simp at hr; exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j _ => by simp only [Nat.add_sub_cancel_left, show ((i : ℤ) - 128) + ((j : ℤ) - 128) + 1 = (((i + j : ℕ) : ℤ) - 255) by omega])
  rw [hgroup]; refine Finset.sum_congr rfl fun r hr => ?_; simp only [Finset.mem_range] at hr
  apply congrArg (· * gridHat ((r : ℤ) - 255) s); rw [bNat_eq_conv r hr, Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp

private lemma lintegral_sq_lconv_F₀_le : (∫⁻ s, (lconv F₀ F₀ s) ^ 2) ≤ ENNReal.ofReal (hStep ^ 3) * (244841840412726792 : ℝ≥0∞) := by
  have hmHat : ∀ r : ℕ, Measurable (fun s : ℝ => gridHat ((r : ℤ) - 255) s) := fun r =>
    ((continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))).measurable).ennreal_ofReal
  have hpt : ∀ s, (lconv F₀ F₀ s) ^ 2 ≤ ENNReal.ofReal hStep * ∑ r ∈ Finset.range 511, (bNat r : ℝ≥0∞) ^ 2 * gridHat ((r : ℤ) - 255) s := fun s => by
    rw [lconv_F₀_F₀ s]
    exact (sq_sum_mul_le (Finset.range 511) bNat (fun r => gridHat ((r : ℤ) - 255) s)).trans
      (mul_le_mul_of_nonneg_right (sum_gridHat_le (Finset.range 511) 255 s) zero_le)
  calc (∫⁻ s, (lconv F₀ F₀ s) ^ 2)
      ≤ ∫⁻ s, ENNReal.ofReal hStep * ∑ r ∈ Finset.range 511, (bNat r : ℝ≥0∞) ^ 2 * gridHat ((r : ℤ) - 255) s := lintegral_mono hpt
    _ = ENNReal.ofReal hStep * ∑ r ∈ Finset.range 511, (bNat r : ℝ≥0∞) ^ 2 * ENNReal.ofReal (hStep ^ 2) := by
      rw [lintegral_const_mul (f := fun s => ∑ r ∈ Finset.range 511, (bNat r : ℝ≥0∞) ^ 2 * gridHat ((r : ℤ) - 255) s) _
            (Finset.measurable_sum _ fun r _ => measurable_const.mul (hmHat r)),
        lintegral_finsetSum (f := fun r s => (bNat r : ℝ≥0∞) ^ 2 * gridHat ((r : ℤ) - 255) s) _ fun r _ => measurable_const.mul (hmHat r)]
      apply congrArg (ENNReal.ofReal hStep * ·)
      exact Finset.sum_congr rfl fun r _ => by rw [lintegral_const_mul (f := fun s => gridHat ((r : ℤ) - 255) s) _ (hmHat r), lintegral_gridHat]
    _ = ENNReal.ofReal (hStep ^ 3) * (244841840412726792 : ℝ≥0∞) := by
      rw [← Finset.sum_mul, mul_comm _ (ENNReal.ofReal (hStep ^ 2)), ← mul_assoc,
        ← ENNReal.ofReal_mul hStep_pos.le, show hStep * hStep ^ 2 = hStep ^ 3 by ring]
      apply congrArg (ENNReal.ofReal (hStep ^ 3) * ·)
      have hsum : (∑ r ∈ Finset.range 511, (bNat r) ^ 2) = 244841840412726792 := by
        have h := sumSqPoly_spec 511 0 bPoly; rw [hCerts.2.2.2.2.2.1, Nat.zero_add] at h; exact h.symm
      exact_mod_cast hsum

private lemma lconv_F₀_V₀_ge (x : ℝ) (hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    ENNReal.ofReal hStep * (74508086 : ℝ≥0∞) ≤ lconv F₀ V₀ x := by
  rw [F₀, V₀, lconv_stepFun]; have hx0 : 0 ≤ (x + 1 / 2) * 256 := by linarith [hx.1]
  set r : ℕ := min 255 (Nat.floor ((x + 1 / 2) * 256))
  have hr_lt : r < 256 := by omega
  have hr_le : ((r : ℤ) - 128 : ℝ) * hStep ≤ x := by
    have hfl : (r : ℝ) ≤ (x + 1 / 2) * 256 := (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le hx0)
    unfold hStep; push_cast; linarith
  have hr_ge : x ≤ (((r : ℤ) - 128 : ℝ) + 1) * hStep := by
    unfold hStep; by_cases htop : Nat.floor ((x + 1 / 2) * 256) < 255
    · have hlt : (x + 1 / 2) * 256 < (r : ℝ) + 1 := by rw [show r = Nat.floor ((x + 1 / 2) * 256) from Nat.min_eq_right htop.le]; exact Nat.lt_floor_add_one _
      push_cast; linarith
    · rw [show r = 255 from Nat.min_eq_left (by omega)]; push_cast; linarith [hx.2]
  have hsum_le : ∑ i ∈ Finset.range 256, (((aNat i * cNat (256 + r - 1 - i) : ℕ) : ℝ≥0∞) * gridHat ((r : ℤ) - 128) x +
      ((aNat i * cNat (256 + (r + 1) - 1 - i) : ℕ) : ℝ≥0∞) * gridHat (((r : ℤ) - 128) + 1) x) ≤
      ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 512, ((aNat i * cNat j : ℕ) : ℝ≥0∞) * gridHat (((i : ℤ) - 128) + ((j : ℤ) - 256) + 1) x :=
    Finset.sum_le_sum fun i hi => by
      simp only [Finset.mem_range] at hi; set j1 := 256 + r - 1 - i; set j2 := 256 + (r + 1) - 1 - i
      calc ((aNat i * cNat j1 : ℕ) : ℝ≥0∞) * gridHat ((r : ℤ) - 128) x + ((aNat i * cNat j2 : ℕ) : ℝ≥0∞) * gridHat (((r : ℤ) - 128) + 1) x
          = ∑ j ∈ ({j1, j2} : Finset ℕ), ((aNat i * cNat j : ℕ) : ℝ≥0∞) * gridHat (((i : ℤ) - 128) + ((j : ℤ) - 256) + 1) x := by
            rw [Finset.sum_pair (by omega : j1 ≠ j2),
              show ((i : ℤ) - 128) + ((j1 : ℤ) - 256) + 1 = (r : ℤ) - 128 by omega,
              show ((i : ℤ) - 128) + ((j2 : ℤ) - 256) + 1 = ((r : ℤ) - 128) + 1 by omega]
        _ ≤ _ := Finset.sum_le_sum_of_subset fun j hj => by simp at hj ⊢; rcases hj with rfl | rfl <;> omega
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_le
  have hd1 : (74508086 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range 256, ((aNat i * cNat (256 + r - 1 - i) : ℕ) : ℝ≥0∞) := by exact_mod_cast d_sum_ge_Dmin r (by omega)
  have hd2 : (74508086 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range 256, ((aNat i * cNat (256 + (r + 1) - 1 - i) : ℕ) : ℝ≥0∞) := by exact_mod_cast d_sum_ge_Dmin (r + 1) (by omega)
  calc ENNReal.ofReal hStep * (74508086 : ℝ≥0∞)
      = (74508086 : ℝ≥0∞) * (gridHat ((r : ℤ) - 128) x + gridHat (((r : ℤ) - 128) + 1) x) := by rw [gridHat_add_succ ((r : ℤ) - 128) (by exact_mod_cast hr_le) (by exact_mod_cast hr_ge), mul_comm]
    _ = (74508086 : ℝ≥0∞) * gridHat ((r : ℤ) - 128) x + (74508086 : ℝ≥0∞) * gridHat (((r : ℤ) - 128) + 1) x := mul_add _ _ _
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right hd1 zero_le) (mul_le_mul_of_nonneg_right hd2 zero_le)).trans hsum_le

private lemma main_l2_lower_bound {f : ℝ → ℝ} (hf : Green35.IsUnitIntervalDensity f) :
    ENNReal.ofReal (Real.sqrt (1143 / 2000)) ≤ eLpNorm (f ⋆ f) 2 volume := by
  rcases exists_shifted_lconv hf with ⟨G, hG_m, hG_supp, hG_mass, hG_eq⟩
  have hvar0 := variational_dual_bound hG_m (show Measurable F₀ from stepFun_meas 256 128 aNat) (show Measurable V₀ from stepFun_meas 512 256 cNat) hG_supp hG_mass F₀_even lconv_F₀_V₀_ge
  rw [hG_eq, lintegral_sq_V₀] at hvar0
  set K : ℝ≥0∞ := ENNReal.ofReal (hStep ^ 3) * (244841840412726792 : ℝ≥0∞) * (ENNReal.ofReal hStep * (237406277 : ℝ≥0∞)) ^ 2
  have hvar : (ENNReal.ofReal hStep * (74508086 : ℝ≥0∞)) ^ 4 ≤ (eLpNorm (f ⋆ f) 2 volume) ^ 2 * K :=
    hvar0.trans (by
      rw [show (eLpNorm (f ⋆ f) 2 volume) ^ 2 * K = (eLpNorm (f ⋆ f) 2 volume) ^ 2 * (ENNReal.ofReal (hStep ^ 3) * (244841840412726792 : ℝ≥0∞)) * (ENNReal.ofReal hStep * (237406277 : ℝ≥0∞)) ^ 2 by dsimp only [K]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lintegral_sq_lconv_F₀_le zero_le) zero_le)
  have hK_eq : K = ENNReal.ofReal (hStep ^ 5 * ((237406277 : ℝ) ^ 2 * (244841840412726792 : ℝ))) := by
    have halg : ∀ (h c b : ℝ), h ^ 3 * b * (h * c) ^ 2 = h ^ 5 * (c ^ 2 * b) := fun _ _ _ => by ring
    dsimp only [K]; rw [← ENNReal.ofReal_ofNat 237406277, ← ENNReal.ofReal_ofNat 244841840412726792, ← ENNReal.ofReal_mul hStep_pos.le,
      ← ENNReal.ofReal_pow (mul_nonneg hStep_pos.le (by norm_num)), ← ENNReal.ofReal_mul (pow_nonneg hStep_pos.le 3),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hStep_pos.le 3) (by norm_num))]; exact congrArg ENNReal.ofReal (halg _ _ _)
  have hL_eq : (ENNReal.ofReal hStep * (74508086 : ℝ≥0∞)) ^ 4 = ENNReal.ofReal (hStep ^ 4 * (74508086 : ℝ) ^ 4) := by
    have halg : ∀ (h d : ℝ), (h * d) ^ 4 = h ^ 4 * d ^ 4 := fun _ _ => by ring
    rw [← ENNReal.ofReal_ofNat 74508086, ← ENNReal.ofReal_mul hStep_pos.le, ← ENNReal.ofReal_pow (mul_nonneg hStep_pos.le (by norm_num))]; exact congrArg ENNReal.ofReal (halg _ _)
  have hnum_le : ENNReal.ofReal (1143 / 2000) * K ≤ (ENNReal.ofReal hStep * (74508086 : ℝ≥0∞)) ^ 4 := by
    rw [hK_eq, hL_eq, ← ENNReal.ofReal_mul (by norm_num)]; apply ENNReal.ofReal_le_ofReal
    have hcert_real : (1143 : ℝ) * (237406277 : ℝ) ^ 2 * (244841840412726792 : ℝ) ≤ 2000 * 256 * (74508086 : ℝ) ^ 4 := by exact_mod_cast hCerts.2.2.2.2.2.2.2
    have hdiv : ∀ (c b d : ℝ), (1143 : ℝ) * c ^ 2 * b ≤ 2000 * 256 * d ^ 4 → (1143 / 2000 : ℝ) * ((1 / 256) ^ 5 * (c ^ 2 * b)) ≤ (1 / 256) ^ 4 * d ^ 4 := fun _ _ _ h => by linarith
    unfold hStep; exact hdiv _ _ _ hcert_real
  have hK_ne0 : K ≠ 0 := by
    rw [hK_eq, ne_eq, ENNReal.ofReal_eq_zero]; push Not
    exact mul_pos (pow_pos hStep_pos 5) (mul_pos (sq_pos_of_pos (by norm_num)) (by norm_num))
  have hsq_le : ENNReal.ofReal (1143 / 2000) ≤ (eLpNorm (f ⋆ f) 2 volume) ^ 2 :=
    (ENNReal.mul_le_mul_iff_left hK_ne0 (hK_eq ▸ ENNReal.ofReal_ne_top)).mp (hnum_le.trans hvar)
  rw [← show (ENNReal.ofReal (Real.sqrt (1143 / 2000))) ^ 2 = ENNReal.ofReal (1143 / 2000) by rw [sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by norm_num)]] at hsq_le
  by_contra hlt; push Not at hlt; exact not_lt_of_ge hsq_le (by rw [sq, sq]; exact ENNReal.mul_lt_mul hlt hlt)

end Green35Proof

namespace Green35

open MeasureTheory
open scoped Convolution ENNReal

/-- Lower bound for $c(p)$ for $1 < p \le \infty$, improving the known value $\sqrt{4/7}$ at
$p = 2$ or the known value $0.64$ at $p = \infty$. -/
theorem green_35.lower :
    (∀ p, 1 < p → green_35.lower.answer p ≤ c p) ∧
      (ENNReal.ofReal (Real.sqrt (4 / 7)) < green_35.lower.answer 2 ∨
        0.64 < green_35.lower.answer ∞) := by
  constructor
  · intro p _; by_cases hp : p = 2
    · subst hp; simp only [green_35.lower.answer, ↓reduceIte, c]; refine le_sInf ?_; rintro r ⟨f, hf, rfl⟩; exact Green35Proof.main_l2_lower_bound hf
    · simp [green_35.lower.answer, hp]
  · left; simp only [green_35.lower.answer, ↓reduceIte]
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

#print axioms Green35.green_35.lower

end Green35
