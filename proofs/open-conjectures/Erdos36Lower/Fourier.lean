module

public import Erdos36Lower.Discrete
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

lemma sum_Mk_lin {N : ℕ} (hN : 0 < N) {A B : Finset ℤ} (h : Balanced N A B) :
    (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A B k : ℝ) * ((k : ℝ) / (N : ℝ))) / ((N : ℝ) ^ 2) = -2 * zOf N A := by
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  have h1 := sum_Mk_eq h (fun x => x)
  rw [h1]
  have hA := sum_aInd h
  have hB : ∑ t : Fin (2 * N), (1 - aInd A t) = (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, hA]; push_cast; ring
  have hBu : ∑ t : Fin (2 * N), (1 - aInd A t) * uCoord N t = -(N : ℝ) * zOf N A := by
    have hsub : ∀ t : Fin (2 * N), (1 - aInd A t) * uCoord N t = uCoord N t - aInd A t * uCoord N t :=
      fun t => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, sum_uCoord, zero_sub]
    unfold zOf; field_simp
  have hAu : ∑ s : Fin (2 * N), aInd A s * uCoord N s = (N : ℝ) * zOf N A := by
    unfold zOf; field_simp
  have hexp : ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
      aInd A s * (1 - aInd A t) * (uCoord N t - uCoord N s) =
      (∑ s : Fin (2 * N), aInd A s) * (∑ t : Fin (2 * N), (1 - aInd A t) * uCoord N t) -
      (∑ s : Fin (2 * N), aInd A s * uCoord N s) * (∑ t : Fin (2 * N), (1 - aInd A t)) := by
    calc ∑ s : Fin (2 * N), ∑ t : Fin (2 * N), aInd A s * (1 - aInd A t) * (uCoord N t - uCoord N s)
        = ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
            (aInd A s * ((1 - aInd A t) * uCoord N t) - (aInd A s * uCoord N s) * (1 - aInd A t)) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      _ = (∑ s : Fin (2 * N), ∑ t : Fin (2 * N), aInd A s * ((1 - aInd A t) * uCoord N t)) -
          (∑ s : Fin (2 * N), ∑ t : Fin (2 * N), (aInd A s * uCoord N s) * (1 - aInd A t)) := by
          simp_rw [Finset.sum_sub_distrib]
      _ = _ := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexp, hA, hB, hAu, hBu]; field_simp; ring

lemma sum_Mk_sq {N : ℕ} (hN : 0 < N) {A B : Finset ℤ} (h : Balanced N A B) :
    (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A B k : ℝ) * (((k : ℝ) / (N : ℝ)) ^ 2)) / ((N : ℝ) ^ 2) =
      (2 : ℝ) / 3 - 1 / (6 * (N : ℝ) ^ 2) + 2 * (zOf N A) ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  have h1 := sum_Mk_eq h (fun x => x ^ 2)
  rw [h1]
  have hA := sum_aInd h
  have hB : ∑ t : Fin (2 * N), (1 - aInd A t) = (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, hA]; push_cast; ring
  have hBu : ∑ t : Fin (2 * N), (1 - aInd A t) * uCoord N t = -(N : ℝ) * zOf N A := by
    have hsub : ∀ t : Fin (2 * N), (1 - aInd A t) * uCoord N t = uCoord N t - aInd A t * uCoord N t :=
      fun t => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, sum_uCoord, zero_sub]
    unfold zOf; field_simp
  have hAu : ∑ s : Fin (2 * N), aInd A s * uCoord N s = (N : ℝ) * zOf N A := by
    unfold zOf; field_simp
  have hexp : ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
      aInd A s * (1 - aInd A t) * (uCoord N t - uCoord N s) ^ 2 =
      (∑ s : Fin (2 * N), aInd A s) * (∑ t : Fin (2 * N), (1 - aInd A t) * (uCoord N t) ^ 2) +
      (∑ s : Fin (2 * N), aInd A s * (uCoord N s) ^ 2) * (∑ t : Fin (2 * N), (1 - aInd A t)) -
      2 * ((∑ s : Fin (2 * N), aInd A s * uCoord N s) * (∑ t : Fin (2 * N), (1 - aInd A t) * uCoord N t)) := by
    calc ∑ s : Fin (2 * N), ∑ t : Fin (2 * N), aInd A s * (1 - aInd A t) * (uCoord N t - uCoord N s) ^ 2
        = ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
            (aInd A s * ((1 - aInd A t) * (uCoord N t) ^ 2) +
             (aInd A s * (uCoord N s) ^ 2) * (1 - aInd A t) -
             2 * ((aInd A s * uCoord N s) * ((1 - aInd A t) * uCoord N t))) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      _ = (∑ s : Fin (2 * N), ∑ t : Fin (2 * N), aInd A s * ((1 - aInd A t) * (uCoord N t) ^ 2)) +
          (∑ s : Fin (2 * N), ∑ t : Fin (2 * N), (aInd A s * (uCoord N s) ^ 2) * (1 - aInd A t)) -
          (∑ s : Fin (2 * N), ∑ t : Fin (2 * N), 2 * ((aInd A s * uCoord N s) * ((1 - aInd A t) * uCoord N t))) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = _ := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexp, hA, hB, hAu, hBu]
  have hsq_sum : (∑ t : Fin (2 * N), (1 - aInd A t) * (uCoord N t) ^ 2) +
      (∑ s : Fin (2 * N), aInd A s * (uCoord N s) ^ 2) = ∑ t : Fin (2 * N), (uCoord N t) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  have htot := sum_uCoord_sq N hN
  have hcomb : (N : ℝ) * (∑ t : Fin (2 * N), (1 - aInd A t) * (uCoord N t) ^ 2) +
      (∑ s : Fin (2 * N), aInd A s * (uCoord N s) ^ 2) * (N : ℝ) =
      (N : ℝ) * (2 * (N : ℝ) / 3 - 1 / (6 * (N : ℝ))) := by
    linarith [mul_comm (∑ s : Fin (2 * N), aInd A s * (uCoord N s) ^ 2) (N : ℝ),
              congrArg ((N : ℝ) * ·) (hsq_sum.trans htot)]
  rw [hcomb]; field_simp; ring

lemma fourier_A_eq {N : ℕ} (hN : 0 < N) {A B : Finset ℤ} (h : Balanced N A B) (m : ℕ) :
    (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A B k : ℝ) * Real.cos (omegaR m * ((k : ℝ) / (N : ℝ)))) / (2 * (N : ℝ) ^ 2) =
      InOf N m * cOf N A m - 2 * ((cOf N A m) ^ 2 + (sOf N A m) ^ 2) := by
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  have h1 := sum_Mk_eq h (fun x => Real.cos (omegaR m * x))
  rw [h1]
  have hAc : ∑ s : Fin (2 * N), aInd A s * Real.cos (omegaR m * uCoord N s) = 2 * (N : ℝ) * cOf N A m := by
    unfold cOf; field_simp
  have hAs : ∑ s : Fin (2 * N), aInd A s * Real.sin (omegaR m * uCoord N s) = 2 * (N : ℝ) * sOf N A m := by
    unfold sOf; field_simp
  have hBc : ∑ t : Fin (2 * N), (1 - aInd A t) * Real.cos (omegaR m * uCoord N t) =
      (N : ℝ) * InOf N m - 2 * (N : ℝ) * cOf N A m := by
    have hsub : ∀ t, (1 - aInd A t) * Real.cos (omegaR m * uCoord N t) =
        Real.cos (omegaR m * uCoord N t) - aInd A t * Real.cos (omegaR m * uCoord N t) := fun _ => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, hAc]
    unfold InOf; field_simp
  have hBs : ∑ t : Fin (2 * N), (1 - aInd A t) * Real.sin (omegaR m * uCoord N t) =
      -(2 * (N : ℝ) * sOf N A m) := by
    have hsub : ∀ t, (1 - aInd A t) * Real.sin (omegaR m * uCoord N t) =
        Real.sin (omegaR m * uCoord N t) - aInd A t * Real.sin (omegaR m * uCoord N t) := fun _ => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, sum_sin_uCoord, zero_sub, hAs]
  have hexp : ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
      aInd A s * (1 - aInd A t) * Real.cos (omegaR m * (uCoord N t - uCoord N s)) =
      (∑ s : Fin (2 * N), aInd A s * Real.cos (omegaR m * uCoord N s)) *
        (∑ t : Fin (2 * N), (1 - aInd A t) * Real.cos (omegaR m * uCoord N t)) +
      (∑ s : Fin (2 * N), aInd A s * Real.sin (omegaR m * uCoord N s)) *
        (∑ t : Fin (2 * N), (1 - aInd A t) * Real.sin (omegaR m * uCoord N t)) := by
    calc ∑ s : Fin (2 * N), ∑ t : Fin (2 * N), aInd A s * (1 - aInd A t) * Real.cos (omegaR m * (uCoord N t - uCoord N s))
        = ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
            ((aInd A s * Real.cos (omegaR m * uCoord N s)) * ((1 - aInd A t) * Real.cos (omegaR m * uCoord N t)) +
             (aInd A s * Real.sin (omegaR m * uCoord N s)) * ((1 - aInd A t) * Real.sin (omegaR m * uCoord N t))) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [mul_sub (omegaR m), Real.cos_sub]; ring
      _ = (∑ s : Fin (2 * N), ∑ t : Fin (2 * N), (aInd A s * Real.cos (omegaR m * uCoord N s)) * ((1 - aInd A t) * Real.cos (omegaR m * uCoord N t))) +
          (∑ s : Fin (2 * N), ∑ t : Fin (2 * N), (aInd A s * Real.sin (omegaR m * uCoord N s)) * ((1 - aInd A t) * Real.sin (omegaR m * uCoord N t))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexp, hAc, hAs, hBc, hBs]; field_simp; ring

lemma fourier_B_eq {N : ℕ} (hN : 0 < N) {A B : Finset ℤ} (h : Balanced N A B) (m : ℕ) :
    (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A B k : ℝ) * Real.sin (omegaR m * ((k : ℝ) / (N : ℝ)))) / (2 * (N : ℝ) ^ 2) =
      -InOf N m * sOf N A m := by
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  have h1 := sum_Mk_eq h (fun x => Real.sin (omegaR m * x))
  rw [h1]
  have hAc : ∑ s : Fin (2 * N), aInd A s * Real.cos (omegaR m * uCoord N s) = 2 * (N : ℝ) * cOf N A m := by
    unfold cOf; field_simp
  have hAs : ∑ s : Fin (2 * N), aInd A s * Real.sin (omegaR m * uCoord N s) = 2 * (N : ℝ) * sOf N A m := by
    unfold sOf; field_simp
  have hBc : ∑ t : Fin (2 * N), (1 - aInd A t) * Real.cos (omegaR m * uCoord N t) =
      (N : ℝ) * InOf N m - 2 * (N : ℝ) * cOf N A m := by
    have hsub : ∀ t, (1 - aInd A t) * Real.cos (omegaR m * uCoord N t) =
        Real.cos (omegaR m * uCoord N t) - aInd A t * Real.cos (omegaR m * uCoord N t) := fun _ => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, hAc]
    unfold InOf; field_simp
  have hBs : ∑ t : Fin (2 * N), (1 - aInd A t) * Real.sin (omegaR m * uCoord N t) =
      -(2 * (N : ℝ) * sOf N A m) := by
    have hsub : ∀ t, (1 - aInd A t) * Real.sin (omegaR m * uCoord N t) =
        Real.sin (omegaR m * uCoord N t) - aInd A t * Real.sin (omegaR m * uCoord N t) := fun _ => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, sum_sin_uCoord, zero_sub, hAs]
  have hexp : ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
      aInd A s * (1 - aInd A t) * Real.sin (omegaR m * (uCoord N t - uCoord N s)) =
      (∑ s : Fin (2 * N), aInd A s * Real.cos (omegaR m * uCoord N s)) *
        (∑ t : Fin (2 * N), (1 - aInd A t) * Real.sin (omegaR m * uCoord N t)) -
      (∑ s : Fin (2 * N), aInd A s * Real.sin (omegaR m * uCoord N s)) *
        (∑ t : Fin (2 * N), (1 - aInd A t) * Real.cos (omegaR m * uCoord N t)) := by
    calc ∑ s : Fin (2 * N), ∑ t : Fin (2 * N), aInd A s * (1 - aInd A t) * Real.sin (omegaR m * (uCoord N t - uCoord N s))
        = ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
            ((aInd A s * Real.cos (omegaR m * uCoord N s)) * ((1 - aInd A t) * Real.sin (omegaR m * uCoord N t)) -
             (aInd A s * Real.sin (omegaR m * uCoord N s)) * ((1 - aInd A t) * Real.cos (omegaR m * uCoord N t))) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [mul_sub (omegaR m), Real.sin_sub]; ring
      _ = (∑ s : Fin (2 * N), ∑ t : Fin (2 * N), (aInd A s * Real.cos (omegaR m * uCoord N s)) * ((1 - aInd A t) * Real.sin (omegaR m * uCoord N t))) -
          (∑ s : Fin (2 * N), ∑ t : Fin (2 * N), (aInd A s * Real.sin (omegaR m * uCoord N s)) * ((1 - aInd A t) * Real.cos (omegaR m * uCoord N t))) := by
          simp_rw [Finset.sum_sub_distrib]
      _ = _ := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexp, hAc, hAs, hBc, hBs]; field_simp; ring

lemma cs_abs_le_half {N : ℕ} (hN : 0 < N) {A B : Finset ℤ} (h : Balanced N A B) (m : ℕ) :
    |cOf N A m| ≤ 1 / 2 ∧ |sOf N A m| ≤ 1 / 2 ∧ |zOf N A| ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha_nn : ∀ t : Fin (2 * N), 0 ≤ aInd A t := fun t => by unfold aInd; split_ifs <;> norm_num
  have hsumA := sum_aInd h
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold cOf
    rw [abs_div, abs_of_pos h2Npos, div_le_iff₀ h2Npos]
    calc |∑ t : Fin (2 * N), aInd A t * Real.cos (omegaR m * uCoord N t)|
        ≤ ∑ t : Fin (2 * N), |aInd A t * Real.cos (omegaR m * uCoord N t)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ t : Fin (2 * N), aInd A t := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_of_nonneg (ha_nn t)]
          exact mul_le_of_le_one_right (ha_nn t) (Real.abs_cos_le_one _)
      _ = (N : ℝ) := hsumA
      _ = 1 / 2 * (2 * (N : ℝ)) := by ring
  · unfold sOf
    rw [abs_div, abs_of_pos h2Npos, div_le_iff₀ h2Npos]
    calc |∑ t : Fin (2 * N), aInd A t * Real.sin (omegaR m * uCoord N t)|
        ≤ ∑ t : Fin (2 * N), |aInd A t * Real.sin (omegaR m * uCoord N t)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ t : Fin (2 * N), aInd A t := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_of_nonneg (ha_nn t)]
          exact mul_le_of_le_one_right (ha_nn t) (Real.abs_sin_le_one _)
      _ = (N : ℝ) := hsumA
      _ = 1 / 2 * (2 * (N : ℝ)) := by ring
  · unfold zOf
    rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    calc |∑ t : Fin (2 * N), aInd A t * uCoord N t|
        ≤ ∑ t : Fin (2 * N), |aInd A t * uCoord N t| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ t : Fin (2 * N), aInd A t := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_of_nonneg (ha_nn t)]
          have hu1 : |uCoord N t| ≤ 1 := by
            unfold uCoord
            have ht_le : (t.val : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast t.isLt
            have ht_nn : (0 : ℝ) ≤ (t.val : ℝ) := Nat.cast_nonneg _
            rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos, abs_le]
            constructor <;> linarith
          exact mul_le_of_le_one_right (ha_nn t) hu1
      _ = (N : ℝ) := hsumA
      _ = 1 * (N : ℝ) := by ring

private lemma overlap_swap (A B : Finset ℤ) (k : ℤ) : Overlap B A k = Overlap A B (-k) := by
  unfold Overlap
  rw [Finset.product_eq_sprod, Finset.product_eq_sprod]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨b, a⟩ hp
    obtain ⟨hba, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hb, ha⟩ := Finset.mem_product.mp hba
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, by omega⟩
  · rintro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h; cases h; rfl
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, by omega⟩, rfl⟩

private lemma maxOverlap_swap (A B : Finset ℤ) : MaxOverlap B A = MaxOverlap A B := by
  unfold MaxOverlap
  have hbdd : ∀ X Y : Finset ℤ, BddAbove (Set.range (Overlap X Y)) := fun X Y =>
    ⟨X.card * Y.card, by
      rintro _ ⟨k, rfl⟩
      unfold Overlap; rw [Finset.product_eq_sprod]
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_product])⟩
  refine le_antisymm (ciSup_le fun k => ?_) (ciSup_le fun k => ?_)
  · rw [overlap_swap]; exact le_ciSup (hbdd A B) (-k)
  · rw [show Overlap A B k = Overlap B A (-k) by rw [overlap_swap]]
    exact le_ciSup (hbdd B A) (-k)

private def reflSet (N : ℕ) (S : Finset ℤ) : Finset ℤ :=
  S.image (fun x => 2 * (N : ℤ) + 1 - x)

private lemma overlap_refl (N : ℕ) (A B : Finset ℤ) (k : ℤ) :
    Overlap (reflSet N A) (reflSet N B) k = Overlap A B (-k) := by
  unfold Overlap reflSet
  rw [Finset.product_eq_sprod, Finset.product_eq_sprod]
  refine Finset.card_bij (fun p _ => (2 * (N : ℤ) + 1 - p.1, 2 * (N : ℤ) + 1 - p.2)) ?_ ?_ ?_
  · rintro ⟨a', b'⟩ hp
    obtain ⟨hab, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hab
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨by convert ha using 1; omega, by convert hb using 1; omega⟩, by omega⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    have h1 : 2 * (N : ℤ) + 1 - a₁ = 2 * (N : ℤ) + 1 - a₂ := congrArg Prod.fst heq
    have h2 : 2 * (N : ℤ) + 1 - b₁ = 2 * (N : ℤ) + 1 - b₂ := congrArg Prod.snd heq
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    refine ⟨(2 * (N : ℤ) + 1 - a, 2 * (N : ℤ) + 1 - b), ?_, Prod.ext (by omega) (by omega)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, by omega⟩

private lemma maxOverlap_refl (N : ℕ) (A B : Finset ℤ) :
    MaxOverlap (reflSet N A) (reflSet N B) = MaxOverlap A B := by
  unfold MaxOverlap
  have hbdd : ∀ X Y : Finset ℤ, BddAbove (Set.range (Overlap X Y)) := fun X Y =>
    ⟨X.card * Y.card, by
      rintro _ ⟨k, rfl⟩
      unfold Overlap; rw [Finset.product_eq_sprod]
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_product])⟩
  refine le_antisymm (ciSup_le fun k => ?_) (ciSup_le fun k => ?_)
  · rw [overlap_refl]; exact le_ciSup (hbdd A B) (-k)
  · rw [show Overlap A B k = Overlap (reflSet N A) (reflSet N B) (-k) by rw [overlap_refl, neg_neg]]
    exact le_ciSup (hbdd (reflSet N A) (reflSet N B)) (-k)

private lemma balanced_refl {N : ℕ} {A B : Finset ℤ} (h : Balanced N A B) :
    Balanced N (reflSet N A) (reflSet N B) := by
  obtain ⟨hd, hu, hsc⟩ := h
  have hinj : Function.Injective (fun x : ℤ => 2 * (N : ℤ) + 1 - x) := fun x y hxy => by dsimp only at hxy; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hzB
    have : a = b := by omega
    exact Finset.disjoint_left.mp hd ha (this ▸ hb)
  · ext z; simp only [reflSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · have hI : a ∈ Finset.Icc (1 : ℤ) (2 * N) := hu ▸ Finset.mem_union_left _ ha
        simp only [Finset.mem_Icc] at hI; omega
      · have hI : b ∈ Finset.Icc (1 : ℤ) (2 * N) := hu ▸ Finset.mem_union_right _ hb
        simp only [Finset.mem_Icc] at hI; omega
    · intro hz
      have hI : 2 * (N : ℤ) + 1 - z ∈ A ∪ B := by
        rw [hu, Finset.mem_Icc]; omega
      rcases Finset.mem_union.mp hI with ha | hb
      · exact Or.inl ⟨2 * (N : ℤ) + 1 - z, ha, by omega⟩
      · exact Or.inr ⟨2 * (N : ℤ) + 1 - z, hb, by omega⟩
  · unfold reflSet
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj, hsc]

private lemma cOf_refl (N : ℕ) (A : Finset ℤ) (k : ℕ) :
    cOf N (reflSet N A) k = cOf N A k := by
  unfold cOf
  congr 1
  rw [← Equiv.sum_comp (finRevEquiv (2 * N))]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hrev_mem : (((Fin.rev t).val : ℤ) + 1) ∈ reflSet N A ↔ ((t.val : ℤ) + 1) ∈ A := by
    unfold reflSet; simp only [Finset.mem_image, Fin.val_rev]
    have ht : t.val < 2 * N := t.isLt
    constructor
    · rintro ⟨a, ha, heq⟩; convert ha using 1; omega
    · intro ha; exact ⟨(t.val : ℤ) + 1, ha, by omega⟩
  have hind : aInd (reflSet N A) (Fin.rev t) = aInd A t := by
    unfold aInd; simp only [hrev_mem]
  dsimp only [finRevEquiv, Equiv.coe_fn_mk]
  rw [hind, uCoord_rev, mul_neg, Real.cos_neg]

private lemma zOf_refl (N : ℕ) (A : Finset ℤ) :
    zOf N (reflSet N A) = -zOf N A := by
  unfold zOf
  rw [← neg_div]; congr 1
  rw [← Equiv.sum_comp (finRevEquiv (2 * N)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hrev_mem : (((Fin.rev t).val : ℤ) + 1) ∈ reflSet N A ↔ ((t.val : ℤ) + 1) ∈ A := by
    unfold reflSet; simp only [Finset.mem_image, Fin.val_rev]
    have ht : t.val < 2 * N := t.isLt
    constructor
    · rintro ⟨a, ha, heq⟩; convert ha using 1; omega
    · intro ha; exact ⟨(t.val : ℤ) + 1, ha, by omega⟩
  have hind : aInd (reflSet N A) (Fin.rev t) = aInd A t := by
    unfold aInd; simp only [hrev_mem]
  dsimp only [finRevEquiv, Equiv.coe_fn_mk]
  rw [hind, uCoord_rev]; ring

lemma exists_canonical_partition {N : ℕ} (hN : 12 ≤ N) {A B : Finset ℤ} (h : Balanced N A B) :
    ∃ A' B', Balanced N A' B' ∧ MaxOverlap A' B' = MaxOverlap A B ∧
      0 ≤ cOf N A' 1 ∧ cOf N A' 1 ≤ 1 / 2 ∧
      -(1 / 2 : ℝ) ≤ sOf N A' 1 ∧ sOf N A' 1 ≤ 1 / 2 ∧
      0 ≤ zOf N A' ∧ zOf N A' ≤ 1 := by
  have hNpos : 0 < N := by omega
  -- Step 1: ensure 0 ≤ cOf N A₁ 1 via swap A ↔ B
  have hstep1 : ∃ A₁ B₁, Balanced N A₁ B₁ ∧ MaxOverlap A₁ B₁ = MaxOverlap A B ∧ 0 ≤ cOf N A₁ 1 := by
    by_cases hc : 0 ≤ cOf N A 1
    · exact ⟨A, B, h, rfl, hc⟩
    · refine ⟨B, A, ⟨h.1.symm, by rw [Finset.union_comm]; exact h.2.1, h.2.2.symm⟩, maxOverlap_swap A B, ?_⟩
      obtain ⟨_, _, _, _, hBiff⟩ := balanced_cards h
      have hI2 : InOf N 1 = 0 := InOf_even_eq_zero N 1 hN (by omega) rfl
      have hsum0 : ∑ t : Fin (2 * N), Real.cos (omegaR 1 * uCoord N t) = 0 := by
        unfold InOf at hI2
        exact (div_eq_zero_iff.mp hI2).resolve_right (ne_of_gt (Nat.cast_pos.mpr hNpos))
      have hneg : cOf N B 1 = -cOf N A 1 := by
        unfold cOf
        have hba : ∀ t : Fin (2 * N), aInd B t = 1 - aInd A t := by
          intro t; unfold aInd
          have hI : (t.val : ℤ) + 1 ∈ Finset.Icc (1 : ℤ) (2 * N) := by simp; omega
          by_cases ha : ((t.val : ℤ) + 1) ∈ A
          · simp [ha, (hBiff _ hI).not.mpr (not_not.mpr ha)]
          · simp [ha, (hBiff _ hI).mpr ha]
        simp_rw [hba, sub_mul, one_mul, Finset.sum_sub_distrib, hsum0, zero_sub, neg_div]
      linarith
  obtain ⟨A₁, B₁, h1, hM1, hc1⟩ := hstep1
  -- Step 2: ensure 0 ≤ zOf N A' via reflection
  by_cases hz : 0 ≤ zOf N A₁
  · obtain ⟨hb1, hb2, hb3⟩ := cs_abs_le_half hNpos h1 1
    rw [abs_le] at hb1 hb2 hb3
    exact ⟨A₁, B₁, h1, hM1, hc1, hb1.2, hb2.1, hb2.2, hz, hb3.2⟩
  · have h2 := balanced_refl h1
    obtain ⟨hb1, hb2, hb3⟩ := cs_abs_le_half hNpos h2 1
    rw [abs_le] at hb1 hb2 hb3
    refine ⟨reflSet N A₁, reflSet N B₁, h2, (maxOverlap_refl N A₁ B₁).trans hM1, ?_, hb1.2, hb2.1, hb2.2, ?_, hb3.2⟩
    · rw [cOf_refl]; exact hc1
    · rw [zOf_refl]; linarith


end Erdos36
