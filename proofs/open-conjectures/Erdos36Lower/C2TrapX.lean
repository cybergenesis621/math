module

public import Erdos36Lower.Discrete
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

/-! ## Section 3: C^2 Chord Lemma & Discrete-to-Trapezoidal Enclosure -/

lemma c2_chord_bound {f f' f'' : ℝ → ℝ} {a b L2 : ℝ} (hab : a < b) (hL2_nn : 0 ≤ L2)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hL2 : ∀ t, -L2 ≤ f'' t) :
    ∀ x, a ≤ x → x ≤ b →
      f x ≤ ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b + L2 * (b - a) ^ 2 / 8 := by
  intro x hax hxb
  set g : ℝ → ℝ := fun t =>
    f t - (((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b) + L2 / 2 * (t - a) * (t - b)
  set g' : ℝ → ℝ := fun t =>
    f' t - (f b - f a) / (b - a) + L2 / 2 * ((t - b) + (t - a))
  set g'' : ℝ → ℝ := fun t => f'' t + L2
  have hba_pos : 0 < b - a := by linarith
  have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
  have hg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have hlin : HasDerivAt (fun t : ℝ => ((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b)
        ((f b - f a) / (b - a)) t := by
      have h1 : HasDerivAt (fun t : ℝ => (b - t) / (b - a) * f a) (-(1 / (b - a)) * f a) t :=
        ((((hasDerivAt_const t b).sub (hasDerivAt_id t)).div_const (b - a)).mul_const (f a)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => (t - a) / (b - a) * f b) ((1 / (b - a)) * f b) t :=
        ((((hasDerivAt_id t).sub (hasDerivAt_const t a)).div_const (b - a)).mul_const (f b)).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by field_simp; ring)
    have hq : HasDerivAt (fun t : ℝ => L2 / 2 * (t - a) * (t - b)) (L2 / 2 * ((t - b) + (t - a))) t := by
      have h1 := ((hasDerivAt_id t).sub (hasDerivAt_const t a)).const_mul (L2 / 2)
      have h2 := (hasDerivAt_id t).sub (hasDerivAt_const t b)
      exact (h1.mul h2).congr_deriv (by simp; ring)
    exact ((hf t).sub hlin).add hq
  have hg' : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 := (hf' t).sub (hasDerivAt_const t ((f b - f a) / (b - a)))
    have h2 : HasDerivAt (fun t : ℝ => L2 / 2 * ((t - b) + (t - a))) L2 t :=
      ((((hasDerivAt_id t).sub (hasDerivAt_const t b)).add
        ((hasDerivAt_id t).sub (hasDerivAt_const t a))).const_mul (L2 / 2)).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hga : g a = 0 := by dsimp only [g]; field_simp; ring
  have hgb : g b = 0 := by dsimp only [g]; field_simp; ring
  have hgx_le : g x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hax_lt : a < x := lt_of_le_of_ne hax (fun h => by subst h; linarith)
    have hxb_lt : x < b := lt_of_le_of_ne hxb (fun h => by subst h; linarith)
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope g g' hax_lt
      (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope g g' hxb_lt
      (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
    have hc₁_pos : 0 < g' c₁ := by rw [hs₁, hga, sub_zero]; exact div_pos hpos (by linarith)
    have hc₂_neg : g' c₂ < 0 := by
      rw [hs₂, hgb, zero_sub]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    obtain ⟨ξ, _, hs₃⟩ := exists_hasDerivAt_eq_slope g' g'' hc12
      (fun t _ => (hg' t).continuousAt.continuousWithinAt) (fun t _ => hg' t)
    have hξ_neg : g'' ξ < 0 := by
      rw [hs₃]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hξ_nn : 0 ≤ g'' ξ := by dsimp only [g'']; linarith [hL2 ξ]
    linarith
  have hprod_le : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg ((x - a) - (b - x))]
  have hterm : L2 / 2 * (x - a) * (b - x) ≤ L2 * (b - a) ^ 2 / 8 := by nlinarith
  dsimp only [g] at hgx_le
  linarith

lemma ap_linear_cell_sum {a b ya yb z0 : ℝ} {N G m : ℕ}
    (hN : 0 < N) (hG : 0 < G) (hwidth : b - a = 1 / (G : ℝ))
    (hya : 0 ≤ ya) (hyb : 0 ≤ yb) (hm : 0 < m)
    (hz0_lo : a ≤ z0) (hz0_hi : z0 ≤ a + 1 / (N : ℝ))
    (hz1_lo : b - 1 / (N : ℝ) ≤ z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ))
    (hz1_hi : z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ) ≤ b) :
    (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
      (((b - (z0 + (r : ℝ) / (N : ℝ))) * (G : ℝ)) * ya +
       (((z0 + (r : ℝ) / (N : ℝ)) - a) * (G : ℝ)) * yb) ≤
      (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) * (ya + yb) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hGne : (G : ℝ) ≠ 0 := ne_of_gt hGpos
  have hsum_r : ∑ r ∈ Finset.range m, (r : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2 := by
    have hnat : 2 * (∑ r ∈ Finset.range m, r) = m * (m - 1) := by
      have := Finset.sum_range_id_mul_two m; linarith
    have hr : 2 * (∑ r ∈ Finset.range m, (r : ℝ)) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hnat
      simpa [Nat.cast_sum] using h
    linarith
  have hsum_eval : ∑ r ∈ Finset.range m,
      (((b - (z0 + (r : ℝ) / (N : ℝ))) * (G : ℝ)) * ya +
       (((z0 + (r : ℝ) / (N : ℝ)) - a) * (G : ℝ)) * yb) =
      ((m : ℝ) / 2) * (G : ℝ) *
        ((2 * b - (z0 + (z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ)))) * ya +
         ((z0 + (z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ))) - 2 * a) * yb) := by
    have hlin : ∀ r : ℕ,
        (((b - (z0 + (r : ℝ) / (N : ℝ))) * (G : ℝ)) * ya +
         (((z0 + (r : ℝ) / (N : ℝ)) - a) * (G : ℝ)) * yb) =
        ((b - z0) * (G : ℝ) * ya + (z0 - a) * (G : ℝ) * yb) +
        (r : ℝ) * ((G : ℝ) / (N : ℝ) * (yb - ya)) := fun r => by ring
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
             ← Finset.sum_mul, hsum_r]
    field_simp; ring
  rw [hsum_eval]
  set s := z0 + (z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ))
  have hs_lo : a + b - 1 / (N : ℝ) ≤ s := by dsimp only [s]; linarith
  have hs_hi : s ≤ a + b + 1 / (N : ℝ) := by dsimp only [s]; linarith
  have hm_le : (m : ℝ) ≤ (N : ℝ) / (G : ℝ) + 1 := by
    have hdiff : ((m - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (G : ℝ) := by linarith
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
    rw [hm1, div_le_iff₀ hNpos] at hdiff
    have : 1 / (G : ℝ) * (N : ℝ) = (N : ℝ) / (G : ℝ) := by ring
    linarith
  have h1 : (2 * b - s) * (G : ℝ) ≤ 1 + (G : ℝ) / (N : ℝ) := by
    have : 2 * b - s ≤ 1 / (G : ℝ) + 1 / (N : ℝ) := by linarith
    calc (2 * b - s) * (G : ℝ) ≤ (1 / (G : ℝ) + 1 / (N : ℝ)) * (G : ℝ) :=
          mul_le_mul_of_nonneg_right this (le_of_lt hGpos)
      _ = 1 + (G : ℝ) / (N : ℝ) := by field_simp
  have h2 : (s - 2 * a) * (G : ℝ) ≤ 1 + (G : ℝ) / (N : ℝ) := by
    have : s - 2 * a ≤ 1 / (G : ℝ) + 1 / (N : ℝ) := by linarith
    calc (s - 2 * a) * (G : ℝ) ≤ (1 / (G : ℝ) + 1 / (N : ℝ)) * (G : ℝ) :=
          mul_le_mul_of_nonneg_right this (le_of_lt hGpos)
      _ = 1 + (G : ℝ) / (N : ℝ) := by field_simp
  have h3 : (G : ℝ) * ((2 * b - s) * ya + (s - 2 * a) * yb) ≤
      (1 + (G : ℝ) / (N : ℝ)) * (ya + yb) := by
    have ha' : (G : ℝ) * ((2 * b - s) * ya) ≤ (1 + (G : ℝ) / (N : ℝ)) * ya := by
      rw [← mul_assoc, mul_comm (G : ℝ)]; exact mul_le_mul_of_nonneg_right h1 hya
    have hb' : (G : ℝ) * ((s - 2 * a) * yb) ≤ (1 + (G : ℝ) / (N : ℝ)) * yb := by
      rw [← mul_assoc, mul_comm (G : ℝ)]; exact mul_le_mul_of_nonneg_right h2 hyb
    linarith
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hfactor : (1 / (N : ℝ)) * ((m : ℝ) / 2) ≤ (1 + (G : ℝ) / (N : ℝ)) * (1 / (2 * (G : ℝ))) := by
    have : (1 + (G : ℝ) / (N : ℝ)) * (1 / (2 * (G : ℝ))) = ((N : ℝ) / (G : ℝ) + 1) / (2 * (N : ℝ)) := by
      field_simp
    rw [this]
    have h4 : (1 / (N : ℝ)) * ((m : ℝ) / 2) = (m : ℝ) / (2 * (N : ℝ)) := by ring
    rw [h4]
    exact div_le_div_of_nonneg_right hm_le (by linarith)
  calc (1 / (N : ℝ)) * (((m : ℝ) / 2) * (G : ℝ) * ((2 * b - s) * ya + (s - 2 * a) * yb))
      = ((1 / (N : ℝ)) * ((m : ℝ) / 2)) * ((G : ℝ) * ((2 * b - s) * ya + (s - 2 * a) * yb)) := by ring
    _ ≤ ((1 / (N : ℝ)) * ((m : ℝ) / 2)) * ((1 + (G : ℝ) / (N : ℝ)) * (ya + yb)) := by
          exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by rw [one_div_nonneg]; exact le_of_lt hNpos) (by linarith))
    _ ≤ ((1 + (G : ℝ) / (N : ℝ)) * (1 / (2 * (G : ℝ)))) * ((1 + (G : ℝ) / (N : ℝ)) * (ya + yb)) := by
          exact mul_le_mul_of_nonneg_right hfactor (mul_nonneg (add_nonneg zero_le_one (div_nonneg (le_of_lt hGpos) (le_of_lt hNpos))) (by linarith))
    _ = (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) * (ya + yb) := by ring

lemma sum_pair_eq_trap (M : ℕ) (hM : 0 < M) (y : ℕ → ℝ) :
    ∑ j ∈ Finset.range M, (y j + y (j + 1)) =
      ∑ j ∈ Finset.range (M + 1), (if j = 0 ∨ j = M then (1 : ℝ) else 2) * y j := by
  have h1 : ∑ j ∈ Finset.range M, (y j + y (j + 1)) =
      (∑ j ∈ Finset.range M, y j) + (∑ j ∈ Finset.range M, y (j + 1)) :=
    Finset.sum_add_distrib
  rw [h1]
  have h2 : ∑ j ∈ Finset.range (M + 1), (if j = 0 ∨ j = M then (1 : ℝ) else 2) * y j =
      (∑ j ∈ Finset.range (M + 1), if j < M then y j else 0) +
      (∑ j ∈ Finset.range (M + 1), if 0 < j then y j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases h0 : j = 0
    · subst h0; simp [hM]
    · by_cases hEq : j = M
      · subst hEq; simp [hM]
      · have hlt : j < M := lt_of_le_of_ne hjle hEq
        have hpos : 0 < j := Nat.pos_of_ne_zero h0
        simp [h0, hEq, hlt, hpos]; ring
  rw [h2]
  congr 1
  · rw [Finset.sum_range_succ]; simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)]
  · rw [Finset.sum_range_succ']; simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [if_pos (Nat.succ_pos j)]

lemma cell_c2_pos_bound {f f' f'' : ℝ → ℝ} {a b L2 : ℝ} {G : ℕ}
    (hG : 0 < G) (hL2_nn : 0 ≤ L2) (hwidth : b - a = 1 / (G : ℝ))
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hL2 : ∀ t, -L2 ≤ f'' t) {x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    max (f x) 0 ≤
      ((b - x) * (G : ℝ)) * max (f a + L2 / (8 * (G : ℝ) ^ 2)) 0 +
      ((x - a) * (G : ℝ)) * max (f b + L2 / (8 * (G : ℝ) ^ 2)) 0 := by
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hab : a < b := by
    have : (0 : ℝ) < 1 / (G : ℝ) := one_div_pos.mpr hGpos
    linarith
  have hchord := c2_chord_bound hab hL2_nn hf hf' hL2 x hax hxb
  have hba_inv : 1 / (b - a) = (G : ℝ) := by rw [hwidth, one_div_one_div]
  have hw1 : (b - x) / (b - a) = (b - x) * (G : ℝ) := by rw [div_eq_mul_one_div, hba_inv]
  have hw2 : (x - a) / (b - a) = (x - a) * (G : ℝ) := by rw [div_eq_mul_one_div, hba_inv]
  have hwsum : (b - x) * (G : ℝ) + (x - a) * (G : ℝ) = 1 := by
    have hGne : (G : ℝ) ≠ 0 := ne_of_gt hGpos
    have : (b - x) * (G : ℝ) + (x - a) * (G : ℝ) = (b - a) * (G : ℝ) := by ring
    rw [this, hwidth]; field_simp
  have hE : L2 * (b - a) ^ 2 / 8 = L2 / (8 * (G : ℝ) ^ 2) := by
    have hGne : (G : ℝ) ≠ 0 := ne_of_gt hGpos
    rw [hwidth]; field_simp
  have h1_nn : 0 ≤ (b - x) * (G : ℝ) := mul_nonneg (by linarith) (le_of_lt hGpos)
  have h2_nn : 0 ≤ (x - a) * (G : ℝ) := mul_nonneg (by linarith) (le_of_lt hGpos)
  have hfx_le : f x ≤ ((b - x) * (G : ℝ)) * max (f a + L2 / (8 * (G : ℝ) ^ 2)) 0 +
      ((x - a) * (G : ℝ)) * max (f b + L2 / (8 * (G : ℝ) ^ 2)) 0 := by
    have hstep1 : f x ≤ ((b - x) * (G : ℝ)) * (f a + L2 / (8 * (G : ℝ) ^ 2)) +
        ((x - a) * (G : ℝ)) * (f b + L2 / (8 * (G : ℝ) ^ 2)) := by
      rw [hw1, hw2, hE] at hchord
      have hsplit : ((b - x) * (G : ℝ)) * (f a + L2 / (8 * (G : ℝ) ^ 2)) +
          ((x - a) * (G : ℝ)) * (f b + L2 / (8 * (G : ℝ) ^ 2)) =
          ((b - x) * (G : ℝ)) * f a + ((x - a) * (G : ℝ)) * f b +
          ((b - x) * (G : ℝ) + (x - a) * (G : ℝ)) * (L2 / (8 * (G : ℝ) ^ 2)) := by ring
      rw [hsplit, hwsum, one_mul]; exact hchord
    have ha' := mul_le_mul_of_nonneg_left (le_max_left (f a + L2 / (8 * (G : ℝ) ^ 2)) 0) h1_nn
    have hb' := mul_le_mul_of_nonneg_left (le_max_left (f b + L2 / (8 * (G : ℝ) ^ 2)) 0) h2_nn
    linarith
  exact max_le hfx_le (add_nonneg (mul_nonneg h1_nn (le_max_right _ _)) (mul_nonneg h2_nn (le_max_right _ _)))

lemma discrete_sum_pos_le_trap_x {f f' f'' : ℝ → ℝ} {L2 : ℝ} {N G : ℕ}
    (hG : 0 < G) (hNG : 2 * G ≤ N) (hL2_nn : 0 ≤ L2)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hL2 : ∀ t, -L2 ≤ f'' t) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      max (f ((k : ℝ) / (N : ℝ))) 0 ≤
    (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) *
      ∑ j ∈ Finset.range (4 * G + 1),
        (if j = 0 ∨ j = 4 * G then (1 : ℝ) else 2) *
          max (f (((j : ℝ) - 2 * (G : ℝ)) / (G : ℝ)) + L2 / (8 * (G : ℝ) ^ 2)) 0 := by
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hGne : (G : ℝ) ≠ 0 := ne_of_gt hGpos
  -- Step 1: embed Icc (-(2N-1)) (2N-1) into range (4*N) via s = k + 2N
  have h_embed : ∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      max (f ((k : ℝ) / (N : ℝ))) 0 ≤
      ∑ s ∈ Finset.range (4 * N), max (f (-2 + (s : ℝ) / (N : ℝ))) 0 := by
    have hshift : ∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
        max (f ((k : ℝ) / (N : ℝ))) 0 =
        ∑ s ∈ (Finset.range (4 * N)).filter (fun s => 0 < s),
          max (f (-2 + (s : ℝ) / (N : ℝ))) 0 := by
      refine Finset.sum_bij (fun k _ => (k + 2 * (N : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs
        refine ⟨(s : ℤ) - 2 * (N : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        congr 2
        have hcast : (((k + 2 * (N : ℤ)).toNat : ℕ) : ℝ) = (k : ℝ) + 2 * (N : ℝ) := by
          have : (((k + 2 * (N : ℤ)).toNat : ℕ) : ℤ) = k + 2 * (N : ℤ) := by omega
          exact_mod_cast this
        rw [hcast]; field_simp; ring
    rw [hshift]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_right _ _)
  -- Step 2: fiberwise over j = s * G / N ∈ range (4 * G)
  have hmaps : ∀ s ∈ Finset.range (4 * N), s * G / N ∈ Finset.range (4 * G) := by
    intro s hs
    have hslt : s < 4 * N := Finset.mem_range.mp hs
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hN]
    have : s * G < (4 * N) * G := Nat.mul_lt_mul_of_pos_right hslt hG
    linarith [mul_comm (4 * G) N, mul_assoc 4 N G]
  have hfiber : ∑ s ∈ Finset.range (4 * N), max (f (-2 + (s : ℝ) / (N : ℝ))) 0 =
      ∑ j ∈ Finset.range (4 * G),
        ∑ s ∈ (Finset.range (4 * N)).filter (fun s => s * G / N = j),
          max (f (-2 + (s : ℝ) / (N : ℝ))) 0 :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  -- Step 3: bound each cell j
  set y : ℕ → ℝ := fun j => max (f (((j : ℝ) - 2 * (G : ℝ)) / (G : ℝ)) + L2 / (8 * (G : ℝ) ^ 2)) 0
  have hcell : ∀ j ∈ Finset.range (4 * G),
      (1 / (N : ℝ)) * ∑ s ∈ (Finset.range (4 * N)).filter (fun s => s * G / N = j),
        max (f (-2 + (s : ℝ) / (N : ℝ))) 0 ≤
      (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) * (y j + y (j + 1)) := by
    intro j hj
    have hjlt : j < 4 * G := Finset.mem_range.mp hj
    set s0 : ℕ := (j * N + G - 1) / G
    set s1 : ℕ := ((j + 1) * N - 1) / G
    have hs0_ge : j * N ≤ s0 * G := by
      dsimp only [s0]
      have hdm := Nat.div_add_mod (j * N + G - 1) G
      have hmlt := Nat.mod_lt (j * N + G - 1) hG
      rw [Nat.mul_comm] at hdm; omega
    have hs0_lt : s0 * G < j * N + G := by
      dsimp only [s0]
      have hdm := Nat.div_add_mod (j * N + G - 1) G
      rw [Nat.mul_comm] at hdm; omega
    have hs1_le : s1 * G ≤ (j + 1) * N - 1 := by
      dsimp only [s1]
      have hdm := Nat.div_add_mod ((j + 1) * N - 1) G
      rw [Nat.mul_comm] at hdm; omega
    have hs1_ge : (j + 1) * N ≤ (s1 + 1) * G := by
      dsimp only [s1]
      have hdm := Nat.div_add_mod ((j + 1) * N - 1) G
      have hmlt := Nat.mod_lt ((j + 1) * N - 1) hG
      have hpos1 : 1 ≤ (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
      rw [Nat.mul_comm] at hdm
      rw [Nat.add_mul _ 1 G, Nat.one_mul]; omega
    have hs01 : s0 ≤ s1 := by
      have h1 : s0 * G < (s1 + 1) * G := by
        have hjn : (j + 1) * N = j * N + N := by ring
        linarith [hs0_lt, hs1_ge, hjn, hNG]
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right h1)
    have hs1_lt4N : s1 < 4 * N := by
      have h1 : s1 * G < (4 * N) * G := by
        have h2 : (j + 1) * N ≤ (4 * G) * N := Nat.mul_le_mul_right N hjlt
        have hpos1 : 1 ≤ (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
        have hcomm : (4 * G) * N = (4 * N) * G := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
    set m : ℕ := s1 - s0 + 1
    have hm_pos : 0 < m := by omega
    have hfilt_eq : ∑ s ∈ (Finset.range (4 * N)).filter (fun s => s * G / N = j),
        max (f (-2 + (s : ℝ) / (N : ℝ))) 0 =
        ∑ r ∈ Finset.range m, max (f (-2 + (s0 : ℝ) / (N : ℝ) + (r : ℝ) / (N : ℝ))) 0 := by
      refine Finset.sum_bij (fun s _ => s - s0) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
        have hdm := Nat.div_add_mod (s * G) N
        have hmlt := Nat.mod_lt (s * G) hN
        rw [hs.2, Nat.mul_comm] at hdm
        have hlo : j * N ≤ s * G := by omega
        have hhi : s * G < (j + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hs_ge : s0 ≤ s := by
          by_contra hlt; push Not at hlt
          have h1 : (s + 1) * G ≤ s0 * G := Nat.mul_le_mul_right G hlt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hs_le : s ≤ s1 := by
          by_contra hgt; push Not at hgt
          have h1 : (s1 + 1) * G ≤ s * G := Nat.mul_le_mul_right G hgt
          omega
        omega
      · intro a ha b hb heq
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb
        have hda := Nat.div_add_mod (a * G) N; rw [ha.2, Nat.mul_comm] at hda
        have hdb := Nat.div_add_mod (b * G) N; rw [hb.2, Nat.mul_comm] at hdb
        have ha_ge : s0 ≤ a := by
          by_contra hlt; push Not at hlt
          have h1 : (a + 1) * G ≤ s0 * G := Nat.mul_le_mul_right G hlt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hb_ge : s0 ≤ b := by
          by_contra hlt; push Not at hlt
          have h1 : (b + 1) * G ≤ s0 * G := Nat.mul_le_mul_right G hlt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        omega
      · intro r hr
        have hrlt : r < m := Finset.mem_range.mp hr
        refine ⟨s0 + r, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hlo : j * N ≤ (s0 + r) * G := by rw [Nat.add_mul]; omega
        have hhi : (s0 + r) * G < (j + 1) * N := by
          have : s0 + r ≤ s1 := by omega
          have h1 : (s0 + r) * G ≤ s1 * G := Nat.mul_le_mul_right G this
          have hpos1 : 1 ≤ (j + 1) * N := Nat.mul_pos (Nat.succ_pos j) hN
          omega
        exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hN).mpr hhi))
          ((Nat.le_div_iff_mul_le hN).mpr hlo)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        have hda := Nat.div_add_mod (s * G) N; rw [hs.2, Nat.mul_comm] at hda
        have hs_ge : s0 ≤ s := by
          by_contra hlt; push Not at hlt
          have h1 : (s + 1) * G ≤ s0 * G := Nat.mul_le_mul_right G hlt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        congr 2
        have hcast : ((s - s0 : ℕ) : ℝ) = (s : ℝ) - (s0 : ℝ) := Nat.cast_sub hs_ge
        rw [hcast]; ring
    rw [hfilt_eq]
    set a : ℝ := ((j : ℝ) - 2 * (G : ℝ)) / (G : ℝ)
    set b : ℝ := (((j + 1 : ℕ) : ℝ) - 2 * (G : ℝ)) / (G : ℝ)
    set z0 : ℝ := -2 + (s0 : ℝ) / (N : ℝ)
    have hwidth : b - a = 1 / (G : ℝ) := by dsimp only [a, b]; push_cast; field_simp; ring
    have hz0_lo : a ≤ z0 := by
      dsimp only [a, z0]
      have hr : (j : ℝ) * (N : ℝ) ≤ (s0 : ℝ) * (G : ℝ) := by exact_mod_cast hs0_ge
      rw [show ((j : ℝ) - 2 * (G : ℝ)) / (G : ℝ) = -2 + (j : ℝ) / (G : ℝ) by field_simp; ring]
      have : (j : ℝ) / (G : ℝ) ≤ (s0 : ℝ) / (N : ℝ) := (div_le_div_iff₀ hGpos hNpos).mpr hr
      linarith
    have hz0_hi : z0 ≤ a + 1 / (N : ℝ) := by
      dsimp only [a, z0]
      have hr : (s0 : ℝ) * (G : ℝ) ≤ (j : ℝ) * (N : ℝ) + (G : ℝ) := by exact_mod_cast (le_of_lt hs0_lt)
      rw [show ((j : ℝ) - 2 * (G : ℝ)) / (G : ℝ) = -2 + (j : ℝ) / (G : ℝ) by field_simp; ring]
      have : (s0 : ℝ) / (N : ℝ) ≤ (j : ℝ) / (G : ℝ) + 1 / (N : ℝ) := by
        rw [show (j : ℝ) / (G : ℝ) + 1 / (N : ℝ) = ((j : ℝ) * (N : ℝ) + (G : ℝ)) / ((G : ℝ) * (N : ℝ)) by field_simp]
        rw [div_le_div_iff₀ hNpos (mul_pos hGpos hNpos)]
        nlinarith
      linarith
    have hz1_eq : z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ) = -2 + (s1 : ℝ) / (N : ℝ) := by
      dsimp only [z0]
      have h1 : m - 1 = s1 - s0 := by omega
      rw [h1, Nat.cast_sub hs01]; ring
    have hz1_lo : b - 1 / (N : ℝ) ≤ z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [hz1_eq]; dsimp only [b]
      have hr : ((j + 1 : ℕ) : ℝ) * (N : ℝ) ≤ ((s1 + 1 : ℕ) : ℝ) * (G : ℝ) := by exact_mod_cast hs1_ge
      push_cast at hr ⊢
      rw [show (((j : ℝ) + 1) - 2 * (G : ℝ)) / (G : ℝ) = -2 + ((j : ℝ) + 1) / (G : ℝ) by field_simp; ring]
      have : ((j : ℝ) + 1) / (G : ℝ) - 1 / (N : ℝ) ≤ (s1 : ℝ) / (N : ℝ) := by
        rw [show ((j : ℝ) + 1) / (G : ℝ) - 1 / (N : ℝ) = (((j : ℝ) + 1) * (N : ℝ) - (G : ℝ)) / ((G : ℝ) * (N : ℝ)) by field_simp]
        rw [div_le_div_iff₀ (mul_pos hGpos hNpos) hNpos]
        nlinarith
      linarith
    have hz1_hi : z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ) ≤ b := by
      rw [hz1_eq]; dsimp only [b]
      have hpos1 : 1 ≤ (j + 1) * N := by nlinarith
      have hr : (s1 : ℝ) * (G : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (N : ℝ) := by
        exact_mod_cast (hs1_le.trans (Nat.sub_le _ _))
      push_cast at hr ⊢
      rw [show (((j : ℝ) + 1) - 2 * (G : ℝ)) / (G : ℝ) = -2 + ((j : ℝ) + 1) / (G : ℝ) by field_simp; ring]
      have : (s1 : ℝ) / (N : ℝ) ≤ ((j : ℝ) + 1) / (G : ℝ) := (div_le_div_iff₀ hNpos hGpos).mpr hr
      linarith
    have hpt : ∀ r ∈ Finset.range m,
        max (f (z0 + (r : ℝ) / (N : ℝ))) 0 ≤
          ((b - (z0 + (r : ℝ) / (N : ℝ))) * (G : ℝ)) * y j +
          (((z0 + (r : ℝ) / (N : ℝ)) - a) * (G : ℝ)) * y (j + 1) := by
      intro r hr
      have hrle : r ≤ m - 1 := by have := Finset.mem_range.mp hr; omega
      have hax : a ≤ z0 + (r : ℝ) / (N : ℝ) := by
        have : (0 : ℝ) ≤ (r : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
        linarith
      have hxb : z0 + (r : ℝ) / (N : ℝ) ≤ b := by
        have hrr : (r : ℝ) / (N : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hrle) (le_of_lt hNpos)
        linarith
      exact cell_c2_pos_bound hG hL2_nn hwidth hf hf' hL2 hax hxb
    calc (1 / (N : ℝ)) * ∑ r ∈ Finset.range m, max (f (z0 + (r : ℝ) / (N : ℝ))) 0
        ≤ (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
            (((b - (z0 + (r : ℝ) / (N : ℝ))) * (G : ℝ)) * y j +
             (((z0 + (r : ℝ) / (N : ℝ)) - a) * (G : ℝ)) * y (j + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (one_div_nonneg.mpr (le_of_lt hNpos))
      _ ≤ (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) * (y j + y (j + 1)) :=
          ap_linear_cell_sum hN hG hwidth (le_max_right _ _) (le_max_right _ _) hm_pos hz0_lo hz0_hi hz1_lo hz1_hi
  calc (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
        max (f ((k : ℝ) / (N : ℝ))) 0
      ≤ (1 / (N : ℝ)) * ∑ s ∈ Finset.range (4 * N), max (f (-2 + (s : ℝ) / (N : ℝ))) 0 :=
        mul_le_mul_of_nonneg_left h_embed (one_div_nonneg.mpr (le_of_lt hNpos))
    _ = ∑ j ∈ Finset.range (4 * G),
          (1 / (N : ℝ)) * ∑ s ∈ (Finset.range (4 * N)).filter (fun s => s * G / N = j),
            max (f (-2 + (s : ℝ) / (N : ℝ))) 0 := by rw [hfiber, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (4 * G),
          (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) * (y j + y (j + 1)) :=
        Finset.sum_le_sum hcell
    _ = (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) *
          ∑ j ∈ Finset.range (4 * G), (y j + y (j + 1)) := by rw [← Finset.mul_sum]
    _ = (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) *
          ∑ j ∈ Finset.range (4 * G + 1), (if j = 0 ∨ j = 4 * G then (1 : ℝ) else 2) * y j := by
        rw [sum_pair_eq_trap (4 * G) (by omega) y]


end Erdos36
