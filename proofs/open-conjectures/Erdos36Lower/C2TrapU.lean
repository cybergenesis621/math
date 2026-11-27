module

public import Erdos36Lower.C2TrapX
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

lemma discrete_sum_pos_le_trap_u {f f' f'' : ℝ → ℝ} {L2 : ℝ} {N G : ℕ}
    (hG : 0 < G) (hNG : 2 * G ≤ N) (hL2_nn : 0 ≤ L2)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hL2 : ∀ t, -L2 ≤ f'' t) :
    (1 / (N : ℝ)) * ∑ t : Fin (2 * N), max (f (uCoord N t)) 0 ≤
    (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) *
      ∑ j ∈ Finset.range (2 * G + 1),
        (if j = 0 ∨ j = 2 * G then (1 : ℝ) else 2) *
          max (f (((j : ℝ) - (G : ℝ)) / (G : ℝ)) + L2 / (8 * (G : ℝ) ^ 2)) 0 := by
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hGne : (G : ℝ) ≠ 0 := ne_of_gt hGpos
  have hfin : ∑ t : Fin (2 * N), max (f (uCoord N t)) 0 =
      ∑ t ∈ Finset.range (2 * N), max (f (-1 + (2 * (t : ℝ) + 1) / (2 * (N : ℝ)))) 0 := by
    unfold uCoord
    rw [Fin.sum_univ_eq_sum_range (fun t => max (f (((t : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ))) 0)]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 2; field_simp; ring
  have hmaps : ∀ t ∈ Finset.range (2 * N), (2 * t + 1) * G / (2 * N) ∈ Finset.range (2 * G) := by
    intro t ht
    have htlt : t < 2 * N := Finset.mem_range.mp ht
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by omega)]
    have : 2 * t + 1 < 4 * N := by omega
    have h1 : (2 * t + 1) * G < (4 * N) * G := Nat.mul_lt_mul_of_pos_right this hG
    have h2 : (4 * N) * G = (2 * G) * (2 * N) := by ring
    omega
  have hfiber : ∑ t ∈ Finset.range (2 * N), max (f (-1 + (2 * (t : ℝ) + 1) / (2 * (N : ℝ)))) 0 =
      ∑ j ∈ Finset.range (2 * G),
        ∑ t ∈ (Finset.range (2 * N)).filter (fun t => (2 * t + 1) * G / (2 * N) = j),
          max (f (-1 + (2 * (t : ℝ) + 1) / (2 * (N : ℝ)))) 0 :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  set y : ℕ → ℝ := fun j => max (f (((j : ℝ) - (G : ℝ)) / (G : ℝ)) + L2 / (8 * (G : ℝ) ^ 2)) 0
  have hcell : ∀ j ∈ Finset.range (2 * G),
      (1 / (N : ℝ)) * ∑ t ∈ (Finset.range (2 * N)).filter (fun t => (2 * t + 1) * G / (2 * N) = j),
        max (f (-1 + (2 * (t : ℝ) + 1) / (2 * (N : ℝ)))) 0 ≤
      (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) * (y j + y (j + 1)) := by
    intro j hj
    have hjlt : j < 2 * G := Finset.mem_range.mp hj
    set t0 : ℕ := (2 * j * N + G - 1) / (2 * G)
    set t1 : ℕ := (2 * (j + 1) * N - G - 1) / (2 * G)
    have h2Gpos : 0 < 2 * G := by omega
    have h2Npos : 0 < 2 * N := by omega
    have hpos1 : G + 1 ≤ 2 * (j + 1) * N := by
      have : 2 * G ≤ 2 * (j + 1) * N := by
        have h1 : 1 ≤ j + 1 := Nat.succ_pos j
        have h2 : 2 * N ≤ 2 * (j + 1) * N := by
          rw [show 2 * (j + 1) * N = (j + 1) * (2 * N) by ring]
          exact Nat.le_mul_of_pos_left (2 * N) h1
        omega
      omega
    have ht0_ge : 2 * j * N ≤ (2 * t0 + 1) * G := by
      dsimp only [t0]
      have hdm := Nat.div_add_mod (2 * j * N + G - 1) (2 * G)
      have hmlt := Nat.mod_lt (2 * j * N + G - 1) h2Gpos
      have heq : (2 * ((2 * j * N + G - 1) / (2 * G)) + 1) * G =
          2 * G * ((2 * j * N + G - 1) / (2 * G)) + G := by ring
      omega
    have ht0_lt : 2 * G * t0 ≤ 2 * j * N + G - 1 := by
      dsimp only [t0]
      have hdm := Nat.div_add_mod (2 * j * N + G - 1) (2 * G)
      omega
    have ht1_le : (2 * t1 + 1) * G ≤ 2 * (j + 1) * N - 1 := by
      dsimp only [t1]
      have hdm := Nat.div_add_mod (2 * (j + 1) * N - G - 1) (2 * G)
      have heq : (2 * ((2 * (j + 1) * N - G - 1) / (2 * G)) + 1) * G =
          2 * G * ((2 * (j + 1) * N - G - 1) / (2 * G)) + G := by ring
      omega
    have ht1_ge : 2 * (j + 1) * N ≤ (2 * (t1 + 1) + 1) * G := by
      dsimp only [t1]
      have hdm := Nat.div_add_mod (2 * (j + 1) * N - G - 1) (2 * G)
      have hmlt := Nat.mod_lt (2 * (j + 1) * N - G - 1) h2Gpos
      have heq : (2 * ((2 * (j + 1) * N - G - 1) / (2 * G) + 1) + 1) * G =
          2 * G * ((2 * (j + 1) * N - G - 1) / (2 * G)) + 3 * G := by ring
      omega
    have ht01 : t0 ≤ t1 := by
      have h1 : 2 * G * t0 < 2 * G * (t1 + 1) := by
        have hstep : (2 * (t1 + 1) + 1) * G = 2 * G * (t1 + 1) + G := by ring
        have hjn : 2 * (j + 1) * N = 2 * j * N + 2 * N := by ring
        omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h1)
    have ht1_lt2N : t1 < 2 * N := by
      have h1 : (2 * t1 + 1) * G < (4 * N) * G := by
        have h2 : (j + 1) * (2 * N) ≤ (2 * G) * (2 * N) := Nat.mul_le_mul_right (2 * N) hjlt
        have hc1 : 2 * (j + 1) * N = (j + 1) * (2 * N) := by ring
        have hc2 : (2 * G) * (2 * N) = (4 * N) * G := by ring
        omega
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      omega
    set m : ℕ := t1 - t0 + 1
    have hm_pos : 0 < m := by omega
    have hfilt_eq : ∑ t ∈ (Finset.range (2 * N)).filter (fun t => (2 * t + 1) * G / (2 * N) = j),
        max (f (-1 + (2 * (t : ℝ) + 1) / (2 * (N : ℝ)))) 0 =
        ∑ r ∈ Finset.range m,
          max (f (-1 + (2 * (t0 : ℝ) + 1) / (2 * (N : ℝ)) + (r : ℝ) / (N : ℝ))) 0 := by
      refine Finset.sum_bij (fun t _ => t - t0) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
        have hdm := Nat.div_add_mod ((2 * t + 1) * G) (2 * N)
        have hmlt := Nat.mod_lt ((2 * t + 1) * G) h2Npos
        rw [ht.2] at hdm
        have hlo : 2 * j * N ≤ (2 * t + 1) * G := by
          have : 2 * N * j = 2 * j * N := by ring
          omega
        have hhi : (2 * t + 1) * G < 2 * (j + 1) * N := by
          have : 2 * N * j + 2 * N = 2 * (j + 1) * N := by ring
          omega
        have ht_ge : t0 ≤ t := by
          by_contra hlt; push Not at hlt
          have h1 : 2 * G * (t + 1) ≤ 2 * G * t0 := Nat.mul_le_mul_left (2 * G) hlt
          have h2 : 2 * G * (t + 1) = (2 * t + 1) * G + G := by ring
          omega
        have ht_le : t ≤ t1 := by
          by_contra hgt; push Not at hgt
          have h1 : (2 * (t1 + 1) + 1) * G ≤ (2 * t + 1) * G :=
            Nat.mul_le_mul_right G (by omega)
          omega
        omega
      · intro a ha b hb heq
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb
        have hda := Nat.div_add_mod ((2 * a + 1) * G) (2 * N); rw [ha.2] at hda
        have hdb := Nat.div_add_mod ((2 * b + 1) * G) (2 * N); rw [hb.2] at hdb
        have hcomm : 2 * N * j = 2 * j * N := by ring
        have ha_ge : t0 ≤ a := by
          by_contra hlt; push Not at hlt
          have h1 : 2 * G * (a + 1) ≤ 2 * G * t0 := Nat.mul_le_mul_left (2 * G) hlt
          have h2 : 2 * G * (a + 1) = (2 * a + 1) * G + G := by ring
          omega
        have hb_ge : t0 ≤ b := by
          by_contra hlt; push Not at hlt
          have h1 : 2 * G * (b + 1) ≤ 2 * G * t0 := Nat.mul_le_mul_left (2 * G) hlt
          have h2 : 2 * G * (b + 1) = (2 * b + 1) * G + G := by ring
          omega
        omega
      · intro r hr
        have hrlt : r < m := Finset.mem_range.mp hr
        refine ⟨t0 + r, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hlo : j * (2 * N) ≤ (2 * (t0 + r) + 1) * G := by
          have h1 : (2 * t0 + 1) * G ≤ (2 * (t0 + r) + 1) * G := Nat.mul_le_mul_right G (by omega)
          have h2 : j * (2 * N) = 2 * j * N := by ring
          omega
        have hhi : (2 * (t0 + r) + 1) * G < (j + 1) * (2 * N) := by
          have h1 : (2 * (t0 + r) + 1) * G ≤ (2 * t1 + 1) * G := Nat.mul_le_mul_right G (by omega)
          have h2 : (j + 1) * (2 * N) = 2 * (j + 1) * N := by ring
          omega
        exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h2Npos).mpr hhi))
          ((Nat.le_div_iff_mul_le h2Npos).mpr hlo)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        have hda := Nat.div_add_mod ((2 * t + 1) * G) (2 * N); rw [ht.2] at hda
        have hcomm : 2 * N * j = 2 * j * N := by ring
        have ht_ge : t0 ≤ t := by
          by_contra hlt; push Not at hlt
          have h1 : 2 * G * (t + 1) ≤ 2 * G * t0 := Nat.mul_le_mul_left (2 * G) hlt
          have h2 : 2 * G * (t + 1) = (2 * t + 1) * G + G := by ring
          omega
        congr 2
        have hcast : ((t - t0 : ℕ) : ℝ) = (t : ℝ) - (t0 : ℝ) := Nat.cast_sub ht_ge
        rw [hcast]; field_simp; ring
    rw [hfilt_eq]
    set a : ℝ := ((j : ℝ) - (G : ℝ)) / (G : ℝ)
    set b : ℝ := (((j + 1 : ℕ) : ℝ) - (G : ℝ)) / (G : ℝ)
    set z0 : ℝ := -1 + (2 * (t0 : ℝ) + 1) / (2 * (N : ℝ))
    have hwidth : b - a = 1 / (G : ℝ) := by dsimp only [a, b]; push_cast; field_simp; ring
    have hz0_lo : a ≤ z0 := by
      dsimp only [a, z0]
      have hr : 2 * (j : ℝ) * (N : ℝ) ≤ (2 * (t0 : ℝ) + 1) * (G : ℝ) := by exact_mod_cast ht0_ge
      rw [show ((j : ℝ) - (G : ℝ)) / (G : ℝ) = -1 + (j : ℝ) / (G : ℝ) by field_simp; ring]
      have : (j : ℝ) / (G : ℝ) ≤ (2 * (t0 : ℝ) + 1) / (2 * (N : ℝ)) := by
        rw [div_le_div_iff₀ hGpos (by linarith)]; linarith
      linarith
    have hz0_hi : z0 ≤ a + 1 / (N : ℝ) := by
      dsimp only [a, z0]
      have hr : 2 * (G : ℝ) * (t0 : ℝ) ≤ 2 * (j : ℝ) * (N : ℝ) + (G : ℝ) := by
        exact_mod_cast (ht0_lt.trans (Nat.sub_le _ _))
      rw [show ((j : ℝ) - (G : ℝ)) / (G : ℝ) = -1 + (j : ℝ) / (G : ℝ) by field_simp; ring]
      have : (2 * (t0 : ℝ) + 1) / (2 * (N : ℝ)) ≤ (j : ℝ) / (G : ℝ) + 1 / (N : ℝ) := by
        rw [show (j : ℝ) / (G : ℝ) + 1 / (N : ℝ) = (2 * (j : ℝ) * (N : ℝ) + 2 * (G : ℝ)) / (2 * (G : ℝ) * (N : ℝ)) by field_simp]
        rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
        nlinarith
      linarith
    have hz1_eq : z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ) = -1 + (2 * (t1 : ℝ) + 1) / (2 * (N : ℝ)) := by
      dsimp only [z0]
      have h1 : m - 1 = t1 - t0 := by omega
      rw [h1, Nat.cast_sub ht01]; field_simp; ring
    have hz1_lo : b - 1 / (N : ℝ) ≤ z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [hz1_eq]; dsimp only [b]
      have hr : 2 * ((j + 1 : ℕ) : ℝ) * (N : ℝ) ≤ (2 * ((t1 + 1 : ℕ) : ℝ) + 1) * (G : ℝ) := by
        exact_mod_cast ht1_ge
      push_cast at hr ⊢
      rw [show (((j : ℝ) + 1) - (G : ℝ)) / (G : ℝ) = -1 + ((j : ℝ) + 1) / (G : ℝ) by field_simp; ring]
      have : ((j : ℝ) + 1) / (G : ℝ) - 1 / (N : ℝ) ≤ (2 * (t1 : ℝ) + 1) / (2 * (N : ℝ)) := by
        rw [show ((j : ℝ) + 1) / (G : ℝ) - 1 / (N : ℝ) = (2 * ((j : ℝ) + 1) * (N : ℝ) - 2 * (G : ℝ)) / (2 * (G : ℝ) * (N : ℝ)) by field_simp]
        rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      linarith
    have hz1_hi : z0 + ((m - 1 : ℕ) : ℝ) / (N : ℝ) ≤ b := by
      rw [hz1_eq]; dsimp only [b]
      have hr : (2 * (t1 : ℝ) + 1) * (G : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) * (N : ℝ) := by
        exact_mod_cast (ht1_le.trans (Nat.sub_le _ _))
      push_cast at hr ⊢
      rw [show (((j : ℝ) + 1) - (G : ℝ)) / (G : ℝ) = -1 + ((j : ℝ) + 1) / (G : ℝ) by field_simp; ring]
      have : (2 * (t1 : ℝ) + 1) / (2 * (N : ℝ)) ≤ ((j : ℝ) + 1) / (G : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hGpos]; linarith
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
  rw [hfin, hfiber, Finset.mul_sum]
  calc ∑ j ∈ Finset.range (2 * G),
        (1 / (N : ℝ)) * ∑ t ∈ (Finset.range (2 * N)).filter (fun t => (2 * t + 1) * G / (2 * N) = j),
          max (f (-1 + (2 * (t : ℝ) + 1) / (2 * (N : ℝ)))) 0
      ≤ ∑ j ∈ Finset.range (2 * G),
          (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) * (y j + y (j + 1)) :=
        Finset.sum_le_sum hcell
    _ = (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) *
          ∑ j ∈ Finset.range (2 * G), (y j + y (j + 1)) := by rw [← Finset.mul_sum]
    _ = (1 + (G : ℝ) / (N : ℝ)) ^ 2 * (1 / (2 * (G : ℝ))) *
          ∑ j ∈ Finset.range (2 * G + 1), (if j = 0 ∨ j = 2 * G then (1 : ℝ) else 2) * y j := by
        rw [sum_pair_eq_trap (2 * G) (by omega) y]


end Erdos36
