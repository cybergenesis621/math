module

public import Erdos36Lower.Trig
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ :=
  ((A.product B).filter <| fun (a, b) => a - b = k).card

noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

noncomputable def MinOverlapQuotient (N : ℕ) : ℝ := (M N : ℝ) / N


/-! ## Section 2: Exact Finite-N Partition Identities & Symmetry Reduction -/

def Balanced (N : ℕ) (A B : Finset ℤ) : Prop :=
  Disjoint A B ∧ A ∪ B = Finset.Icc (1 : ℤ) (2 * N) ∧ A.card = B.card

noncomputable def aInd (A : Finset ℤ) {N : ℕ} (t : Fin (2 * N)) : ℝ :=
  if ((t.val : ℤ) + 1) ∈ A then 1 else 0

noncomputable def uCoord (N : ℕ) (t : Fin (2 * N)) : ℝ :=
  ((t.val : ℝ) + (1 : ℝ) / 2 - (N : ℝ)) / (N : ℝ)

def Mk (A B : Finset ℤ) (k : ℤ) : ℕ := Overlap A B (-k)

noncomputable def omegaR (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi / 2

noncomputable def zOf (N : ℕ) (A : Finset ℤ) : ℝ :=
  (∑ t : Fin (2 * N), aInd A t * uCoord N t) / (N : ℝ)

noncomputable def cOf (N : ℕ) (A : Finset ℤ) (k : ℕ) : ℝ :=
  (∑ t : Fin (2 * N), aInd A t * Real.cos (omegaR k * uCoord N t)) / (2 * (N : ℝ))

noncomputable def sOf (N : ℕ) (A : Finset ℤ) (k : ℕ) : ℝ :=
  (∑ t : Fin (2 * N), aInd A t * Real.sin (omegaR k * uCoord N t)) / (2 * (N : ℝ))

noncomputable def InOf (N : ℕ) (k : ℕ) : ℝ :=
  (∑ t : Fin (2 * N), Real.cos (omegaR k * uCoord N t)) / (N : ℝ)

lemma balanced_cards {N : ℕ} {A B : Finset ℤ} (h : Balanced N A B) :
    A.card = N ∧ B.card = N ∧ A ⊆ Finset.Icc (1 : ℤ) (2 * N) ∧ B ⊆ Finset.Icc (1 : ℤ) (2 * N) ∧
    ∀ x ∈ Finset.Icc (1 : ℤ) (2 * N), (x ∈ B ↔ x ∉ A) := by
  obtain ⟨hd, hu, hsc⟩ := h
  have hsum : A.card + B.card = 2 * N := by
    rw [← Finset.card_union_of_disjoint hd, hu, Int.card_Icc]; omega
  refine ⟨by omega, by omega, hu ▸ Finset.subset_union_left, hu ▸ Finset.subset_union_right, ?_⟩
  intro x hx
  rw [← hu, Finset.mem_union] at hx
  constructor
  · intro hxB hxA; exact Finset.disjoint_left.mp hd hxA hxB
  · intro hxNA; exact hx.resolve_left hxNA

lemma sum_aInd {N : ℕ} {A B : Finset ℤ} (h : Balanced N A B) :
    ∑ t : Fin (2 * N), aInd A t = (N : ℝ) := by
  obtain ⟨hAc, _, hAsub, _, _⟩ := balanced_cards h
  have hbij : (Finset.univ.filter (fun t : Fin (2 * N) => ((t.val : ℤ) + 1) ∈ A)).card = A.card := by
    refine Finset.card_bij (fun t _ => (t.val : ℤ) + 1) ?_ ?_ ?_
    · intro t ht; exact (Finset.mem_filter.mp ht).2
    · intro t₁ _ t₂ _ heq; exact Fin.ext (by omega)
    · intro z hz
      have hzI := hAsub hz; simp only [Finset.mem_Icc] at hzI
      refine ⟨⟨(z - 1).toNat, by omega⟩, ?_, by simp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      convert hz using 1; omega
  unfold aInd
  rw [Finset.sum_boole, hbij, hAc]

def finRevEquiv (n : ℕ) : Fin n ≃ Fin n :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

lemma uCoord_rev (N : ℕ) (t : Fin (2 * N)) :
    uCoord N (Fin.rev t) = -uCoord N t := by
  unfold uCoord
  have hrev : (Fin.rev t).val = 2 * N - (t.val + 1) := Fin.val_rev t
  have hle : t.val + 1 ≤ 2 * N := t.isLt
  have hcast : ((Fin.rev t).val : ℝ) = 2 * (N : ℝ) - ((t.val : ℝ) + 1) := by
    rw [hrev, Nat.cast_sub hle]; push_cast; ring
  rw [hcast]; ring

lemma sum_uCoord (N : ℕ) : ∑ t : Fin (2 * N), uCoord N t = 0 := by
  have h : ∑ t : Fin (2 * N), uCoord N t = ∑ t : Fin (2 * N), uCoord N (Fin.rev t) :=
    (Equiv.sum_comp (finRevEquiv (2 * N)) (fun t => uCoord N t)).symm
  simp_rw [uCoord_rev, Finset.sum_neg_distrib] at h
  linarith

private lemma sum_odd_sq : ∀ N : ℕ, ∑ j ∈ Finset.range N, ((2 * (j : ℝ) + 1) ^ 2) =
    (N : ℝ) * (4 * (N : ℝ) ^ 2 - 1) / 3 := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_uCoord_sq (N : ℕ) (hN : 0 < N) :
    ∑ t : Fin (2 * N), (uCoord N t) ^ 2 = 2 * (N : ℝ) / 3 - 1 / (6 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hsplit : ∑ t : Fin (2 * N), (uCoord N t) ^ 2 =
      2 * (∑ j ∈ Finset.range N, ((2 * (j : ℝ) + 1) / (2 * (N : ℝ))) ^ 2) := by
    have hfin : ∑ t : Fin (2 * N), (uCoord N t) ^ 2 =
        ∑ k ∈ Finset.range (2 * N), (((k : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ)) ^ 2 := by
      unfold uCoord
      exact Fin.sum_univ_eq_sum_range (fun k => (((k : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ)) ^ 2) (2 * N)
    rw [hfin, show 2 * N = N + N by omega, Finset.sum_range_add]
    have h1 : ∑ j ∈ Finset.range N, (((j : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ)) ^ 2 =
        ∑ j ∈ Finset.range N, ((2 * (j : ℝ) + 1) / (2 * (N : ℝ))) ^ 2 := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < N := Finset.mem_range.mp hj
      have hc : ((N - 1 - j : ℕ) : ℝ) = (N : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]; ring
    have h2 : ∑ j ∈ Finset.range N, ((((N + j : ℕ) : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ)) ^ 2 =
        ∑ j ∈ Finset.range N, ((2 * (j : ℝ) + 1) / (2 * (N : ℝ))) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [h1, h2]; ring
  rw [hsplit]
  have hpull : ∑ j ∈ Finset.range N, ((2 * (j : ℝ) + 1) / (2 * (N : ℝ))) ^ 2 =
      (∑ j ∈ Finset.range N, (2 * (j : ℝ) + 1) ^ 2) / (4 * (N : ℝ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp; ring
  rw [hpull, sum_odd_sq N]; field_simp; ring

lemma sum_sin_uCoord (N : ℕ) (ω : ℝ) :
    ∑ t : Fin (2 * N), Real.sin (ω * uCoord N t) = 0 := by
  have h : ∑ t : Fin (2 * N), Real.sin (ω * uCoord N t) =
      ∑ t : Fin (2 * N), Real.sin (ω * uCoord N (Fin.rev t)) :=
    (Equiv.sum_comp (finRevEquiv (2 * N)) (fun t => Real.sin (ω * uCoord N t))).symm
  simp_rw [uCoord_rev, mul_neg, Real.sin_neg, Finset.sum_neg_distrib] at h
  linarith

private lemma sum_cos_uCoord_mul_sin (N : ℕ) (hN : 0 < N) (ω : ℝ) :
    Real.sin (ω / (2 * (N : ℝ))) * (∑ t : Fin (2 * N), Real.cos (ω * uCoord N t)) = Real.sin ω := by
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  unfold uCoord
  rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => Real.sin (ω / (2 * (N : ℝ))) *
    Real.cos (ω * (((k : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ)))) (2 * N)]
  have hstep : ∀ k : ℕ,
      2 * (Real.sin (ω / (2 * (N : ℝ))) * Real.cos (ω * (((k : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ)))) =
        Real.sin (ω * (((k + 1 : ℕ) : ℝ) - (N : ℝ)) / (N : ℝ)) -
        Real.sin (ω * ((k : ℝ) - (N : ℝ)) / (N : ℝ)) := by
    intro k
    have h1 : ω * (((k + 1 : ℕ) : ℝ) - (N : ℝ)) / (N : ℝ) =
        ω * (((k : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ)) + ω / (2 * (N : ℝ)) := by
      push_cast; field_simp; ring
    have h2 : ω * ((k : ℝ) - (N : ℝ)) / (N : ℝ) =
        ω * (((k : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ)) - ω / (2 * (N : ℝ)) := by
      field_simp; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have h2sum : 2 * (∑ k ∈ Finset.range (2 * N), Real.sin (ω / (2 * (N : ℝ))) *
      Real.cos (ω * (((k : ℝ) + 1 / 2 - (N : ℝ)) / (N : ℝ)))) = 2 * Real.sin ω := by
    rw [Finset.mul_sum]
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun k => Real.sin (ω * ((k : ℝ) - (N : ℝ)) / (N : ℝ))) (2 * N)]
    have ha : ω * (((2 * N : ℕ) : ℝ) - (N : ℝ)) / (N : ℝ) = ω := by push_cast; field_simp; ring
    have hb : ω * (((0 : ℕ) : ℝ) - (N : ℝ)) / (N : ℝ) = -ω := by push_cast; field_simp; ring
    rw [ha, hb, Real.sin_neg]; ring
  linarith

lemma InOf_even_eq_zero (N k : ℕ) (hN : 12 ≤ N) (hk : k < 12) (hodd : k % 2 = 1) :
    InOf N k = 0 := by
  have hNpos : 0 < N := by omega
  have hmul := sum_cos_uCoord_mul_sin N hNpos (omegaR k)
  have hsin_eq : Real.sin (omegaR k) = 0 := by
    have hm : k + 1 = 2 * ((k + 1) / 2) := by omega
    have hw : omegaR k = (((k + 1) / 2 : ℕ) : ℝ) * Real.pi := by
      unfold omegaR
      conv_lhs => rw [hm]
      push_cast; ring
    rw [hw, Real.sin_nat_mul_pi]
  rw [hsin_eq] at hmul
  have hθ_pos : 0 < omegaR k / (2 * (N : ℝ)) := by
    unfold omegaR
    have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < Real.pi := Real.pi_pos
    have h3 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    exact div_pos (div_pos (mul_pos h1 h2) (by norm_num)) (mul_pos (by norm_num) h3)
  have hθ_lt_pi : omegaR k / (2 * (N : ℝ)) < Real.pi := by
    unfold omegaR
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast (show k + 1 ≤ 12 by omega)
    have h2 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h3 : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [div_lt_iff₀ (by linarith only [h2])]
    nlinarith only [h1, h2, h3]
  have hsin_ne : Real.sin (omegaR k / (2 * (N : ℝ))) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi)
  have hsum0 : ∑ t : Fin (2 * N), Real.cos (omegaR k * uCoord N t) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hsin_ne
  unfold InOf; rw [hsum0, zero_div]

lemma InOf_odd_approx (N k : ℕ) (hN : 12 ≤ N) (hk : k < 12) (heven : k % 2 = 0) :
    |InOf N k - IinfR k| ≤ 12 / ((N : ℝ) ^ 2) := by
  have hNpos : 0 < N := by omega
  have hNr : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hmul := sum_cos_uCoord_mul_sin N hNpos (omegaR k)
  set θ := omegaR k / (2 * (N : ℝ))
  have hm_pos : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
  have hm_le : ((k + 1 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast (show k + 1 ≤ 12 by omega)
  have hθ_pos : 0 < θ := by
    unfold θ omegaR
    exact div_pos (div_pos (mul_pos (by linarith only [hm_pos]) (by linarith only [hpi_lo])) (by norm_num)) (by linarith only [hNr])
  have hθ_le1 : θ ≤ 1 := by
    unfold θ omegaR
    rw [div_le_iff₀ (by linarith only [hNr])]
    nlinarith only [hm_le, hNr, hpi_hi, hpi_lo]
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le (le_of_lt hθ_pos)
  have hsin_ge : θ - θ ^ 3 / 6 ≤ Real.sin θ := sub_cube_div_six_le_sin (le_of_lt hθ_pos)
  have hθ3_le : θ ^ 3 ≤ θ := by nlinarith only [hθ_pos, hθ_le1, sq_nonneg θ]
  have hsin_pos : 0 < Real.sin θ := by linarith only [hθ_pos, hsin_ge, hθ3_le]
  have hsin_w : Real.sin (omegaR k) = if (k / 2) % 2 = 0 then (1 : ℝ) else (-1 : ℝ) := by
    have hk_eq : k = 2 * (k / 2) := by omega
    have hw : omegaR k = ((k / 2 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      unfold omegaR
      conv_lhs => rw [hk_eq]
      push_cast; ring
    rw [hw, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    by_cases hp : (k / 2) % 2 = 0
    · rw [if_pos hp]; exact (Nat.even_iff.mpr hp).neg_one_pow
    · rw [if_neg hp]; exact (Nat.odd_iff.mpr (by omega)).neg_one_pow
  set sgn : ℝ := if (k / 2) % 2 = 0 then (1 : ℝ) else (-1 : ℝ)
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hIn_eq : InOf N k = sgn / ((N : ℝ) * Real.sin θ) := by
    unfold InOf
    have h1 : ∑ t : Fin (2 * N), Real.cos (omegaR k * uCoord N t) = sgn / Real.sin θ := by
      rw [eq_div_iff (ne_of_gt hsin_pos), mul_comm]; rw [← hsin_w]; exact hmul
    rw [h1, div_div, mul_comm]
  have hIinf_eq : IinfR k = sgn / ((N : ℝ) * θ) := by
    unfold IinfR
    rw [if_pos heven]
    have hnum : (if (k / 2) % 2 = 0 then (4 : ℝ) else -4) = 4 * sgn := by
      dsimp only [sgn]; split_ifs <;> norm_num
    rw [hnum]
    unfold θ omegaR
    have hpi_ne : Real.pi ≠ 0 := by linarith only [hpi_lo]
    have hm_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by linarith only [hm_pos]
    have hN_ne : (N : ℝ) ≠ 0 := by linarith only [hNr]
    field_simp; ring
  have hdiff : InOf N k - IinfR k = sgn * (θ - Real.sin θ) / ((N : ℝ) * Real.sin θ * θ) := by
    rw [hIn_eq, hIinf_eq]
    have hN_ne : (N : ℝ) ≠ 0 := by linarith only [hNr]
    have hs_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
    have ht_ne : θ ≠ 0 := ne_of_gt hθ_pos
    field_simp
  rw [hdiff, abs_div, abs_mul, hsgn_abs, one_mul,
      abs_of_nonneg (by linarith only [hsin_le]),
      abs_of_pos (mul_pos (mul_pos (by linarith only [hNr]) hsin_pos) hθ_pos),
      div_le_iff₀ (mul_pos (mul_pos (by linarith only [hNr]) hsin_pos) hθ_pos)]
  have h56 : (5 : ℝ) / 6 * θ ≤ Real.sin θ := by linarith only [hsin_ge, hθ3_le]
  have hθ_ub : θ ≤ 12 * Real.pi / (4 * (N : ℝ)) := by
    unfold θ omegaR
    rw [div_div, div_le_div_iff₀ (by linarith only [hNr]) (by linarith only [hNr])]
    have h1 : ((k + 1 : ℕ) : ℝ) * Real.pi ≤ 12 * Real.pi :=
      mul_le_mul_of_nonneg_right hm_le (by linarith only [hpi_lo])
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hNr] : (0 : ℝ) ≤ 4 * (N : ℝ))
    linarith only [h2]
  have hnum_le : θ - Real.sin θ ≤ θ ^ 3 / 6 := by linarith only [hsin_ge]
  have hstep1 : θ ^ 3 / 6 ≤ (1 / 5) * (θ * Real.sin θ * θ) := by
    have h1 : θ ^ 2 * ((5 : ℝ) / 6 * θ) ≤ θ ^ 2 * Real.sin θ := mul_le_mul_of_nonneg_left h56 (sq_nonneg θ)
    linarith only [h1]
  have hstep2 : (1 / 5) * θ ≤ 12 / (N : ℝ) := by
    have h1 : 12 * Real.pi / (4 * (N : ℝ)) ≤ 12 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by linarith only [hNr]) (by linarith only [hNr])]
      nlinarith only [hpi_hi, hNr]
    linarith only [hθ_ub, h1, hθ_pos]
  have hstep3 : (1 / 5) * (θ * Real.sin θ * θ) ≤ (12 / (N : ℝ) ^ 2) * ((N : ℝ) * Real.sin θ * θ) := by
    have hN_ne : (N : ℝ) ≠ 0 := by linarith only [hNr]
    have heq : (12 / (N : ℝ) ^ 2) * ((N : ℝ) * Real.sin θ * θ) = (12 / (N : ℝ)) * (Real.sin θ * θ) := by
      field_simp
    rw [heq]
    have hpos_st : 0 ≤ Real.sin θ * θ := mul_nonneg (le_of_lt hsin_pos) (le_of_lt hθ_pos)
    have hmul' := mul_le_mul_of_nonneg_right hstep2 hpos_st
    linarith only [hmul']
  linarith only [hnum_le, hstep1, hstep3]

lemma sum_Mk_eq {N : ℕ} {A B : Finset ℤ} (h : Balanced N A B) (φ : ℝ → ℝ) :
    ∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1), (Mk A B k : ℝ) * φ ((k : ℝ) / (N : ℝ)) =
      ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
        aInd A s * (1 - aInd A t) * φ (uCoord N t - uCoord N s) := by
  classical
  obtain ⟨_, _, hAsub, hBsub, hBiff⟩ := balanced_cards h
  have h_on_prod :
      ∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
        (Mk A B k : ℝ) * φ ((k : ℝ) / (N : ℝ)) =
      ∑ p ∈ A ×ˢ B, φ (((p.2 - p.1 : ℤ) : ℝ) / (N : ℝ)) := by
    have hmaps : ∀ p ∈ A ×ˢ B, p.2 - p.1 ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1) := by
      rintro ⟨a, b⟩ hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      have haI := hAsub ha; have hbI := hBsub hb
      simp only [Finset.mem_Icc] at haI hbI ⊢; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcongr : ∑ p ∈ (A ×ˢ B).filter (fun p => p.2 - p.1 = k), φ (((p.2 - p.1 : ℤ) : ℝ) / (N : ℝ)) =
        ∑ _p ∈ (A ×ˢ B).filter (fun p => p.2 - p.1 = k), φ ((k : ℝ) / (N : ℝ)) :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    unfold Mk Overlap
    rw [Finset.product_eq_sprod]
    exact_mod_cast congrArg Finset.card (by ext ⟨a, b⟩; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega)
  rw [h_on_prod]
  have hdouble :
      ∑ s : Fin (2 * N), ∑ t : Fin (2 * N),
        aInd A s * (1 - aInd A t) * φ (uCoord N t - uCoord N s) =
      ∑ q ∈ (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N))).filter
        (fun q => ((q.1.val : ℤ) + 1) ∈ A ∧ ((q.2.val : ℤ) + 1) ∈ B),
        φ (uCoord N q.2 - uCoord N q.1) := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1I : (q.1.val : ℤ) + 1 ∈ Finset.Icc (1 : ℤ) (2 * N) := by simp; omega
    have h2I : (q.2.val : ℤ) + 1 ∈ Finset.Icc (1 : ℤ) (2 * N) := by simp; omega
    have h2B := hBiff _ h2I
    unfold aInd
    by_cases ha : ((q.1.val : ℤ) + 1) ∈ A <;> by_cases hb : ((q.2.val : ℤ) + 1) ∈ A
    · simp [ha, hb, h2B.not.mpr (not_not.mpr hb)]
    · simp [ha, hb, h2B.mpr hb]
    · simp [ha, hb]
    · simp [ha, hb]
  rw [hdouble]
  refine Finset.sum_bij (fun p hp => (⟨(p.1 - 1).toNat, ?_⟩, ⟨(p.2 - 1).toNat, ?_⟩)) ?_ ?_ ?_ ?_
  · have haI := hAsub (Finset.mem_product.mp hp).1; simp at haI; omega
  · have hbI := hBsub (Finset.mem_product.mp hp).2; simp at hbI; omega
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have haI := hAsub ha; have hbI := hBsub hb; simp at haI hbI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by convert ha using 1; omega, by convert hb using 1; omega⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    have ha₁ := hAsub (Finset.mem_product.mp hp₁).1; have hb₁ := hBsub (Finset.mem_product.mp hp₁).2
    have ha₂ := hAsub (Finset.mem_product.mp hp₂).1; have hb₂ := hBsub (Finset.mem_product.mp hp₂).2
    simp at ha₁ hb₁ ha₂ hb₂
    have h1 : (a₁ - 1).toNat = (a₂ - 1).toNat := congrArg (fun q => q.1.val) heq
    have h2 : (b₁ - 1).toNat = (b₂ - 1).toNat := congrArg (fun q => q.2.val) heq
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨s, t⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨((s.val : ℤ) + 1, (t.val : ℤ) + 1), Finset.mem_product.mpr hq, ?_⟩
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  · rintro ⟨a, b⟩ hp
    have haI := hAsub (Finset.mem_product.mp hp).1; have hbI := hBsub (Finset.mem_product.mp hp).2
    simp at haI hbI
    congr 1
    unfold uCoord
    have h1 : (((a - 1).toNat : ℕ) : ℝ) = (a : ℝ) - 1 := by
      have : (((a - 1).toNat : ℕ) : ℤ) = a - 1 := by omega
      exact_mod_cast this
    have h2 : (((b - 1).toNat : ℕ) : ℝ) = (b : ℝ) - 1 := by
      have : (((b - 1).toNat : ℕ) : ℤ) = b - 1 := by omega
      exact_mod_cast this
    rw [h1, h2]; push_cast; ring

lemma sum_Mk_one {N : ℕ} (hN : 0 < N) {A B : Finset ℤ} (h : Balanced N A B) :
    (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1), (Mk A B k : ℝ)) / ((N : ℝ) ^ 2) = 1 := by
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  have h1 := sum_Mk_eq h (fun _ => (1 : ℝ))
  simp only [mul_one] at h1
  rw [h1]
  have hA := sum_aInd h
  have hB : ∑ t : Fin (2 * N), (1 - aInd A t) = (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, hA]; push_cast; ring
  have hfact : ∑ s : Fin (2 * N), ∑ t : Fin (2 * N), aInd A s * (1 - aInd A t) =
      (∑ s : Fin (2 * N), aInd A s) * (∑ t : Fin (2 * N), (1 - aInd A t)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
  rw [hfact, hA, hB]; field_simp


end Erdos36
