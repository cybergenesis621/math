module

public import Erdos36Lower.DualEval
public import Erdos36Lower.NodeBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

private lemma dual_mode_ineq (B : BoxCert) {N : ℕ} (hN : 12 ≤ N)
    {A Bset : Finset ℤ} (hBal : Balanced N A Bset) (hIn : inBox B N A) :
    ∀ k ∈ Finset.range 12,
      (if k = 1 then
        2 * ((B.b2p : ℝ) / (DC_val : ℝ)) *
          (((B.p1 : ℝ) / (DC_val : ℝ)) * ((B.p2 : ℝ) / (DC_val : ℝ)) +
           (((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ)) * (((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ))) +
        ((B.mp1 : ℝ) / (DC_val : ℝ)) * ((B.p1 : ℝ) / (DC_val : ℝ)) -
        ((B.mp2 : ℝ) / (DC_val : ℝ)) * ((B.p2 : ℝ) / (DC_val : ℝ)) +
        ((B.mq1 : ℝ) / (DC_val : ℝ)) * (((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ)) -
        ((B.mq2 : ℝ) / (DC_val : ℝ)) * (((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ))
      else 0) -
      2 * ((B.bn.getD k 0 : ℝ) / (DC_val : ℝ)) *
        ((((B.c0p.getD k 0 : ℝ) + (B.c0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2 +
         (((B.s0p.getD k 0 : ℝ) + (B.s0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2) -
      (if k % 2 = 0 then
        ((3 : ℝ) / 1000000 + 6 / ((N : ℝ) ^ 2)) *
          ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ))
      else 0) ≤
      (betaR B k * (InOf N k * cOf N A k - 2 * ((cOf N A k) ^ 2 + (sOf N A k) ^ 2)) +
       gammaR B k * (-InOf N k * sOf N A k)) -
      (uR B k * cOf N A k + vR B k * sOf N A k) := by
  have hNpos : 0 < N := by omega
  have hDC : (0 : ℝ) < (DC_val : ℝ) := by norm_num [DC_val]
  have hDCne : (DC_val : ℝ) ≠ 0 := ne_of_gt hDC
  obtain ⟨hp1, hp2, hq1, hq2, _, _⟩ := hIn
  set p1 := (B.p1 : ℝ) / (DC_val : ℝ)
  set p2 := (B.p2 : ℝ) / (DC_val : ℝ)
  set q1 := ((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ)
  set q2 := ((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ)
  set b2p := (B.b2p : ℝ) / (DC_val : ℝ)
  set mp1 := (B.mp1 : ℝ) / (DC_val : ℝ)
  set mp2 := (B.mp2 : ℝ) / (DC_val : ℝ)
  set mq1 := (B.mq1 : ℝ) / (DC_val : ℝ)
  set mq2 := (B.mq2 : ℝ) / (DC_val : ℝ)
  intro k hk12
  have hklt : k < 12 := Finset.mem_range.mp hk12
  set ck := cOf N A k
  set sk := sOf N A k
  set bnk := (B.bn.getD k 0 : ℝ) / (DC_val : ℝ)
  set c0k := ((B.c0p.getD k 0 : ℝ) - (B.c0n.getD k 0 : ℝ)) / (DC_val : ℝ)
  set s0k := ((B.s0p.getD k 0 : ℝ) - (B.s0n.getD k 0 : ℝ)) / (DC_val : ℝ)
  have hbn_nn : 0 ≤ bnk := div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)
  have htan_c : 0 ≤ 2 * bnk * (ck - c0k) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hbn_nn) (sq_nonneg _)
  have htan_s : 0 ≤ 2 * bnk * (sk - s0k) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hbn_nn) (sq_nonneg _)
  have hc0_sq : c0k ^ 2 ≤ (((B.c0p.getD k 0 : ℝ) + (B.c0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2 := by
    dsimp only [c0k]; rw [div_pow, div_pow]
    have h1 : (0 : ℝ) ≤ (B.c0p.getD k 0 : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (B.c0n.getD k 0 : ℝ) := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (by nlinarith only [h1, h2]) (sq_nonneg _)
  have hs0_sq : s0k ^ 2 ≤ (((B.s0p.getD k 0 : ℝ) + (B.s0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2 := by
    dsimp only [s0k]; rw [div_pow, div_pow]
    have h1 : (0 : ℝ) ≤ (B.s0p.getD k 0 : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (B.s0n.getD k 0 : ℝ) := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (by nlinarith only [h1, h2]) (sq_nonneg _)
  have hcs_sq : 2 * bnk * (c0k ^ 2 + s0k ^ 2) ≤
      2 * bnk * ((((B.c0p.getD k 0 : ℝ) + (B.c0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2 +
                 (((B.s0p.getD k 0 : ℝ) + (B.s0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hc0_sq hs0_sq) (mul_nonneg (by norm_num) hbn_nn)
  by_cases hk1 : k = 1
  · subst hk1
    rw [if_pos rfl, if_neg (by decide : ¬ (1 % 2 = 0)), sub_zero]
    have hI1 : InOf N 1 = 0 := InOf_even_eq_zero N 1 hN (by omega) rfl
    have hbeta1 : betaR B 1 = b2p - bnk := by
      unfold betaR betaPN; dsimp only [b2p, bnk]; simp [sub_div]
    have hu1 : uR B 1 = -2 * (p1 + p2) * b2p + 4 * c0k * bnk - mp1 + mp2 := by
      unfold uR uPN; dsimp only [p1, p2, b2p, c0k, bnk, mp1, mp2]
      push_cast; field_simp; ring
    have hv1 : vR B 1 = -2 * (q1 + q2) * b2p + 4 * s0k * bnk - mq1 + mq2 := by
      unfold vR vPN; dsimp only [q1, q2, b2p, s0k, bnk, mq1, mq2]
      push_cast; field_simp; ring
    have hsec_c : 0 ≤ 2 * b2p * ((ck - p1) * (p2 - ck)) :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)))
        (mul_nonneg (by linarith only [hp1]) (by linarith only [hp2]))
    have hsec_s : 0 ≤ 2 * b2p * ((sk - q1) * (q2 - sk)) :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)))
        (mul_nonneg (by linarith only [hq1]) (by linarith only [hq2]))
    have hmp1 : 0 ≤ mp1 * (ck - p1) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)) (by linarith only [hp1])
    have hmp2 : 0 ≤ mp2 * (p2 - ck) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)) (by linarith only [hp2])
    have hmq1 : 0 ≤ mq1 * (sk - q1) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)) (by linarith only [hq1])
    have hmq2 : 0 ≤ mq2 * (q2 - sk) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)) (by linarith only [hq2])
    rw [hI1, hbeta1, hu1, hv1]
    have halg : ((b2p - bnk) * (0 * ck - 2 * (ck ^ 2 + sk ^ 2)) + gammaR B 1 * (-0 * sk)) -
        ((-2 * (p1 + p2) * b2p + 4 * c0k * bnk - mp1 + mp2) * ck +
         (-2 * (q1 + q2) * b2p + 4 * s0k * bnk - mq1 + mq2) * sk) =
        (2 * b2p * (p1 * p2 + q1 * q2) + mp1 * p1 - mp2 * p2 + mq1 * q1 - mq2 * q2) -
        2 * bnk * (c0k ^ 2 + s0k ^ 2) +
        2 * bnk * (ck - c0k) ^ 2 + 2 * bnk * (sk - s0k) ^ 2 +
        2 * b2p * ((ck - p1) * (p2 - ck)) + 2 * b2p * ((sk - q1) * (q2 - sk)) +
        mp1 * (ck - p1) + mp2 * (p2 - ck) + mq1 * (sk - q1) + mq2 * (q2 - sk) := by ring
    rw [halg]; linarith only [hcs_sq, htan_c, htan_s, hsec_c, hsec_s, hmp1, hmp2, hmq1, hmq2]
  · rw [if_neg hk1, zero_sub]
    have hbeq_f : Nat.beq k 1 = false := by
      cases hb : Nat.beq k 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hk1
    have hbetak : betaR B k = -bnk := by
      unfold betaR betaPN; rw [hbeq_f]; dsimp only [bnk]; simp [neg_div]
    have huk : uR B k = (-IhatR k + 4 * c0k) * bnk := by
      unfold uR uPN IhatR; rw [hbeq_f]; dsimp only [c0k, bnk]; push_cast; field_simp; ring
    have hvk : vR B k = -IhatR k * gammaR B k + 4 * s0k * bnk := by
      unfold vR vPN IhatR gammaR; rw [hbeq_f]; dsimp only [s0k, bnk]; push_cast; field_simp; ring
    rw [hbetak, huk, hvk]
    have halg : ((-bnk) * (InOf N k * ck - 2 * (ck ^ 2 + sk ^ 2)) + gammaR B k * (-InOf N k * sk)) -
        (((-IhatR k + 4 * c0k) * bnk) * ck + (-IhatR k * gammaR B k + 4 * s0k * bnk) * sk) =
        -2 * bnk * (c0k ^ 2 + s0k ^ 2) + 2 * bnk * (ck - c0k) ^ 2 + 2 * bnk * (sk - s0k) ^ 2 +
        (-bnk * ck - gammaR B k * sk) * (InOf N k - IhatR k) := by ring
    rw [halg]
    by_cases hev : k % 2 = 0
    · rw [if_pos hev]
      obtain ⟨hck_b, hsk_b, _⟩ := cs_abs_le_half hNpos hBal k
      have hI1 := InOf_odd_approx N k hN hklt hev
      have hI2 := IhatR_approx k hklt
      rw [if_pos hev] at hI2
      have hIdiff : |InOf N k - IhatR k| ≤ 6 / (10 ^ 6 : ℝ) + 12 / ((N : ℝ) ^ 2) := by
        have htri := abs_sub_le (InOf N k) (IinfR k) (IhatR k)
        linarith only [htri, hI1, hI2]
      have hbn_abs : |-bnk| = ((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) / (DC_val : ℝ) := by
        rw [← hbetak]; unfold betaR; rw [abs_div, abs_of_pos hDC, absDiff_cast_eq]
      have hgam_abs : |gammaR B k| ≤ ((B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) := by
        unfold gammaR; rw [abs_div, abs_of_pos hDC]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hDC)
        have h1 : (0 : ℝ) ≤ (B.gp.getD k 0 : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (B.gn.getD k 0 : ℝ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith only [h1, h2]
      have hlin_abs : |-bnk * ck - gammaR B k * sk| ≤
          (1 / 2) * ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ)) := by
        have h1 := abs_sub (-bnk * ck) (gammaR B k * sk)
        have h2 : |-bnk * ck| ≤ (1 / 2) * |-bnk| := by
          rw [abs_mul]; nlinarith only [hck_b, abs_nonneg (-bnk)]
        have h3 : |gammaR B k * sk| ≤ (1 / 2) * |gammaR B k| := by
          rw [abs_mul]; nlinarith only [hsk_b, abs_nonneg (gammaR B k)]
        rw [hbn_abs] at h2
        have hsplit : (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) =
            ((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) / (DC_val : ℝ) +
            ((B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) := by ring
        linarith only [h1, h2, h3, hgam_abs, hsplit]
      have herr : |(-bnk * ck - gammaR B k * sk) * (InOf N k - IhatR k)| ≤
          ((3 : ℝ) / 1000000 + 6 / ((N : ℝ) ^ 2)) *
            ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ)) := by
        rw [abs_mul]
        calc |-bnk * ck - gammaR B k * sk| * |InOf N k - IhatR k|
            ≤ ((1 / 2) * ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ))) *
              (6 / (10 ^ 6 : ℝ) + 12 / ((N : ℝ) ^ 2)) :=
              mul_le_mul hlin_abs hIdiff (abs_nonneg _)
                (mul_nonneg (by norm_num) (div_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (le_of_lt hDC)))
          _ = _ := by ring
      have hneg := neg_le_of_abs_le herr
      linarith only [hcs_sq, htan_c, htan_s, hneg]
    · rw [if_neg hev, sub_zero]
      have hodd : k % 2 = 1 := by omega
      have hIn0 : InOf N k = 0 := InOf_even_eq_zero N k hN hklt hodd
      have hIh0 : IhatR k = 0 := by
        have hI2 := IhatR_approx k hklt
        rw [if_neg hev] at hI2
        have hinf0 : IinfR k = 0 := by unfold IinfR; rw [if_neg hev]
        rw [hinf0, zero_sub, abs_neg] at hI2
        exact abs_nonpos_iff.mp hI2
      rw [hIn0, hIh0, sub_self, mul_zero, add_zero]
      linarith only [hcs_sq, htan_c, htan_s]

lemma dual_identity_lower_bound (B : BoxCert) {N : ℕ} (hN : 12 ≤ N)
    {A Bset : Finset ℤ} (hBal : Balanced N A Bset) (hIn : inBox B N A) :
    KB B - CErrB B / ((N : ℝ) ^ 2) ≤
      (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
        (Mk A Bset k : ℝ) * QFun B ((k : ℝ) / (N : ℝ))) / ((N : ℝ) ^ 2) +
      (∑ t : Fin (2 * N), aInd A t * PFun B (uCoord N t)) / (N : ℝ) := by
  have hNpos : 0 < N := by omega
  rw [Q_sum_eval B hNpos hBal, P_sum_eval B hNpos hBal]
  have hz_ineq := dual_z_ineq B hNpos hIn
  have hmode_sum := Finset.sum_le_sum (dual_mode_ineq B hN hBal hIn)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hmode_sum
  have hbox1 : ∑ k ∈ Finset.range 12,
      (if k = 1 then
        2 * ((B.b2p : ℝ) / (DC_val : ℝ)) *
          (((B.p1 : ℝ) / (DC_val : ℝ)) * ((B.p2 : ℝ) / (DC_val : ℝ)) +
           (((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ)) * (((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ))) +
        ((B.mp1 : ℝ) / (DC_val : ℝ)) * ((B.p1 : ℝ) / (DC_val : ℝ)) -
        ((B.mp2 : ℝ) / (DC_val : ℝ)) * ((B.p2 : ℝ) / (DC_val : ℝ)) +
        ((B.mq1 : ℝ) / (DC_val : ℝ)) * (((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ)) -
        ((B.mq2 : ℝ) / (DC_val : ℝ)) * (((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ))
      else 0) =
      2 * ((B.b2p : ℝ) / (DC_val : ℝ)) *
        (((B.p1 : ℝ) / (DC_val : ℝ)) * ((B.p2 : ℝ) / (DC_val : ℝ)) +
         (((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ)) * (((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ))) +
      ((B.mp1 : ℝ) / (DC_val : ℝ)) * ((B.p1 : ℝ) / (DC_val : ℝ)) -
      ((B.mp2 : ℝ) / (DC_val : ℝ)) * ((B.p2 : ℝ) / (DC_val : ℝ)) +
      ((B.mq1 : ℝ) / (DC_val : ℝ)) * (((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ)) -
      ((B.mq2 : ℝ) / (DC_val : ℝ)) * (((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ)) := by
    rw [Finset.sum_ite_eq' (Finset.range 12) 1]
    simp
  have hodd_sum : ∑ k ∈ Finset.range 12,
      (if k % 2 = 0 then
        ((3 : ℝ) / 1000000 + 6 / ((N : ℝ) ^ 2)) *
          ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ))
      else 0) = ((3 : ℝ) / 1000000 + 6 / ((N : ℝ) ^ 2)) * ((sumIoddNat B : ℝ) / (DC_val : ℝ)) := by
    unfold sumIoddNat
    rw [sum12Nat_eq, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hev : k % 2 = 0
    · simp [hev]
    · have hb : Nat.beq (k % 2) 0 = false := by
        cases h : Nat.beq (k % 2) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hev
      simp [hev, hb]
  rw [hbox1, hodd_sum] at hmode_sum
  have hCerr_split : CErrB B / ((N : ℝ) ^ 2) =
      ((B.a2p : ℝ) + (B.a2n : ℝ)) / (6 * (DC_val : ℝ)) / ((N : ℝ) ^ 2) +
      (6 / ((N : ℝ) ^ 2)) * ((sumIoddNat B : ℝ) / (DC_val : ℝ)) := by
    have hC : CErrB B = ((B.a2p : ℝ) + (B.a2n : ℝ)) / (6 * (DC_val : ℝ)) + 6 * (sumIoddNat B : ℝ) / (DC_val : ℝ) := rfl
    rw [hC]; ring
  rw [KB_eq_expanded B, hCerr_split]
  linarith only [hz_ineq, hmode_sum]

end Erdos36
