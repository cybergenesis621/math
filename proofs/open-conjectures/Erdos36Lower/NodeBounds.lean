module

public import Erdos36Lower.Nodes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

private lemma max_div_of_nonneg (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [max_eq_left h', max_eq_left (div_le_div_of_nonneg_right h' hc)]

lemma jqNode_ge_real (B : BoxCert) (hB : BoxVerified B) (j : ℕ) :
    (if j = 0 ∨ j = 4 * G_val then (1 : ℝ) else 2) *
      max (QFun B (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ)) + L2Q B / (8 * (G_val : ℝ) ^ 2)) 0 ≤
    (jqNode B.a0p B.a0n B.a1p B.a1n B.a2p B.a2n B.eq_i
      (listOf12 (fun k => (betaPN B k).1))
      (listOf12 (fun k => (betaPN B k).2))
      (listOf12 (fun k => B.gp.getD k 0))
      (listOf12 (fun k => B.gn.getD k 0)) j : ℝ) / (2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ)) := by
  have hhead := hB.head_ok
  unfold checkBoxHead at hhead
  simp only [Bool.and_eq_true] at hhead
  have hEQ_nat : 500000000 * (B.a2p + B.a2n) +
      308425250 * sum12Nat (fun k => (k + 1) * (k + 1) * (absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0)) +
      225000000 * sum12Nat (fun k => absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0) ≤ B.eq_i :=
    Nat.le_of_ble_eq_true hhead.1.1.1
  have hEQ_r : L2Q B / (8 * (G_val : ℝ) ^ 2) +
      (1 / (2 * 100000 : ℝ)) * ∑ k ∈ Finset.range 12,
        (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) ≤
      (B.eq_i : ℝ) / (2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ)) := by
    have hnat_r : (500000000 : ℝ) * ((B.a2p : ℝ) + (B.a2n : ℝ)) +
        308425250 * ∑ k ∈ Finset.range 12, (((k + 1 : ℕ) : ℝ) ^ 2) *
          (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) +
        225000000 * ∑ k ∈ Finset.range 12,
          (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) ≤ (B.eq_i : ℝ) := by
      have h1 : ((500000000 * (B.a2p + B.a2n) +
          308425250 * ∑ k ∈ Finset.range 12, (k + 1) * (k + 1) * (absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0) +
          225000000 * ∑ k ∈ Finset.range 12, (absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0) : ℕ) : ℝ) ≤ (B.eq_i : ℝ) := by
        exact_mod_cast (by simpa [sum12Nat_eq] using hEQ_nat)
      convert h1 using 1
      push_cast
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    have hden_pos : (0 : ℝ) < 2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ) := by norm_num [DC_val, G_val, SC_val]
    have hL2_eq : L2Q B / (8 * (G_val : ℝ) ^ 2) +
        (1 / (2 * 100000 : ℝ)) * ∑ k ∈ Finset.range 12,
          (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) =
        ((500000000 : ℝ) * ((B.a2p : ℝ) + (B.a2n : ℝ)) +
          308425250 * ∑ k ∈ Finset.range 12, (((k + 1 : ℕ) : ℝ) ^ 2) *
            (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) +
          225000000 * ∑ k ∈ Finset.range 12,
            (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ))) /
        (2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ)) := by
      unfold L2Q
      simp_rw [mul_div_assoc', ← Finset.sum_div]
      norm_num [DC_val, G_val, SC_val]; ring
    rw [hL2_eq]
    exact div_le_div_of_nonneg_right hnat_r (le_of_lt hden_pos)
  unfold jqNode
  set dxp := j - 2 * G_val
  set dxn := 2 * G_val - j
  have hdx_r : ((dxp : ℝ) - (dxn : ℝ)) = (j : ℝ) - 2 * (G_val : ℝ) := by
    dsimp only [dxp, dxn]
    by_cases h : 2 * G_val ≤ j
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
    · have hlt : j ≤ 2 * G_val := by omega
      rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_sub hlt]; push_cast; ring
  have hdx2_r : (((dxp + dxn) * (dxp + dxn) : ℕ) : ℝ) = ((j : ℝ) - 2 * (G_val : ℝ)) ^ 2 := by
    have hmul : (dxp : ℝ) * (dxn : ℝ) = 0 := by
      dsimp only [dxp, dxn]
      by_cases h : 2 * G_val ≤ j
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero]
      · have hlt : j ≤ 2 * G_val := by omega
        rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_zero, zero_mul]
    push_cast
    rw [← hdx_r]
    have hsq : ((dxp : ℝ) + (dxn : ℝ)) * ((dxp : ℝ) + (dxn : ℝ)) =
        ((dxp : ℝ) - (dxn : ℝ)) ^ 2 + 4 * ((dxp : ℝ) * (dxn : ℝ)) := by ring
    rw [hsq, hmul, mul_zero, add_zero]
  have hw_eq : ((match Nat.beq j 0 with | true => 1 | false => match Nat.beq j (4 * G_val) with | true => 1 | false => 2 : ℕ) : ℝ) =
      (if j = 0 ∨ j = 4 * G_val then (1 : ℝ) else 2) := by
    by_cases h0 : j = 0
    · subst h0; simp only [true_or, ↓reduceIte]; exact Nat.cast_one
    · by_cases h4 : j = 4 * G_val
      · subst h4
        have hb0 : Nat.beq (4 * G_val) 0 = false := rfl
        have hb4 : Nat.beq (4 * G_val) (4 * G_val) = true := rfl
        simp only [hb0, hb4, or_true, ↓reduceIte, Nat.cast_one]
      · have hb0 : Nat.beq j 0 = false := by
          cases hb : Nat.beq j 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) h0
        have hb4 : Nat.beq j (4 * G_val) = false := by
          cases hb : Nat.beq j (4 * G_val)
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) h4
        simp only [hb0, hb4, h0, h4, or_self, ↓reduceIte, Nat.cast_ofNat]
  set pPoly := (B.a0p * (G_val * G_val) + B.a1p * dxp * G_val + B.a1n * dxn * G_val + B.a2p * ((dxp + dxn) * (dxp + dxn))) * (2 * SC_val)
  set nPoly := (B.a0n * (G_val * G_val) + B.a1p * dxn * G_val + B.a1n * dxp * G_val + B.a2n * ((dxp + dxn) * (dxp + dxn))) * (2 * SC_val)
  set pn := trigDot (j + 2 * G_val) 1
    (listOf12 (fun k => (betaPN B k).1)) (listOf12 (fun k => (betaPN B k).2))
    (listOf12 (fun k => B.gp.getD k 0)) (listOf12 (fun k => B.gn.getD k 0)) 0 0
  set pTot := pPoly + pn.1 * (G_val * G_val) + B.eq_i
  set nTot := nPoly + pn.2 * (G_val * G_val)
  have hden_pos : (0 : ℝ) < 2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ) := by norm_num [DC_val, G_val, SC_val]
  rw [Nat.cast_mul, mul_div_assoc, nat_sub_cast_eq_max, max_div_of_nonneg _ _ (le_of_lt hden_pos), zero_div]
  refine mul_le_mul (le_of_eq hw_eq.symm) (max_le_max_right 0 ?_) (le_max_right _ _) (Nat.cast_nonneg _)
  have hdiff : ((pTot : ℝ) - (nTot : ℝ)) / (2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ)) =
      a0R B + a1R B * (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ)) +
      a2R B * ((((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ)) ^ 2) +
      (1 / 2) * ∑ k ∈ Finset.range 12,
        (betaR B k * cosR ((k + 1) * (j + 2 * G_val)) + gammaR B k * sinR ((k + 1) * (j + 2 * G_val))) +
      (B.eq_i : ℝ) / (2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ)) := by
    have htr := trigDot_listOf12_real (j + 2 * G_val)
      (fun k => (betaPN B k).1) (fun k => (betaPN B k).2)
      (fun k => B.gp.getD k 0) (fun k => B.gn.getD k 0)
    have hpn_r : ((pn.1 : ℝ) - (pn.2 : ℝ)) / (2 * (DC_val : ℝ) * (SC_val : ℝ)) =
        (1 / 2) * ∑ k ∈ Finset.range 12,
          (betaR B k * cosR ((k + 1) * (j + 2 * G_val)) + gammaR B k * sinR ((k + 1) * (j + 2 * G_val))) := by
      unfold betaR gammaR
      have h1 : ∑ k ∈ Finset.range 12,
          ((((betaPN B k).1 : ℝ) - ((betaPN B k).2 : ℝ)) / (DC_val : ℝ) * cosR ((k + 1) * (j + 2 * G_val)) +
           ((B.gp.getD k 0 : ℝ) - (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) * sinR ((k + 1) * (j + 2 * G_val))) =
          (∑ k ∈ Finset.range 12,
            ((((betaPN B k).1 : ℝ) - ((betaPN B k).2 : ℝ)) * cosR ((k + 1) * (j + 2 * G_val)) +
             ((B.gp.getD k 0 : ℝ) - (B.gn.getD k 0 : ℝ)) * sinR ((k + 1) * (j + 2 * G_val)))) / (DC_val : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, ← htr]; ring
    dsimp only [pTot, nTot]
    have hGne : (G_val : ℝ) ≠ 0 := by norm_num [G_val]
    have hDCne : (DC_val : ℝ) ≠ 0 := by norm_num [DC_val]
    have hSCne : (SC_val : ℝ) ≠ 0 := by norm_num [SC_val]
    have hsplit : (((pPoly + pn.1 * (G_val * G_val) + B.eq_i : ℕ) : ℝ) -
        ((nPoly + pn.2 * (G_val * G_val) : ℕ) : ℝ)) / (2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ)) =
        ((pPoly : ℝ) - (nPoly : ℝ)) / (2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ)) +
        ((pn.1 : ℝ) - (pn.2 : ℝ)) / (2 * (DC_val : ℝ) * (SC_val : ℝ)) +
        (B.eq_i : ℝ) / (2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ)) := by
      push_cast; field_simp; ring
    rw [hsplit, hpn_r]
    have hpoly_part : ((pPoly : ℝ) - (nPoly : ℝ)) / (2 * (DC_val : ℝ) * (G_val : ℝ) ^ 2 * (SC_val : ℝ)) =
        a0R B + a1R B * (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ)) +
        a2R B * ((((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ)) ^ 2) := by
      dsimp only [pPoly, nPoly]
      unfold a0R a1R a2R
      push_cast [hdx2_r]
      have hpoly_eq : (((B.a0p : ℝ) * ((G_val : ℝ) * (G_val : ℝ)) + (B.a1p : ℝ) * (dxp : ℝ) * (G_val : ℝ) +
            (B.a1n : ℝ) * (dxn : ℝ) * (G_val : ℝ) + (B.a2p : ℝ) * ((j : ℝ) - 2 * (G_val : ℝ)) ^ 2) * (2 * (SC_val : ℝ)) -
          ((B.a0n : ℝ) * ((G_val : ℝ) * (G_val : ℝ)) + (B.a1p : ℝ) * (dxn : ℝ) * (G_val : ℝ) +
            (B.a1n : ℝ) * (dxp : ℝ) * (G_val : ℝ) + (B.a2n : ℝ) * ((j : ℝ) - 2 * (G_val : ℝ)) ^ 2) * (2 * (SC_val : ℝ))) =
          (((B.a0p : ℝ) - (B.a0n : ℝ)) * (G_val : ℝ) ^ 2 +
           ((B.a1p : ℝ) - (B.a1n : ℝ)) * ((dxp : ℝ) - (dxn : ℝ)) * (G_val : ℝ) +
           ((B.a2p : ℝ) - (B.a2n : ℝ)) * ((j : ℝ) - 2 * (G_val : ℝ)) ^ 2) * (2 * (SC_val : ℝ)) := by ring
      rw [hpoly_eq, hdx_r]; field_simp
    rw [hpoly_part]
  rw [hdiff]
  unfold QFun
  have htrig_diff : (1 / 2) * ∑ k ∈ Finset.range 12,
      (betaR B k * Real.cos (omegaR k * (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ))) +
       gammaR B k * Real.sin (omegaR k * (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ)))) -
      (1 / 2) * ∑ k ∈ Finset.range 12,
      (betaR B k * cosR ((k + 1) * (j + 2 * G_val)) + gammaR B k * sinR ((k + 1) * (j + 2 * G_val))) ≤
      (1 / (2 * 100000 : ℝ)) * ∑ k ∈ Finset.range 12,
        (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) := by
    have hR : (1 / (2 * 100000 : ℝ)) * ∑ k ∈ Finset.range 12,
        (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
          (1 / (10 ^ 5 : ℝ)) * ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ)) := by
      rw [← Finset.mul_sum]; ring
    rw [← mul_sub, ← Finset.sum_sub_distrib, hR]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
    obtain ⟨hcx, hsx⟩ := cos_sin_node_x k j
    rw [← hcx, ← hsx]
    have hca := cosR_approx ((k + 1) * (j + 2 * G_val))
    have hsa := sinR_approx ((k + 1) * (j + 2 * G_val))
    have hDC : (0 : ℝ) < (DC_val : ℝ) := by norm_num [DC_val]
    have hb_abs : |betaR B k| = ((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) / (DC_val : ℝ) := by
      unfold betaR; rw [abs_div, abs_of_pos hDC, absDiff_cast_eq]
    have hg_abs : |gammaR B k| ≤ ((B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) := by
      unfold gammaR; rw [abs_div, abs_of_pos hDC]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hDC)
      have h1 : (0 : ℝ) ≤ (B.gp.getD k 0 : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (B.gn.getD k 0 : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have h1 : betaR B k * (Real.cos ((((k + 1) * (j + 2 * G_val) : ℕ) : ℝ) * θ₀) - cosR ((k + 1) * (j + 2 * G_val))) ≤
        |betaR B k| * (1 / (10 ^ 5 : ℝ)) := by
      have := le_abs_self (betaR B k * (Real.cos ((((k + 1) * (j + 2 * G_val) : ℕ) : ℝ) * θ₀) - cosR ((k + 1) * (j + 2 * G_val))))
      rw [abs_mul, abs_sub_comm] at this
      exact this.trans (mul_le_mul_of_nonneg_left hca (abs_nonneg _))
    have h2 : gammaR B k * (Real.sin ((((k + 1) * (j + 2 * G_val) : ℕ) : ℝ) * θ₀) - sinR ((k + 1) * (j + 2 * G_val))) ≤
        |gammaR B k| * (1 / (10 ^ 5 : ℝ)) := by
      have := le_abs_self (gammaR B k * (Real.sin ((((k + 1) * (j + 2 * G_val) : ℕ) : ℝ) * θ₀) - sinR ((k + 1) * (j + 2 * G_val))))
      rw [abs_mul, abs_sub_comm] at this
      exact this.trans (mul_le_mul_of_nonneg_left hsa (abs_nonneg _))
    have hsum_bg : |betaR B k| + |gammaR B k| ≤
        (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) := by
      have hsplit : (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) =
          ((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) / (DC_val : ℝ) +
          ((B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) := by ring
      linarith
    have hstep : (|betaR B k| + |gammaR B k|) * (1 / (10 ^ 5 : ℝ)) ≤
        (1 / (10 ^ 5 : ℝ)) * ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsum_bg (by norm_num)
    linarith
  linarith

lemma jpNode_ge_real (B : BoxCert) (hB : BoxVerified B) (j : ℕ) :
    (if j = 0 ∨ j = 2 * G_val then (1 : ℝ) else 2) *
      max (PFun B (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ)) + L2P B / (8 * (G_val : ℝ) ^ 2)) 0 ≤
    (jpNode B.l0p B.l0n (lamzPN B).1 (lamzPN B).2 B.ep_i
      (listOf12 (fun k => (uPN B k).1))
      (listOf12 (fun k => (uPN B k).2))
      (listOf12 (fun k => (vPN B k).1))
      (listOf12 (fun k => (vPN B k).2)) j : ℝ) / (2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) := by
  have hhead := hB.head_ok
  unfold checkBoxHead at hhead
  simp only [Bool.and_eq_true] at hhead
  have hEP_nat : 6168505 * sum12Nat (fun k => (k + 1) * (k + 1) * (absDiff (uPN B k).1 (uPN B k).2 + absDiff (vPN B k).1 (vPN B k).2)) +
      4500000 * sum12Nat (fun k => absDiff (uPN B k).1 (uPN B k).2 + absDiff (vPN B k).1 (vPN B k).2) ≤ 3 * B.ep_i :=
    Nat.le_of_ble_eq_true hhead.1.1.2
  have hEP_r : L2P B / (8 * (G_val : ℝ) ^ 2) +
      (1 / (2 * 100000 : ℝ)) * ∑ k ∈ Finset.range 12,
        (((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2) ≤
      (B.ep_i : ℝ) / (2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) := by
    have hnat_r : (6168505 : ℝ) * ∑ k ∈ Finset.range 12, (((k + 1 : ℕ) : ℝ) ^ 2) *
          (((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) +
        4500000 * ∑ k ∈ Finset.range 12,
          (((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) ≤ 3 * (B.ep_i : ℝ) := by
      have h1 : ((6168505 * ∑ k ∈ Finset.range 12, (k + 1) * (k + 1) * (absDiff (uPN B k).1 (uPN B k).2 + absDiff (vPN B k).1 (vPN B k).2) +
          4500000 * ∑ k ∈ Finset.range 12, (absDiff (uPN B k).1 (uPN B k).2 + absDiff (vPN B k).1 (vPN B k).2) : ℕ) : ℝ) ≤ ((3 * B.ep_i : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [sum12Nat_eq] using hEP_nat)
      convert h1 using 1
      · push_cast; congr 1; congr 1
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      · push_cast; ring
    have hden_pos : (0 : ℝ) < 6 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ) := by norm_num [DC_val, G_val, SC_val]
    have hL2_eq : L2P B / (8 * (G_val : ℝ) ^ 2) +
        (1 / (2 * 100000 : ℝ)) * ∑ k ∈ Finset.range 12,
          (((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2) =
        ((6168505 : ℝ) * ∑ k ∈ Finset.range 12, (((k + 1 : ℕ) : ℝ) ^ 2) *
            (((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) +
          4500000 * ∑ k ∈ Finset.range 12,
            (((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ))) /
        (6 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) := by
      unfold L2P
      simp_rw [mul_div_assoc', ← Finset.sum_div]
      norm_num [DC_val, G_val, SC_val]; ring
    have hrhs : (B.ep_i : ℝ) / (2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) =
        (3 * (B.ep_i : ℝ)) / (6 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) := by ring
    rw [hL2_eq, hrhs]
    exact div_le_div_of_nonneg_right hnat_r (le_of_lt hden_pos)
  unfold jpNode
  set dup := j - G_val
  set dun := G_val - j
  have hdu_r : ((dup : ℝ) - (dun : ℝ)) = (j : ℝ) - (G_val : ℝ) := by
    dsimp only [dup, dun]
    by_cases h : G_val ≤ j
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
    · have hlt : j ≤ G_val := by omega
      rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_sub hlt]; push_cast; ring
  have hw_eq : ((match Nat.beq j 0 with | true => 1 | false => match Nat.beq j (2 * G_val) with | true => 1 | false => 2 : ℕ) : ℝ) =
      (if j = 0 ∨ j = 2 * G_val then (1 : ℝ) else 2) := by
    by_cases h0 : j = 0
    · subst h0; simp only [true_or, ↓reduceIte]; exact Nat.cast_one
    · by_cases h2 : j = 2 * G_val
      · subst h2
        have hb0 : Nat.beq (2 * G_val) 0 = false := rfl
        have hb2 : Nat.beq (2 * G_val) (2 * G_val) = true := rfl
        simp only [hb0, hb2, or_true, ↓reduceIte, Nat.cast_one]
      · have hb0 : Nat.beq j 0 = false := by
          cases hb : Nat.beq j 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) h0
        have hb2 : Nat.beq j (2 * G_val) = false := by
          cases hb : Nat.beq j (2 * G_val)
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) h2
        simp only [hb0, hb2, h0, h2, or_self, ↓reduceIte, Nat.cast_ofNat]
  set pLin := (B.l0p * DC_val * G_val + (lamzPN B).1 * dun + (lamzPN B).2 * dup) * (2 * SC_val)
  set nLin := (B.l0n * DC_val * G_val + (lamzPN B).1 * dup + (lamzPN B).2 * dun) * (2 * SC_val)
  set pn := trigDot (j + 3 * G_val) 1
    (listOf12 (fun k => (uPN B k).1)) (listOf12 (fun k => (uPN B k).2))
    (listOf12 (fun k => (vPN B k).1)) (listOf12 (fun k => (vPN B k).2)) 0 0
  set pTot := pLin + pn.2 * G_val + B.ep_i
  set nTot := nLin + pn.1 * G_val
  have hden_pos : (0 : ℝ) < 2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ) := by norm_num [DC_val, G_val, SC_val]
  rw [Nat.cast_mul, mul_div_assoc, nat_sub_cast_eq_max, max_div_of_nonneg _ _ (le_of_lt hden_pos), zero_div]
  refine mul_le_mul (le_of_eq hw_eq.symm) (max_le_max_right 0 ?_) (le_max_right _ _) (Nat.cast_nonneg _)
  have hdiff : ((pTot : ℝ) - (nTot : ℝ)) / (2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) =
      l0R B - lamzR B * (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ)) -
      (1 / 2) * ∑ k ∈ Finset.range 12,
        (uR B k * cosR ((k + 1) * (j + 3 * G_val)) + vR B k * sinR ((k + 1) * (j + 3 * G_val))) +
      (B.ep_i : ℝ) / (2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) := by
    have htr := trigDot_listOf12_real (j + 3 * G_val)
      (fun k => (uPN B k).1) (fun k => (uPN B k).2)
      (fun k => (vPN B k).1) (fun k => (vPN B k).2)
    have hpn_r : ((pn.2 : ℝ) - (pn.1 : ℝ)) / (2 * (DC_val : ℝ) ^ 2 * (SC_val : ℝ)) =
        -((1 / 2) * ∑ k ∈ Finset.range 12,
          (uR B k * cosR ((k + 1) * (j + 3 * G_val)) + vR B k * sinR ((k + 1) * (j + 3 * G_val)))) := by
      unfold uR vR
      have h1 : ∑ k ∈ Finset.range 12,
          ((((uPN B k).1 : ℝ) - ((uPN B k).2 : ℝ)) / ((DC_val : ℝ) ^ 2) * cosR ((k + 1) * (j + 3 * G_val)) +
           (((vPN B k).1 : ℝ) - ((vPN B k).2 : ℝ)) / ((DC_val : ℝ) ^ 2) * sinR ((k + 1) * (j + 3 * G_val))) =
          (∑ k ∈ Finset.range 12,
            ((((uPN B k).1 : ℝ) - ((uPN B k).2 : ℝ)) * cosR ((k + 1) * (j + 3 * G_val)) +
             (((vPN B k).1 : ℝ) - ((vPN B k).2 : ℝ)) * sinR ((k + 1) * (j + 3 * G_val)))) / ((DC_val : ℝ) ^ 2) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, ← htr]; ring
    dsimp only [pTot, nTot]
    have hGne : (G_val : ℝ) ≠ 0 := by norm_num [G_val]
    have hDCne : (DC_val : ℝ) ≠ 0 := by norm_num [DC_val]
    have hSCne : (SC_val : ℝ) ≠ 0 := by norm_num [SC_val]
    have hsplit : (((pLin + pn.2 * G_val + B.ep_i : ℕ) : ℝ) -
        ((nLin + pn.1 * G_val : ℕ) : ℝ)) / (2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) =
        ((pLin : ℝ) - (nLin : ℝ)) / (2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) +
        ((pn.2 : ℝ) - (pn.1 : ℝ)) / (2 * (DC_val : ℝ) ^ 2 * (SC_val : ℝ)) +
        (B.ep_i : ℝ) / (2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) := by
      push_cast; field_simp; ring
    rw [hsplit, hpn_r]
    have hlin_eq : ((pLin : ℝ) - (nLin : ℝ)) / (2 * (DC_val : ℝ) ^ 2 * (G_val : ℝ) * (SC_val : ℝ)) =
        l0R B - lamzR B * (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ)) := by
      dsimp only [pLin, nLin]
      unfold l0R lamzR
      push_cast
      have hnum : (((B.l0p : ℝ) * (DC_val : ℝ) * (G_val : ℝ) + ((lamzPN B).1 : ℝ) * (dun : ℝ) + ((lamzPN B).2 : ℝ) * (dup : ℝ)) * (2 * (SC_val : ℝ)) -
          ((B.l0n : ℝ) * (DC_val : ℝ) * (G_val : ℝ) + ((lamzPN B).1 : ℝ) * (dup : ℝ) + ((lamzPN B).2 : ℝ) * (dun : ℝ)) * (2 * (SC_val : ℝ))) =
          (((B.l0p : ℝ) - (B.l0n : ℝ)) * (DC_val : ℝ) * (G_val : ℝ) -
           (((lamzPN B).1 : ℝ) - ((lamzPN B).2 : ℝ)) * ((dup : ℝ) - (dun : ℝ))) * (2 * (SC_val : ℝ)) := by ring
      rw [hnum, hdu_r]; field_simp
    rw [hlin_eq]; ring
  rw [hdiff]
  unfold PFun
  have htrig_diff : (1 / 2) * ∑ k ∈ Finset.range 12,
      (uR B k * cosR ((k + 1) * (j + 3 * G_val)) + vR B k * sinR ((k + 1) * (j + 3 * G_val))) -
      (1 / 2) * ∑ k ∈ Finset.range 12,
      (uR B k * Real.cos (omegaR k * (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ))) +
       vR B k * Real.sin (omegaR k * (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ)))) ≤
      (1 / (2 * 100000 : ℝ)) * ∑ k ∈ Finset.range 12,
        (((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2) := by
    have hR : (1 / (2 * 100000 : ℝ)) * ∑ k ∈ Finset.range 12,
        (((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
          (1 / (10 ^ 5 : ℝ)) * ((((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2)) := by
      rw [← Finset.mul_sum]; ring
    rw [← mul_sub, ← Finset.sum_sub_distrib, hR]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
    obtain ⟨hcu, hsu⟩ := cos_sin_node_u k j
    rw [← hcu, ← hsu]
    have hca := cosR_approx ((k + 1) * (j + 3 * G_val))
    have hsa := sinR_approx ((k + 1) * (j + 3 * G_val))
    have hDC2 : (0 : ℝ) < (DC_val : ℝ) ^ 2 := by norm_num [DC_val]
    have hu_abs : |uR B k| = ((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) / ((DC_val : ℝ) ^ 2) := by
      unfold uR; rw [abs_div, abs_of_pos hDC2, absDiff_cast_eq]
    have hv_abs : |vR B k| = ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ) / ((DC_val : ℝ) ^ 2) := by
      unfold vR; rw [abs_div, abs_of_pos hDC2, absDiff_cast_eq]
    have h1 : uR B k * (cosR ((k + 1) * (j + 3 * G_val)) - Real.cos ((((k + 1) * (j + 3 * G_val) : ℕ) : ℝ) * θ₀)) ≤
        |uR B k| * (1 / (10 ^ 5 : ℝ)) := by
      have := le_abs_self (uR B k * (cosR ((k + 1) * (j + 3 * G_val)) - Real.cos ((((k + 1) * (j + 3 * G_val) : ℕ) : ℝ) * θ₀)))
      rw [abs_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left hca (abs_nonneg _))
    have h2 : vR B k * (sinR ((k + 1) * (j + 3 * G_val)) - Real.sin ((((k + 1) * (j + 3 * G_val) : ℕ) : ℝ) * θ₀)) ≤
        |vR B k| * (1 / (10 ^ 5 : ℝ)) := by
      have := le_abs_self (vR B k * (sinR ((k + 1) * (j + 3 * G_val)) - Real.sin ((((k + 1) * (j + 3 * G_val) : ℕ) : ℝ) * θ₀)))
      rw [abs_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left hsa (abs_nonneg _))
    rw [hu_abs] at h1
    rw [hv_abs] at h2
    have hstep : (((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) / ((DC_val : ℝ) ^ 2) +
        ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ) / ((DC_val : ℝ) ^ 2)) * (1 / (10 ^ 5 : ℝ)) =
        (1 / (10 ^ 5 : ℝ)) * ((((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) +
        ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2)) := by ring
    linarith
  linarith

noncomputable def CErrB (B : BoxCert) : ℝ :=
  let sumIodd := sum12Nat (fun k => match Nat.beq (k % 2) 0 with
    | true => absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0
    | false => 0)
  ((B.a2p : ℝ) + (B.a2n : ℝ)) / (6 * (DC_val : ℝ)) + 6 * (sumIodd : ℝ) / (DC_val : ℝ)


end Erdos36
