module

public import Erdos36Lower.Fourier
public import Erdos36Lower.Nodes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

lemma Q_sum_eval (B : BoxCert) {N : ℕ} (hNpos : 0 < N)
    {A Bset : Finset ℤ} (hBal : Balanced N A Bset) :
    (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A Bset k : ℝ) * QFun B ((k : ℝ) / (N : ℝ))) / ((N : ℝ) ^ 2) =
      a0R B + a1R B * (-2 * zOf N A) +
      a2R B * ((2 : ℝ) / 3 - 1 / (6 * (N : ℝ) ^ 2) + 2 * (zOf N A) ^ 2) +
      ∑ k ∈ Finset.range 12,
        (betaR B k * (InOf N k * cOf N A k - 2 * ((cOf N A k) ^ 2 + (sOf N A k) ^ 2)) +
         gammaR B k * (-InOf N k * sOf N A k)) := by
  have hsplit_Q : (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A Bset k : ℝ) * QFun B ((k : ℝ) / (N : ℝ))) / ((N : ℝ) ^ 2) =
      (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1), (Mk A Bset k : ℝ) * a0R B) / ((N : ℝ) ^ 2) +
      (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1), (Mk A Bset k : ℝ) * (a1R B * ((k : ℝ) / (N : ℝ)))) / ((N : ℝ) ^ 2) +
      (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1), (Mk A Bset k : ℝ) * (a2R B * (((k : ℝ) / (N : ℝ)) ^ 2))) / ((N : ℝ) ^ 2) +
      (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
        (Mk A Bset k : ℝ) * ((1 / 2) * ∑ m ∈ Finset.range 12,
          (betaR B m * Real.cos (omegaR m * ((k : ℝ) / (N : ℝ))) +
           gammaR B m * Real.sin (omegaR m * ((k : ℝ) / (N : ℝ)))))) / ((N : ℝ) ^ 2) := by
    unfold QFun
    have hterm : ∀ k : ℤ, (Mk A Bset k : ℝ) * (a0R B + a1R B * ((k : ℝ) / (N : ℝ)) + a2R B * ((k : ℝ) / (N : ℝ)) ^ 2 +
          (1 / 2) * ∑ m ∈ Finset.range 12, (betaR B m * Real.cos (omegaR m * ((k : ℝ) / (N : ℝ))) +
            gammaR B m * Real.sin (omegaR m * ((k : ℝ) / (N : ℝ))))) =
        (Mk A Bset k : ℝ) * a0R B + (Mk A Bset k : ℝ) * (a1R B * ((k : ℝ) / (N : ℝ))) +
        (Mk A Bset k : ℝ) * (a2R B * ((k : ℝ) / (N : ℝ)) ^ 2) +
        (Mk A Bset k : ℝ) * ((1 / 2) * ∑ m ∈ Finset.range 12, (betaR B m * Real.cos (omegaR m * ((k : ℝ) / (N : ℝ))) +
          gammaR B m * Real.sin (omegaR m * ((k : ℝ) / (N : ℝ))))) := fun _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div, add_div]
  rw [hsplit_Q]
  have h0 : (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A Bset k : ℝ) * a0R B) / ((N : ℝ) ^ 2) = a0R B := by
    rw [← Finset.sum_mul, mul_div_right_comm, sum_Mk_one hNpos hBal, one_mul]
  have h1 : (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A Bset k : ℝ) * (a1R B * ((k : ℝ) / (N : ℝ)))) / ((N : ℝ) ^ 2) = a1R B * (-2 * zOf N A) := by
    have : ∀ k : ℤ, (Mk A Bset k : ℝ) * (a1R B * ((k : ℝ) / (N : ℝ))) = a1R B * ((Mk A Bset k : ℝ) * ((k : ℝ) / (N : ℝ))) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, mul_div_assoc, sum_Mk_lin hNpos hBal]
  have h2 : (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A Bset k : ℝ) * (a2R B * (((k : ℝ) / (N : ℝ)) ^ 2))) / ((N : ℝ) ^ 2) =
      a2R B * ((2 : ℝ) / 3 - 1 / (6 * (N : ℝ) ^ 2) + 2 * (zOf N A) ^ 2) := by
    have : ∀ k : ℤ, (Mk A Bset k : ℝ) * (a2R B * (((k : ℝ) / (N : ℝ)) ^ 2)) = a2R B * ((Mk A Bset k : ℝ) * (((k : ℝ) / (N : ℝ)) ^ 2)) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, mul_div_assoc, sum_Mk_sq hNpos hBal]
  have h3 : (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A Bset k : ℝ) * ((1 / 2) * ∑ m ∈ Finset.range 12,
        (betaR B m * Real.cos (omegaR m * ((k : ℝ) / (N : ℝ))) +
         gammaR B m * Real.sin (omegaR m * ((k : ℝ) / (N : ℝ)))))) / ((N : ℝ) ^ 2) =
      ∑ m ∈ Finset.range 12,
        (betaR B m * (InOf N m * cOf N A m - 2 * ((cOf N A m) ^ 2 + (sOf N A m) ^ 2)) +
         gammaR B m * (-InOf N m * sOf N A m)) := by
    simp_rw [show ∀ k : ℤ, (Mk A Bset k : ℝ) * ((1 / 2) * ∑ m ∈ Finset.range 12,
        (betaR B m * Real.cos (omegaR m * ((k : ℝ) / (N : ℝ))) +
         gammaR B m * Real.sin (omegaR m * ((k : ℝ) / (N : ℝ))))) =
      ∑ m ∈ Finset.range 12,
        (betaR B m * ((Mk A Bset k : ℝ) * Real.cos (omegaR m * ((k : ℝ) / (N : ℝ)))) +
         gammaR B m * ((Mk A Bset k : ℝ) * Real.sin (omegaR m * ((k : ℝ) / (N : ℝ))))) / 2 by
      intro k; rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        div_div, add_div, mul_div_assoc, mul_div_assoc,
        fourier_A_eq hNpos hBal m, fourier_B_eq hNpos hBal m]
  rw [h0, h1, h2, h3]

lemma P_sum_eval (B : BoxCert) {N : ℕ} (hNpos : 0 < N)
    {A Bset : Finset ℤ} (hBal : Balanced N A Bset) :
    (∑ t : Fin (2 * N), aInd A t * PFun B (uCoord N t)) / (N : ℝ) =
      l0R B - lamzR B * zOf N A -
      ∑ k ∈ Finset.range 12, (uR B k * cOf N A k + vR B k * sOf N A k) := by
  have hNpos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos_r
  have hsplit_P : (∑ t : Fin (2 * N), aInd A t * PFun B (uCoord N t)) / (N : ℝ) =
      (∑ t : Fin (2 * N), aInd A t * l0R B) / (N : ℝ) -
      (∑ t : Fin (2 * N), aInd A t * (lamzR B * uCoord N t)) / (N : ℝ) -
      (∑ t : Fin (2 * N), aInd A t * ((1 / 2) * ∑ k ∈ Finset.range 12,
        (uR B k * Real.cos (omegaR k * uCoord N t) + vR B k * Real.sin (omegaR k * uCoord N t)))) / (N : ℝ) := by
    unfold PFun
    have hterm : ∀ t : Fin (2 * N), aInd A t * (l0R B - lamzR B * uCoord N t -
          (1 / 2) * ∑ k ∈ Finset.range 12, (uR B k * Real.cos (omegaR k * uCoord N t) +
            vR B k * Real.sin (omegaR k * uCoord N t))) =
        aInd A t * l0R B - aInd A t * (lamzR B * uCoord N t) -
        aInd A t * ((1 / 2) * ∑ k ∈ Finset.range 12, (uR B k * Real.cos (omegaR k * uCoord N t) +
          vR B k * Real.sin (omegaR k * uCoord N t))) := fun _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_div, sub_div]
  rw [hsplit_P]
  have h0 : (∑ t : Fin (2 * N), aInd A t * l0R B) / (N : ℝ) = l0R B := by
    rw [← Finset.sum_mul, sum_aInd hBal, mul_div_cancel_left₀ _ hNne]
  have h1 : (∑ t : Fin (2 * N), aInd A t * (lamzR B * uCoord N t)) / (N : ℝ) = lamzR B * zOf N A := by
    have : ∀ t : Fin (2 * N), aInd A t * (lamzR B * uCoord N t) = lamzR B * (aInd A t * uCoord N t) := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, mul_div_assoc]; rfl
  have h2 : (∑ t : Fin (2 * N), aInd A t * ((1 / 2) * ∑ k ∈ Finset.range 12,
      (uR B k * Real.cos (omegaR k * uCoord N t) + vR B k * Real.sin (omegaR k * uCoord N t)))) / (N : ℝ) =
      ∑ k ∈ Finset.range 12, (uR B k * cOf N A k + vR B k * sOf N A k) := by
    simp_rw [show ∀ t : Fin (2 * N), aInd A t * ((1 / 2) * ∑ k ∈ Finset.range 12,
        (uR B k * Real.cos (omegaR k * uCoord N t) + vR B k * Real.sin (omegaR k * uCoord N t))) =
      ∑ k ∈ Finset.range 12,
        (uR B k * (aInd A t * Real.cos (omegaR k * uCoord N t)) +
         vR B k * (aInd A t * Real.sin (omegaR k * uCoord N t))) / 2 by
      intro t; rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        div_div, add_div, mul_div_assoc, mul_div_assoc]
    unfold cOf sOf; rfl
  rw [h0, h1, h2]

lemma dual_z_ineq (B : BoxCert) {N : ℕ} (hNpos : 0 < N)
    {A : Finset ℤ} (hIn : inBox B N A) :
    a2R B * ((2 : ℝ) / 3) -
      2 * ((B.a2p : ℝ) / (DC_val : ℝ)) * (((B.z0p : ℝ) + (B.z0n : ℝ)) / (DC_val : ℝ)) ^ 2 +
      2 * ((B.a2n : ℝ) / (DC_val : ℝ)) * ((B.z1 : ℝ) / (DC_val : ℝ)) * ((B.z2 : ℝ) / (DC_val : ℝ)) +
      ((B.mz1 : ℝ) / (DC_val : ℝ)) * ((B.z1 : ℝ) / (DC_val : ℝ)) -
      ((B.mz2 : ℝ) / (DC_val : ℝ)) * ((B.z2 : ℝ) / (DC_val : ℝ)) -
      ((B.a2p : ℝ) + (B.a2n : ℝ)) / (6 * (DC_val : ℝ)) / ((N : ℝ) ^ 2) ≤
    a1R B * (-2 * zOf N A) +
      a2R B * ((2 : ℝ) / 3 - 1 / (6 * (N : ℝ) ^ 2) + 2 * (zOf N A) ^ 2) -
      lamzR B * zOf N A := by
  have hNpos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hDC : (0 : ℝ) < (DC_val : ℝ) := by norm_num [DC_val]
  have hDCne : (DC_val : ℝ) ≠ 0 := ne_of_gt hDC
  obtain ⟨_, _, _, _, hz1, hz2⟩ := hIn
  set z1 := (B.z1 : ℝ) / (DC_val : ℝ)
  set z2 := (B.z2 : ℝ) / (DC_val : ℝ)
  set z0 := ((B.z0p : ℝ) - (B.z0n : ℝ)) / (DC_val : ℝ)
  set a2p := (B.a2p : ℝ) / (DC_val : ℝ)
  set a2n := (B.a2n : ℝ) / (DC_val : ℝ)
  set mz1 := (B.mz1 : ℝ) / (DC_val : ℝ)
  set mz2 := (B.mz2 : ℝ) / (DC_val : ℝ)
  set z := zOf N A
  have ha2_eq : a2R B = a2p - a2n := by unfold a2R; dsimp only [a2p, a2n]; ring
  have hlamz_eq : lamzR B = -2 * a1R B + 4 * a2p * z0 - 2 * a2n * (z1 + z2) - mz1 + mz2 := by
    unfold lamzR lamzPN a1R
    dsimp only [a2p, a2n, z0, z1, z2, mz1, mz2]
    push_cast; field_simp; ring
  have h1 : 0 ≤ 2 * a2p * (z - z0) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC))) (sq_nonneg _)
  have h2 : 0 ≤ 2 * a2n * ((z - z1) * (z2 - z)) :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)))
      (mul_nonneg (by linarith only [hz1]) (by linarith only [hz2]))
  have h3 : 0 ≤ mz1 * (z - z1) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)) (by linarith only [hz1])
  have h4 : 0 ≤ mz2 * (z2 - z) := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)) (by linarith only [hz2])
  have h5 : z0 ^ 2 ≤ (((B.z0p : ℝ) + (B.z0n : ℝ)) / (DC_val : ℝ)) ^ 2 := by
    dsimp only [z0]
    have hzp : (0 : ℝ) ≤ (B.z0p : ℝ) := Nat.cast_nonneg _
    have hzn : (0 : ℝ) ≤ (B.z0n : ℝ) := Nat.cast_nonneg _
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith only [hzp, hzn]) (sq_nonneg _)
  have h5' : 2 * a2p * z0 ^ 2 ≤ 2 * a2p * (((B.z0p : ℝ) + (B.z0n : ℝ)) / (DC_val : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left h5 (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDC)))
  have h6 : -(a2R B / (6 * (N : ℝ) ^ 2)) ≥ -(((B.a2p : ℝ) + (B.a2n : ℝ)) / (6 * (DC_val : ℝ)) / ((N : ℝ) ^ 2)) := by
    rw [ha2_eq]
    have hsub_le : a2p - a2n ≤ ((B.a2p : ℝ) + (B.a2n : ℝ)) / (DC_val : ℝ) := by
      dsimp only [a2p, a2n]
      have ha2n_nn : (0 : ℝ) ≤ (B.a2n : ℝ) := Nat.cast_nonneg _
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith only [ha2n_nn]) (le_of_lt hDC)
    have hden : 0 < 6 * (N : ℝ) ^ 2 := by nlinarith only [hNpos_r]
    have h7 : (a2p - a2n) / (6 * (N : ℝ) ^ 2) ≤ (((B.a2p : ℝ) + (B.a2n : ℝ)) / (DC_val : ℝ)) / (6 * (N : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hsub_le (le_of_lt hden)
    have h8 : (((B.a2p : ℝ) + (B.a2n : ℝ)) / (DC_val : ℝ)) / (6 * (N : ℝ) ^ 2) =
        ((B.a2p : ℝ) + (B.a2n : ℝ)) / (6 * (DC_val : ℝ)) / ((N : ℝ) ^ 2) := by ring
    linarith only [h7, h8]
  rw [hlamz_eq, ha2_eq]
  have halg : a1R B * (-2 * z) + (a2p - a2n) * ((2 : ℝ) / 3 - 1 / (6 * (N : ℝ) ^ 2) + 2 * z ^ 2) -
      (-2 * a1R B + 4 * a2p * z0 - 2 * a2n * (z1 + z2) - mz1 + mz2) * z =
      (a2p - a2n) * ((2 : ℝ) / 3) - 2 * a2p * z0 ^ 2 + 2 * a2n * z1 * z2 + mz1 * z1 - mz2 * z2 -
      (a2p - a2n) / (6 * (N : ℝ) ^ 2) +
      2 * a2p * (z - z0) ^ 2 + 2 * a2n * ((z - z1) * (z2 - z)) + mz1 * (z - z1) + mz2 * (z2 - z) := by ring
  rw [halg]
  rw [ha2_eq] at h6
  linarith only [h1, h2, h3, h4, h5', h6]

def sumIoddNat (B : BoxCert) : ℕ :=
  sum12Nat (fun k => match Nat.beq (k % 2) 0 with
    | true => absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0
    | false => 0)

lemma KB_eq_expanded (B : BoxCert) :
    KB B =
      a0R B + l0R B + a2R B * ((2 : ℝ) / 3) -
      2 * ((B.a2p : ℝ) / (DC_val : ℝ)) * (((B.z0p : ℝ) + (B.z0n : ℝ)) / (DC_val : ℝ)) ^ 2 +
      2 * ((B.a2n : ℝ) / (DC_val : ℝ)) * ((B.z1 : ℝ) / (DC_val : ℝ)) * ((B.z2 : ℝ) / (DC_val : ℝ)) +
      ((B.mz1 : ℝ) / (DC_val : ℝ)) * ((B.z1 : ℝ) / (DC_val : ℝ)) -
      ((B.mz2 : ℝ) / (DC_val : ℝ)) * ((B.z2 : ℝ) / (DC_val : ℝ)) +
      (2 * ((B.b2p : ℝ) / (DC_val : ℝ)) *
        (((B.p1 : ℝ) / (DC_val : ℝ)) * ((B.p2 : ℝ) / (DC_val : ℝ)) +
         (((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ)) * (((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ))) +
       ((B.mp1 : ℝ) / (DC_val : ℝ)) * ((B.p1 : ℝ) / (DC_val : ℝ)) -
       ((B.mp2 : ℝ) / (DC_val : ℝ)) * ((B.p2 : ℝ) / (DC_val : ℝ)) +
       ((B.mq1 : ℝ) / (DC_val : ℝ)) * (((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ)) -
       ((B.mq2 : ℝ) / (DC_val : ℝ)) * (((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ))) -
      (∑ k ∈ Finset.range 12,
        2 * ((B.bn.getD k 0 : ℝ) / (DC_val : ℝ)) *
          ((((B.c0p.getD k 0 : ℝ) + (B.c0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2 +
           (((B.s0p.getD k 0 : ℝ) + (B.s0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2)) -
      ((3 : ℝ) / 1000000) * ((sumIoddNat B : ℝ) / (DC_val : ℝ)) := by
  have hDC : (0 : ℝ) < (DC_val : ℝ) := by norm_num [DC_val]
  have hDCne : (DC_val : ℝ) ≠ 0 := ne_of_gt hDC
  have hKB_r : KB B =
      (10 * ((kNum3PN B).1 : ℝ) - (10 * ((kNum3PN B).2 : ℝ) + 9 * (sumIoddNat B : ℝ) * (DC_val : ℝ))) /
        (30 * (DC_val : ℝ) ^ 3) := rfl
  rw [hKB_r]
  unfold kNum3PN a0R l0R a2R
  rw [sum12Nat_eq]
  have hqsum : ((∑ k ∈ Finset.range 12,
      2 * B.bn.getD k 0 *
        ((B.c0p.getD k 0 + B.c0n.getD k 0) * (B.c0p.getD k 0 + B.c0n.getD k 0) +
         (B.s0p.getD k 0 + B.s0n.getD k 0) * (B.s0p.getD k 0 + B.s0n.getD k 0)) : ℕ) : ℝ) / ((DC_val : ℝ) ^ 3) =
      ∑ k ∈ Finset.range 12,
        2 * ((B.bn.getD k 0 : ℝ) / (DC_val : ℝ)) *
          ((((B.c0p.getD k 0 : ℝ) + (B.c0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2 +
           (((B.s0p.getD k 0 : ℝ) + (B.s0n.getD k 0 : ℝ)) / (DC_val : ℝ)) ^ 2) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; field_simp
  rw [← hqsum]
  push_cast
  norm_num [DC_val]; ring

end Erdos36
