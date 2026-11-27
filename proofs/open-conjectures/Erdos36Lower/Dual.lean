module

public import Erdos36Lower.DualA
public import Erdos36Lower.C2TrapU
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

private lemma overlap_le_card_left (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ A.card := by
  unfold Overlap
  rw [Finset.product_eq_sprod]
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_
  intro p₁ hp₁ p₂ hp₂ heq
  have h1 := (Finset.mem_filter.mp hp₁).2
  have h2 := (Finset.mem_filter.mp hp₂).2
  exact Prod.ext heq (by omega)

lemma maxOverlap_le_N {N : ℕ} {A B : Finset ℤ} (h : Balanced N A B) :
    MaxOverlap A B ≤ N := by
  obtain ⟨hAc, _, _, _, _⟩ := balanced_cards h
  unfold MaxOverlap
  exact ciSup_le fun k => (overlap_le_card_left A B k).trans (le_of_eq hAc)

private lemma Mk_le_maxOverlap (A B : Finset ℤ) (k : ℤ) : Mk A B k ≤ MaxOverlap A B := by
  unfold Mk MaxOverlap
  have hbdd : BddAbove (Set.range (Overlap A B)) :=
    ⟨A.card, by rintro _ ⟨j, rfl⟩; exact overlap_le_card_left A B j⟩
  exact le_ciSup hbdd (-k)

lemma box_cert_sound (B : BoxCert) (hB : BoxVerified B) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A Bset : Finset ℤ, Balanced N A Bset → inBox B N A →
      (19 : ℝ) / 50 ≤ (MaxOverlap A Bset : ℝ) / (N : ℝ) := by
  -- Extract head inequalities from checkBoxHead B = true
  have hhead := hB.head_ok
  unfold checkBoxHead at hhead
  simp only [Bool.and_eq_true] at hhead
  have hJQ_pos_nat : 0 < B.qChunks.sum := by
    have h1 : 1 ≤ B.qChunks.sum := Nat.le_of_ble_eq_true (show Nat.ble 1 B.qChunks.sum = true from hhead.1.2)
    omega
  have hJQ_pos : 0 < JQB B := by
    unfold JQB
    exact div_pos (Nat.cast_pos.mpr hJQ_pos_nat) (by norm_num [G_val, DC_val, SC_val])
  have hJP_nn : 0 ≤ JPB B := by
    unfold JPB
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num [G_val, DC_val, SC_val])
  have hmain_nat := Nat.le_of_ble_eq_true hhead.2
  have hmain_r : (38005 : ℝ) / 100000 * JQB B ≤ KB B - JPB B := by
    set sumIodd := sum12Nat (fun k => match Nat.beq (k % 2) 0 with
      | true => absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0
      | false => 0)
    have hmain_nat' : (10 * (kNum3PN B).2 + 9 * sumIodd * DC_val) * (4 * G_val * G_val * G_val * SC_val) +
        B.pChunks.sum * (30 * G_val * DC_val) + 38005 * B.qChunks.sum * (30 * DC_val) ≤
        10 * (kNum3PN B).1 * (4 * G_val * G_val * G_val * SC_val) := hmain_nat
    have hnat_r : ((10 * (kNum3PN B).2 + 9 * sumIodd * DC_val) * (4 * G_val * G_val * G_val * SC_val) +
        B.pChunks.sum * (30 * G_val * DC_val) + 38005 * B.qChunks.sum * (30 * DC_val) : ℝ) ≤
        (10 * (kNum3PN B).1 * (4 * G_val * G_val * G_val * SC_val) : ℝ) := by
      exact_mod_cast hmain_nat'
    have hKB_r : KB B = (10 * ((kNum3PN B).1 : ℝ) - (10 * ((kNum3PN B).2 : ℝ) + 9 * (sumIodd : ℝ) * (DC_val : ℝ))) /
        (30 * (DC_val : ℝ) ^ 3) := rfl
    rw [hKB_r]
    unfold JQB JPB
    have hden_pos : (0 : ℝ) < 30 * (DC_val : ℝ) ^ 3 * (4 * (G_val : ℝ) * (G_val : ℝ) * (G_val : ℝ) * (SC_val : ℝ)) := by
      norm_num [DC_val, G_val, SC_val]
    have hdiv := div_le_div_of_nonneg_right hnat_r (le_of_lt hden_pos)
    have hL : ((10 * ((kNum3PN B).2 : ℝ) + 9 * (sumIodd : ℝ) * (DC_val : ℝ)) *
          (4 * (G_val : ℝ) * (G_val : ℝ) * (G_val : ℝ) * (SC_val : ℝ)) +
        (B.pChunks.sum : ℝ) * (30 * (G_val : ℝ) * (DC_val : ℝ)) +
        38005 * (B.qChunks.sum : ℝ) * (30 * (DC_val : ℝ))) /
        (30 * (DC_val : ℝ) ^ 3 * (4 * (G_val : ℝ) * (G_val : ℝ) * (G_val : ℝ) * (SC_val : ℝ))) =
        (10 * ((kNum3PN B).2 : ℝ) + 9 * (sumIodd : ℝ) * (DC_val : ℝ)) / (30 * (DC_val : ℝ) ^ 3) +
        (B.pChunks.sum : ℝ) / (4 * (G_val : ℝ) ^ 2 * (DC_val : ℝ) ^ 2 * (SC_val : ℝ)) +
        (38005 : ℝ) / 100000 * ((B.qChunks.sum : ℝ) / (4 * (G_val : ℝ) ^ 3 * (DC_val : ℝ) * (SC_val : ℝ))) := by
      norm_num [DC_val, G_val, SC_val]; ring
    have hR : (10 * ((kNum3PN B).1 : ℝ) * (4 * (G_val : ℝ) * (G_val : ℝ) * (G_val : ℝ) * (SC_val : ℝ))) /
        (30 * (DC_val : ℝ) ^ 3 * (4 * (G_val : ℝ) * (G_val : ℝ) * (G_val : ℝ) * (SC_val : ℝ))) =
        (10 * ((kNum3PN B).1 : ℝ)) / (30 * (DC_val : ℝ) ^ 3) := by
      norm_num [DC_val, G_val, SC_val]; ring
    rw [hL, hR] at hdiv
    have hsub : (10 * ((kNum3PN B).1 : ℝ) - (10 * ((kNum3PN B).2 : ℝ) + 9 * (sumIodd : ℝ) * (DC_val : ℝ))) / (30 * (DC_val : ℝ) ^ 3) =
        (10 * ((kNum3PN B).1 : ℝ)) / (30 * (DC_val : ℝ) ^ 3) -
        (10 * ((kNum3PN B).2 : ℝ) + 9 * (sumIodd : ℝ) * (DC_val : ℝ)) / (30 * (DC_val : ℝ) ^ 3) := by ring
    linarith
  -- Compute box-only error constant E_tot
  set E_tot : ℝ := CErrB B + (2 * (G_val : ℝ) + (G_val : ℝ) ^ 2) * (JQB B + JPB B)
  have hCerr_nn : 0 ≤ CErrB B := by
    unfold CErrB
    exact add_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num [DC_val]))
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num [DC_val]))
  have hmargin : (0 : ℝ) < (5 : ℝ) / 100000 * JQB B := mul_pos (by norm_num) hJQ_pos
  obtain ⟨M0, hM0⟩ := exists_nat_gt (E_tot / ((5 : ℝ) / 100000 * JQB B))
  refine ⟨max (2 * G_val) (max M0 12), ?_⟩
  intro N hN A Bset hBal hIn
  have hNG : 2 * G_val ≤ N := le_trans (le_max_left _ _) hN
  have hNM0 : M0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN12 : 12 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : 0 < N := by omega
  have hNpos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hGpos : 0 < G_val := by decide
  -- Upper bound on Q sum via discrete_sum_pos_le_trap_x + jqNode_ge_real + qChunks_sum_eq
  obtain ⟨hL2Q_nn, Qf', Qf'', hQf, hQf', hQfL2⟩ := QFun_c2 B
  have hQ_ub : (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
      (Mk A Bset k : ℝ) * QFun B ((k : ℝ) / (N : ℝ))) / ((N : ℝ) ^ 2) ≤
      (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) := by
    have hpt : ∀ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
        (Mk A Bset k : ℝ) * QFun B ((k : ℝ) / (N : ℝ)) ≤
          (MaxOverlap A Bset : ℝ) * max (QFun B ((k : ℝ) / (N : ℝ))) 0 := by
      intro k _
      have h1 : (Mk A Bset k : ℝ) * QFun B ((k : ℝ) / (N : ℝ)) ≤ (Mk A Bset k : ℝ) * max (QFun B ((k : ℝ) / (N : ℝ))) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      have h2 : (Mk A Bset k : ℝ) ≤ (MaxOverlap A Bset : ℝ) := by exact_mod_cast Mk_le_maxOverlap A Bset k
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (le_max_right _ _))
    have htrap := discrete_sum_pos_le_trap_x hGpos hNG hL2Q_nn hQf hQf' hQfL2
    have hsum_jq : (1 / (2 * (G_val : ℝ))) * ∑ j ∈ Finset.range (4 * G_val + 1),
        (if j = 0 ∨ j = 4 * G_val then (1 : ℝ) else 2) *
          max (QFun B (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ)) + L2Q B / (8 * (G_val : ℝ) ^ 2)) 0 ≤ JQB B := by
      have h1 := Finset.sum_le_sum (s := Finset.range (4 * G_val + 1)) (fun j _ => jqNode_ge_real B hB j)
      rw [← Finset.sum_div, ← Nat.cast_sum, ← qChunks_sum_eq B hB] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num [G_val] : (0 : ℝ) ≤ 1 / (2 * (G_val : ℝ)))
      refine h2.trans_eq ?_
      unfold JQB; ring
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos_r
    have hfac_nn : 0 ≤ (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 := sq_nonneg _
    have hMO_nn : 0 ≤ (MaxOverlap A Bset : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos_r)
    calc (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
          (Mk A Bset k : ℝ) * QFun B ((k : ℝ) / (N : ℝ))) / ((N : ℝ) ^ 2)
        ≤ (∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
            (MaxOverlap A Bset : ℝ) * max (QFun B ((k : ℝ) / (N : ℝ))) 0) / ((N : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (le_of_lt hN2_pos)
      _ = ((MaxOverlap A Bset : ℝ) / (N : ℝ)) *
          ((1 / (N : ℝ)) * ∑ k ∈ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1),
            max (QFun B ((k : ℝ) / (N : ℝ))) 0) := by
          rw [← Finset.mul_sum]; field_simp
      _ ≤ ((MaxOverlap A Bset : ℝ) / (N : ℝ)) *
          ((1 + (G_val : ℝ) / (N : ℝ)) ^ 2 *
            ((1 / (2 * (G_val : ℝ))) * ∑ j ∈ Finset.range (4 * G_val + 1),
              (if j = 0 ∨ j = 4 * G_val then (1 : ℝ) else 2) *
                max (QFun B (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ)) + L2Q B / (8 * (G_val : ℝ) ^ 2)) 0)) := by
          rw [mul_assoc ((1 + (G_val : ℝ) / (N : ℝ)) ^ 2)] at htrap
          exact mul_le_mul_of_nonneg_left htrap hMO_nn
      _ ≤ ((MaxOverlap A Bset : ℝ) / (N : ℝ)) * ((1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * JQB B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_jq hfac_nn) hMO_nn
      _ = (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) := by ring
  -- Upper bound on P sum via discrete_sum_pos_le_trap_u + jpNode_ge_real + pChunks_sum_eq
  obtain ⟨hL2P_nn, Pf', Pf'', hPf, hPf', hPfL2⟩ := PFun_c2 B
  have hP_ub : (∑ t : Fin (2 * N), aInd A t * PFun B (uCoord N t)) / (N : ℝ) ≤
      (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * JPB B := by
    have hpt : ∀ t : Fin (2 * N), aInd A t * PFun B (uCoord N t) ≤ max (PFun B (uCoord N t)) 0 := by
      intro t; unfold aInd
      split_ifs
      · rw [one_mul]; exact le_max_left _ _
      · rw [zero_mul]; exact le_max_right _ _
    have htrap := discrete_sum_pos_le_trap_u hGpos hNG hL2P_nn hPf hPf' hPfL2
    have hsum_jp : (1 / (2 * (G_val : ℝ))) * ∑ j ∈ Finset.range (2 * G_val + 1),
        (if j = 0 ∨ j = 2 * G_val then (1 : ℝ) else 2) *
          max (PFun B (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ)) + L2P B / (8 * (G_val : ℝ) ^ 2)) 0 ≤ JPB B := by
      have h1 := Finset.sum_le_sum (s := Finset.range (2 * G_val + 1)) (fun j _ => jpNode_ge_real B hB j)
      rw [← Finset.sum_div, ← Nat.cast_sum, ← pChunks_sum_eq B hB] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num [G_val] : (0 : ℝ) ≤ 1 / (2 * (G_val : ℝ)))
      refine h2.trans_eq ?_
      unfold JPB; ring
    calc (∑ t : Fin (2 * N), aInd A t * PFun B (uCoord N t)) / (N : ℝ)
        ≤ (1 / (N : ℝ)) * ∑ t : Fin (2 * N), max (PFun B (uCoord N t)) 0 := by
          rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => hpt t) (le_of_lt hNpos_r)
      _ ≤ (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 *
          ((1 / (2 * (G_val : ℝ))) * ∑ j ∈ Finset.range (2 * G_val + 1),
            (if j = 0 ∨ j = 2 * G_val then (1 : ℝ) else 2) *
              max (PFun B (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ)) + L2P B / (8 * (G_val : ℝ) ^ 2)) 0) := by
          rw [← mul_assoc]; exact htrap
      _ ≤ (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * JPB B :=
          mul_le_mul_of_nonneg_left hsum_jp (sq_nonneg _)
  -- Combine dual lower bound + upper bounds!
  have hdual := dual_identity_lower_bound B hN12 hBal hIn
  have hcomb : KB B - CErrB B / ((N : ℝ) ^ 2) ≤
      (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * (JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) + JPB B) := by
    have : (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) +
        (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * JPB B =
        (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * (JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) + JPB B) := by ring
    linarith
  have hMO_le1 : (MaxOverlap A Bset : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos_r]
    exact_mod_cast maxOverlap_le_N hBal
  have hsum_le : JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) + JPB B ≤ JQB B + JPB B := by
    have : JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) ≤ JQB B * 1 :=
      mul_le_mul_of_nonneg_left hMO_le1 (le_of_lt hJQ_pos)
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN2_ge_N : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN1]
  have hfac_err : ((1 + (G_val : ℝ) / (N : ℝ)) ^ 2 - 1) *
      (JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) + JPB B) ≤
      (2 * (G_val : ℝ) + (G_val : ℝ) ^ 2) * (JQB B + JPB B) / (N : ℝ) := by
    have h1 : (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 - 1 = (2 * (G_val : ℝ) * (N : ℝ) + (G_val : ℝ) ^ 2) / ((N : ℝ) ^ 2) := by
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos_r
      field_simp; ring
    have h2 : (2 * (G_val : ℝ) * (N : ℝ) + (G_val : ℝ) ^ 2) / ((N : ℝ) ^ 2) ≤ (2 * (G_val : ℝ) + (G_val : ℝ) ^ 2) / (N : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hNpos_r) hNpos_r]
      nlinarith only [hN2_ge_N, sq_nonneg (G_val : ℝ)]
    have h3 : 0 ≤ (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 - 1 := by
      rw [h1]; exact div_nonneg (by nlinarith only [hNpos_r, Nat.cast_nonneg (α := ℝ) G_val, sq_nonneg (G_val : ℝ)]) (sq_nonneg _)
    calc ((1 + (G_val : ℝ) / (N : ℝ)) ^ 2 - 1) * (JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) + JPB B)
        ≤ ((1 + (G_val : ℝ) / (N : ℝ)) ^ 2 - 1) * (JQB B + JPB B) := mul_le_mul_of_nonneg_left hsum_le h3
      _ ≤ ((2 * (G_val : ℝ) + (G_val : ℝ) ^ 2) / (N : ℝ)) * (JQB B + JPB B) := by
          rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = (2 * (G_val : ℝ) + (G_val : ℝ) ^ 2) * (JQB B + JPB B) / (N : ℝ) := by ring
  have hCerr_le : CErrB B / ((N : ℝ) ^ 2) ≤ CErrB B / (N : ℝ) :=
    div_le_div_of_nonneg_left hCerr_nn hNpos_r hN2_ge_N
  have hEtot_le : E_tot / (N : ℝ) ≤ (5 : ℝ) / 100000 * JQB B := by
    have hNr_gt : E_tot / ((5 : ℝ) / 100000 * JQB B) < (N : ℝ) := lt_of_lt_of_le hM0 (by exact_mod_cast hNM0)
    rw [div_lt_iff₀ hmargin] at hNr_gt
    rw [div_le_iff₀ hNpos_r]
    linarith
  have hEtot_eq : E_tot / (N : ℝ) = CErrB B / (N : ℝ) + (2 * (G_val : ℝ) + (G_val : ℝ) ^ 2) * (JQB B + JPB B) / (N : ℝ) := by
    dsimp only [E_tot]; ring
  have hJQ_ineq : (19 : ℝ) / 50 * JQB B ≤ JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) := by
    have hsplit : (1 + (G_val : ℝ) / (N : ℝ)) ^ 2 * (JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) + JPB B) =
        JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) + JPB B +
        ((1 + (G_val : ℝ) / (N : ℝ)) ^ 2 - 1) * (JQB B * ((MaxOverlap A Bset : ℝ) / (N : ℝ)) + JPB B) := by ring
    linarith
  have hfin : (19 : ℝ) / 50 * JQB B ≤ ((MaxOverlap A Bset : ℝ) / (N : ℝ)) * JQB B := by linarith
  exact le_of_mul_le_mul_right hfin hJQ_pos


end Erdos36
