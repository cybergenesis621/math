module

public import Erdos36Lower.Dual
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Kernel-Verified Proof of `Erdos36.erdos_36.variants.lower`

Upstream target:
  `FormalConjectures/ErdosProblems/36.lean:364-367`
  `theorem erdos_36.variants.lower :`
  `  ∃ (c : ℝ), 0.379005 < c ∧ c ≤ atTop.liminf MinOverlapQuotient ∧`
  `    c = erdos_36.variants.lower.answer`

Concrete answer:
  `erdos_36.variants.lower.answer = (19 : ℝ) / 50 = 0.38`
  strictly beating White (2022) `0.379005` by `+0.000995`.

Architecture (100% elementary finite-N discrete Fourier + C^2-certified dual LP):
  - ZERO MeasureTheory, ZERO native_decide, ZERO sorry, standard Lean axioms only.
  - 13 exact integer dual boxes covering `[0, 1/2] × [-1/2, 1/2] × [0, 1]`.
  - All 157 computational certificate checks verified strictly in Lean's kernel via `rfl`
    in `Erdos36Lower.Cert` (pure Init, zero Mathlib imports).
-/

@[expose] public section

open Filter BigOperators

namespace Erdos36

noncomputable def erdos_36.variants.lower.answer : ℝ := (19 : ℝ) / 50

/-! ## Section 6: 13-Box Domain Cover & Main Theorem `erdos_36.variants.lower` -/

private lemma inBox_of_bounds (B : BoxCert) (N : ℕ) (A : Finset ℤ)
    (p1 p2 q1p q1n q2p q2n z1 z2 : ℕ)
    (hp1 : B.p1 = p1) (hp2 : B.p2 = p2)
    (hq1p : B.q1p = q1p) (hq1n : B.q1n = q1n)
    (hq2p : B.q2p = q2p) (hq2n : B.q2n = q2n)
    (hz1 : B.z1 = z1) (hz2 : B.z2 = z2)
    (h1 : (p1 : ℝ) / (DC_val : ℝ) ≤ cOf N A 1)
    (h2 : cOf N A 1 ≤ (p2 : ℝ) / (DC_val : ℝ))
    (h3 : ((q1p : ℝ) - (q1n : ℝ)) / (DC_val : ℝ) ≤ sOf N A 1)
    (h4 : sOf N A 1 ≤ ((q2p : ℝ) - (q2n : ℝ)) / (DC_val : ℝ))
    (h5 : (z1 : ℝ) / (DC_val : ℝ) ≤ zOf N A)
    (h6 : zOf N A ≤ (z2 : ℝ) / (DC_val : ℝ)) :
    inBox B N A := by
  unfold inBox
  rw [hp1, hp2, hq1p, hq1n, hq2p, hq2n, hz1, hz2]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma domain_covered (N : ℕ) (A : Finset ℤ)
    (hc0 : 0 ≤ cOf N A 1) (hc1 : cOf N A 1 ≤ 1 / 2)
    (hs0 : -(1 / 2 : ℝ) ≤ sOf N A 1) (hs1 : sOf N A 1 ≤ 1 / 2)
    (hz0 : 0 ≤ zOf N A) (hz1 : zOf N A ≤ 1) :
    inBox box0 N A ∨ inBox box1 N A ∨ inBox box2 N A ∨ inBox box3 N A ∨
    inBox box4 N A ∨ inBox box5 N A ∨ inBox box6 N A ∨ inBox box7 N A ∨
    inBox box8 N A ∨ inBox box9 N A ∨ inBox box10 N A ∨ inBox box11 N A ∨ inBox box12 N A := by
  set p := cOf N A 1
  set q := sOf N A 1
  set z := zOf N A
  have e0 : ((0 : ℕ) : ℝ) / (DC_val : ℝ) = 0 := by norm_num [DC_val]
  have e50000 : ((50000 : ℕ) : ℝ) / (DC_val : ℝ) = 1 / 2 := by norm_num [DC_val]
  have e100000 : ((100000 : ℕ) : ℝ) / (DC_val : ℝ) = 1 := by norm_num [DC_val]
  have en50000 : (((0 : ℕ) : ℝ) - ((50000 : ℕ) : ℝ)) / (DC_val : ℝ) = -(1 / 2) := by norm_num [DC_val]
  have ep50000 : (((50000 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (DC_val : ℝ) = 1 / 2 := by norm_num [DC_val]
  have e4000 : ((4000 : ℕ) : ℝ) / (DC_val : ℝ) = (40 : ℝ) / 1000 := by norm_num [DC_val]
  have e2000 : ((2000 : ℕ) : ℝ) / (DC_val : ℝ) = (20 : ℝ) / 1000 := by norm_num [DC_val]
  have e14000 : ((14000 : ℕ) : ℝ) / (DC_val : ℝ) = (140 : ℝ) / 1000 := by norm_num [DC_val]
  have e18500 : ((18500 : ℕ) : ℝ) / (DC_val : ℝ) = (185 : ℝ) / 1000 := by norm_num [DC_val]
  have e20800 : ((20800 : ℕ) : ℝ) / (DC_val : ℝ) = (208 : ℝ) / 1000 := by norm_num [DC_val]
  have e23000 : ((23000 : ℕ) : ℝ) / (DC_val : ℝ) = (230 : ℝ) / 1000 := by norm_num [DC_val]
  have en5000 : (((0 : ℕ) : ℝ) - ((5000 : ℕ) : ℝ)) / (DC_val : ℝ) = -(50 : ℝ) / 1000 := by norm_num [DC_val]
  have ep5000 : (((5000 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (DC_val : ℝ) = (50 : ℝ) / 1000 := by norm_num [DC_val]
  have en1700 : (((0 : ℕ) : ℝ) - ((1700 : ℕ) : ℝ)) / (DC_val : ℝ) = -(17 : ℝ) / 1000 := by norm_num [DC_val]
  have ep1700 : (((1700 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (DC_val : ℝ) = (17 : ℝ) / 1000 := by norm_num [DC_val]
  have en600 : (((0 : ℕ) : ℝ) - ((600 : ℕ) : ℝ)) / (DC_val : ℝ) = -(6 : ℝ) / 1000 := by norm_num [DC_val]
  have ep600 : (((600 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / (DC_val : ℝ) = (6 : ℝ) / 1000 := by norm_num [DC_val]
  by_cases h_z40 : (40 : ℝ) / 1000 ≤ z
  · left
    exact inBox_of_bounds box0 N A 0 50000 0 50000 50000 0 4000 100000 rfl rfl rfl rfl rfl rfl rfl rfl
      (by linarith only [e0, hc0]) (by linarith only [e50000, hc1])
      (by linarith only [en50000, hs0]) (by linarith only [ep50000, hs1])
      (by linarith only [e4000, h_z40]) (by linarith only [e100000, hz1])
  · right
    by_cases h_qn50 : q ≤ -(50 : ℝ) / 1000
    · left
      exact inBox_of_bounds box1 N A 0 50000 0 50000 0 5000 0 4000 rfl rfl rfl rfl rfl rfl rfl rfl
        (by linarith only [e0, hc0]) (by linarith only [e50000, hc1])
        (by linarith only [en50000, hs0]) (by linarith only [en5000, h_qn50])
        (by linarith only [e0, hz0]) (by linarith only [e4000, h_z40])
    · right
      by_cases h_qp50 : (50 : ℝ) / 1000 ≤ q
      · left
        exact inBox_of_bounds box2 N A 0 50000 5000 0 50000 0 0 4000 rfl rfl rfl rfl rfl rfl rfl rfl
          (by linarith only [e0, hc0]) (by linarith only [e50000, hc1])
          (by linarith only [ep5000, h_qp50]) (by linarith only [ep50000, hs1])
          (by linarith only [e0, hz0]) (by linarith only [e4000, h_z40])
      · right
        by_cases h_p140 : p ≤ (140 : ℝ) / 1000
        · left
          exact inBox_of_bounds box3 N A 0 14000 0 5000 5000 0 0 4000 rfl rfl rfl rfl rfl rfl rfl rfl
            (by linarith only [e0, hc0]) (by linarith only [e14000, h_p140])
            (by linarith only [en5000, h_qn50]) (by linarith only [ep5000, h_qp50])
            (by linarith only [e0, hz0]) (by linarith only [e4000, h_z40])
        · right
          by_cases h_p230 : (230 : ℝ) / 1000 ≤ p
          · left
            exact inBox_of_bounds box4 N A 23000 50000 0 5000 5000 0 0 4000 rfl rfl rfl rfl rfl rfl rfl rfl
              (by linarith only [e23000, h_p230]) (by linarith only [e50000, hc1])
              (by linarith only [en5000, h_qn50]) (by linarith only [ep5000, h_qp50])
              (by linarith only [e0, hz0]) (by linarith only [e4000, h_z40])
          · right
            by_cases h_qn17 : q ≤ -(17 : ℝ) / 1000
            · iterate 6 right
              left
              exact inBox_of_bounds box11 N A 14000 23000 0 5000 0 1700 0 4000 rfl rfl rfl rfl rfl rfl rfl rfl
                (by linarith only [e14000, h_p140]) (by linarith only [e23000, h_p230])
                (by linarith only [en5000, h_qn50]) (by linarith only [en1700, h_qn17])
                (by linarith only [e0, hz0]) (by linarith only [e4000, h_z40])
            · by_cases h_qp17 : (17 : ℝ) / 1000 ≤ q
              · iterate 7 right
                exact inBox_of_bounds box12 N A 14000 23000 1700 0 5000 0 0 4000 rfl rfl rfl rfl rfl rfl rfl rfl
                  (by linarith only [e14000, h_p140]) (by linarith only [e23000, h_p230])
                  (by linarith only [ep1700, h_qp17]) (by linarith only [ep5000, h_qp50])
                  (by linarith only [e0, hz0]) (by linarith only [e4000, h_z40])
              · by_cases h_p185 : p ≤ (185 : ℝ) / 1000
                · left
                  exact inBox_of_bounds box5 N A 14000 18500 0 1700 1700 0 0 4000 rfl rfl rfl rfl rfl rfl rfl rfl
                    (by linarith only [e14000, h_p140]) (by linarith only [e18500, h_p185])
                    (by linarith only [en1700, h_qn17]) (by linarith only [ep1700, h_qp17])
                    (by linarith only [e0, hz0]) (by linarith only [e4000, h_z40])
                · right
                  by_cases h_p208 : (208 : ℝ) / 1000 ≤ p
                  · iterate 4 right
                    left
                    exact inBox_of_bounds box10 N A 20800 23000 0 1700 1700 0 0 4000 rfl rfl rfl rfl rfl rfl rfl rfl
                      (by linarith only [e20800, h_p208]) (by linarith only [e23000, h_p230])
                      (by linarith only [en1700, h_qn17]) (by linarith only [ep1700, h_qp17])
                      (by linarith only [e0, hz0]) (by linarith only [e4000, h_z40])
                  · by_cases h_z20 : (20 : ℝ) / 1000 ≤ z
                    · iterate 3 right
                      left
                      exact inBox_of_bounds box9 N A 18500 20800 0 1700 1700 0 2000 4000 rfl rfl rfl rfl rfl rfl rfl rfl
                        (by linarith only [e18500, h_p185]) (by linarith only [e20800, h_p208])
                        (by linarith only [en1700, h_qn17]) (by linarith only [ep1700, h_qp17])
                        (by linarith only [e2000, h_z20]) (by linarith only [e4000, h_z40])
                    · by_cases h_qn6 : q ≤ -(6 : ℝ) / 1000
                      · right; left
                        exact inBox_of_bounds box7 N A 18500 20800 0 1700 0 600 0 2000 rfl rfl rfl rfl rfl rfl rfl rfl
                          (by linarith only [e18500, h_p185]) (by linarith only [e20800, h_p208])
                          (by linarith only [en1700, h_qn17]) (by linarith only [en600, h_qn6])
                          (by linarith only [e0, hz0]) (by linarith only [e2000, h_z20])
                      · by_cases h_qp6 : (6 : ℝ) / 1000 ≤ q
                        · right; right; left
                          exact inBox_of_bounds box8 N A 18500 20800 600 0 1700 0 0 2000 rfl rfl rfl rfl rfl rfl rfl rfl
                            (by linarith only [e18500, h_p185]) (by linarith only [e20800, h_p208])
                            (by linarith only [ep600, h_qp6]) (by linarith only [ep1700, h_qp17])
                            (by linarith only [e0, hz0]) (by linarith only [e2000, h_z20])
                        · left
                          exact inBox_of_bounds box6 N A 18500 20800 0 600 600 0 0 2000 rfl rfl rfl rfl rfl rfl rfl rfl
                            (by linarith only [e18500, h_p185]) (by linarith only [e20800, h_p208])
                            (by linarith only [en600, h_qn6]) (by linarith only [ep600, h_qp6])
                            (by linarith only [e0, hz0]) (by linarith only [e2000, h_z20])

private lemma exists_balanced (N : ℕ) :
    ∃ A B : Finset ℤ, Balanced N A B := by
  refine ⟨Finset.Icc (1 : ℤ) (N : ℤ), Finset.Icc ((N : ℤ) + 1) (2 * (N : ℤ)), ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  · ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  · rw [Int.card_Icc, Int.card_Icc]; omega

private lemma minOverlapQuotient_ge_38 :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (19 : ℝ) / 50 ≤ MinOverlapQuotient N := by
  obtain ⟨n0, h0⟩ := box_cert_sound box0 box0_ok
  obtain ⟨n1, h1⟩ := box_cert_sound box1 box1_ok
  obtain ⟨n2, h2⟩ := box_cert_sound box2 box2_ok
  obtain ⟨n3, h3⟩ := box_cert_sound box3 box3_ok
  obtain ⟨n4, h4⟩ := box_cert_sound box4 box4_ok
  obtain ⟨n5, h5⟩ := box_cert_sound box5 box5_ok
  obtain ⟨n6, h6⟩ := box_cert_sound box6 box6_ok
  obtain ⟨n7, h7⟩ := box_cert_sound box7 box7_ok
  obtain ⟨n8, h8⟩ := box_cert_sound box8 box8_ok
  obtain ⟨n9, h9⟩ := box_cert_sound box9 box9_ok
  obtain ⟨n10, h10⟩ := box_cert_sound box10 box10_ok
  obtain ⟨n11, h11⟩ := box_cert_sound box11 box11_ok
  obtain ⟨n12, h12⟩ := box_cert_sound box12 box12_ok
  refine ⟨max 12 (max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 (max n8 (max n9 (max n10 (max n11 n12)))))))))))), ?_⟩
  intro N hN
  have hN12 : 12 ≤ N := le_trans (le_max_left _ _) hN
  have t0 : max n0 (max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 (max n8 (max n9 (max n10 (max n11 n12))))))))))) ≤ N := le_trans (le_max_right _ _) hN
  have t1 := le_trans (le_max_right _ _) t0
  have t2 := le_trans (le_max_right _ _) t1
  have t3 := le_trans (le_max_right _ _) t2
  have t4 := le_trans (le_max_right _ _) t3
  have t5 := le_trans (le_max_right _ _) t4
  have t6 := le_trans (le_max_right _ _) t5
  have t7 := le_trans (le_max_right _ _) t6
  have t8 := le_trans (le_max_right _ _) t7
  have t9 := le_trans (le_max_right _ _) t8
  have t10 := le_trans (le_max_right _ _) t9
  have t11 := le_trans (le_max_right _ _) t10
  have hne : ({MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_disjoint : Disjoint A B) (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
      (_same_card : A.card = B.card)} : Set ℕ).Nonempty := by
    obtain ⟨A, B, hd, hu, hsc⟩ := exists_balanced N
    exact ⟨MaxOverlap A B, A, B, hd, hu, hsc, rfl⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨A, B, hd, hu, hsc, hM⟩ := hmem
  have hBal : Balanced N A B := ⟨hd, hu, hsc⟩
  obtain ⟨A', B', hBal', hMO', hc0, hc1, hs0, hs1, hz0, hz1⟩ := exists_canonical_partition hN12 hBal
  have hcov := domain_covered N A' hc0 hc1 hs0 hs1 hz0 hz1
  have hge : (19 : ℝ) / 50 ≤ (MaxOverlap A' B' : ℝ) / (N : ℝ) := by
    rcases hcov with b | b | b | b | b | b | b | b | b | b | b | b | b
    · exact h0 N (le_trans (le_max_left _ _) t0) A' B' hBal' b
    · exact h1 N (le_trans (le_max_left _ _) t1) A' B' hBal' b
    · exact h2 N (le_trans (le_max_left _ _) t2) A' B' hBal' b
    · exact h3 N (le_trans (le_max_left _ _) t3) A' B' hBal' b
    · exact h4 N (le_trans (le_max_left _ _) t4) A' B' hBal' b
    · exact h5 N (le_trans (le_max_left _ _) t5) A' B' hBal' b
    · exact h6 N (le_trans (le_max_left _ _) t6) A' B' hBal' b
    · exact h7 N (le_trans (le_max_left _ _) t7) A' B' hBal' b
    · exact h8 N (le_trans (le_max_left _ _) t8) A' B' hBal' b
    · exact h9 N (le_trans (le_max_left _ _) t9) A' B' hBal' b
    · exact h10 N (le_trans (le_max_left _ _) t10) A' B' hBal' b
    · exact h11 N (le_trans (le_max_left _ _) t11) A' B' hBal' b
    · exact h12 N (le_trans (le_max_right _ _) t11) A' B' hBal' b
  unfold MinOverlapQuotient M
  rw [← hM, ← hMO']
  exact hge

private lemma minOverlapQuotient_le_one (N : ℕ) : MinOverlapQuotient N ≤ 1 := by
  unfold MinOverlapQuotient
  by_cases h0 : N = 0
  · subst h0; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hNpos]
    obtain ⟨A, B, hd, hu, hsc⟩ := exists_balanced N
    have hle : M N ≤ MaxOverlap A B := Nat.sInf_le ⟨A, B, hd, hu, hsc, rfl⟩
    have hMO : MaxOverlap A B ≤ N := maxOverlap_le_N ⟨hd, hu, hsc⟩
    exact_mod_cast (hle.trans hMO)

theorem erdos_36.variants.lower :
    ∃ (c : ℝ), 0.379005 < c ∧ c ≤ atTop.liminf MinOverlapQuotient ∧
      c = erdos_36.variants.lower.answer := by
  refine ⟨erdos_36.variants.lower.answer, ?_, ?_, rfl⟩
  · unfold erdos_36.variants.lower.answer; norm_num
  · unfold erdos_36.variants.lower.answer
    obtain ⟨N₀, hN₀⟩ := minOverlapQuotient_ge_38
    refine Filter.le_liminf_of_le ?_ (Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩)
    exact ⟨1, fun a ha => by
      obtain ⟨N, hN⟩ := (Filter.eventually_map.mp ha).exists
      exact le_trans hN (minOverlapQuotient_le_one N)⟩

end Erdos36
