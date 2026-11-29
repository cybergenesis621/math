/-
  Erdős #128 Pure Lean 4 Certificate: Complete Pure-Kernel HI Branch Theorem!
  Proves `hi_branch_impossible`: NO finite triangle-free graph `G` with `Delta(G) ≥ 91/250`
  can violate `12500 * dirEdges n adj S ≤ 2 * 329 * n^2` for all half-subsets `S`.
  ZERO Mathlib, ZERO sorry, ZERO native_decide, ZERO custom axioms!
-/

import NutzV9_Types
import NutzV9_FiniteReduction
import NutzV9_Symmetry
import NutzV9_CanonFast
import NutzV9_PSD
import NutzV9_HiCertData
import NutzV9_HiCanon
import NutzV9_HiGram
import NutzV9_HiEval
import NutzV9_HiModels

namespace NutzV9.HiProof

open NutzV9 NutzV9.Finite NutzV9.Symmetry NutzV9.Fast NutzV9.PSD
open NutzV9.HiCertData NutzV9.HiCanon NutzV9.HiGram NutzV9.HiEval NutzV9.HiModels

/-! ### 1. Nested 5-Tuple Sum Unrolling & `countTrue` Helpers -/

private theorem sumTuple5_eq {n : Nat} (g : Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumTuple 5 n (fun t => g (t 0) (t 1) (t 2) (t 3) (t 4)) =
    finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
      g u a1 a2 x y := by
  rfl

private theorem countTrue_compl {n : Nat} (P : Fin n → Bool) :
    (countTrue n (fun v => !P v) : Int) = (n : Int) - (countTrue n P : Int) := by
  rw [← finSum_bool_eq_countTrue, ← finSum_bool_eq_countTrue]
  have h : ∀ v : Fin n, b2i (!P v) = 1 - b2i (P v) := fun v => by cases P v <;> rfl
  rw [finSum_congr h, finSum_sub, finSum_const, Int.mul_one]

private theorem countTrue_eq_deg {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) :
    countTrue n (fun v => adj u v) = deg n adj u := rfl

private theorem finSum_b2i_deg {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) :
    finSum n (fun v => b2i (adj u v)) = (deg n adj u : Int) := by
  rw [finSum_bool_eq_countTrue]; rfl

private theorem countTrue_le_of_imp {n : Nat} (P Q : Fin n → Bool) (h : ∀ v, P v = true → Q v = true) :
    countTrue n P ≤ countTrue n Q := by
  have hle : (countTrue n P : Int) ≤ (countTrue n Q : Int) := by
    rw [← finSum_bool_eq_countTrue, ← finSum_bool_eq_countTrue]
    apply finSum_le; intro v
    cases hPv : P v
    · cases Q v <;> simp [b2i]
    · rw [h v hPv]; simp [b2i]
  omega

private theorem countTrue_union_ge {n : Nat} (P Q R : Fin n → Bool)
    (h : ∀ v, R v = true → P v = true ∨ Q v = true) :
    countTrue n R ≤ countTrue n P + countTrue n Q := by
  have hle : (countTrue n R : Int) ≤ (countTrue n P : Int) + (countTrue n Q : Int) := by
    rw [← finSum_bool_eq_countTrue, ← finSum_bool_eq_countTrue, ← finSum_bool_eq_countTrue, ← finSum_add]
    apply finSum_le; intro v
    cases hRv : R v
    · cases P v <;> cases Q v <;> simp [b2i]
    · rcases h v hRv with hP | hQ
      · rw [hP]; cases Q v <;> simp [b2i]
      · rw [hQ]; cases P v <;> simp [b2i]
  omega

/-! ### 2. The 4 Reusable HI Policy Sum Non-Negativity Lemmas -/

private theorem hi_unif_sum_nonneg {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w) :
    0 ≤ finSum n (fun x => finSum n (fun y => unifHiInt (adj x y))) := by
  have h := sound_uniform_half (B_num := 329) (B_den := 12500) hfrac
  have hq : quadInt n adj (fun _ => 1) = finSum n (fun x => finSum n (fun y => b2i (adj x y))) := by
    unfold quadInt; exact finSum_congr fun x => finSum_congr fun y => by simp
  have hexp : finSum n (fun x => finSum n (fun y => unifHiInt (adj x y))) =
      37500 * quadInt n adj (fun _ => 1) - 7896 * ((n : Int) * (n : Int)) := by
    rw [hq]
    have hpt : ∀ x y : Fin n, unifHiInt (adj x y) = 37500 * b2i (adj x y) - 7896 := fun x y => by
      unfold unifHiInt; omega
    rw [finSum_congr (fun x => by
      rw [finSum_congr (fun y => hpt x y), finSum_sub, finSum_mul_left, finSum_const])]
    rw [finSum_sub, finSum_mul_left, finSum_const]
    have hre : (n : Int) * ((n : Int) * 7896) = 7896 * ((n : Int) * (n : Int)) := by ac_rfl
    rw [hre]
  rw [hexp]
  have hre2 : 8 * 329 * (n : Int) * (n : Int) = 2632 * ((n : Int) * (n : Int)) := by
    have : (8 : Int) * 329 = 2632 := rfl
    calc 8 * 329 * (n : Int) * (n : Int) = (8 * 329) * ((n : Int) * (n : Int)) := by ac_rfl
      _ = 2632 * ((n : Int) * (n : Int)) := by rw [this]
  omega

private theorem hi_exact4s2_sum_nonneg {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w)
    (S : Fin n → Bool) (hS : n ≤ 2 * countTrue n S) :
    0 ≤ finSum n (fun x => finSum n (fun y => exact4s2HiInt (S x) (S y) (adj x y))) := by
  have h := sound_exact_4s2 hn (B_num := 329) (B_den := 12500) hfrac S hS
  have hde := dirEdges_eq_finSum n adj S
  unfold quadInt at hde
  have hs : finSum n (fun x => finSum n (fun y => b2i (S x) * b2i (S y))) =
      (countTrue n S : Int) * (countTrue n S : Int) := by
    rw [finSum_congr (fun x => finSum_mul_left (b2i (S x)) (fun y => b2i (S y))),
        finSum_mul_right, finSum_bool_eq_countTrue]
  have hpt : ∀ x y : Fin n, exact4s2HiInt (S x) (S y) (adj x y) =
      150000 * (b2i (adj x y) * b2i (S x) * b2i (S y)) - 31584 * (b2i (S x) * b2i (S y)) := fun x y => by
    unfold exact4s2HiInt; cases S x <;> cases S y <;> cases adj x y <;> rfl
  rw [finSum_congr (fun x => by
    rw [finSum_congr (fun y => hpt x y), finSum_sub, finSum_mul_left, finSum_mul_left]),
    finSum_sub, finSum_mul_left, finSum_mul_left, ← hde, hs]
  have h12a : (150000 : Int) * (dirEdges n adj S : Int) = 12 * (12500 * (dirEdges n adj S : Int)) := by omega
  have h12b : (31584 : Int) * ((countTrue n S : Int) * (countTrue n S : Int)) =
      12 * (8 * 329 * (countTrue n S : Int) * (countTrue n S : Int)) := by
    have : (31584 : Int) = 12 * (8 * 329) := rfl
    calc 31584 * ((countTrue n S : Int) * (countTrue n S : Int))
      _ = (12 * (8 * 329)) * ((countTrue n S : Int) * (countTrue n S : Int)) := by rw [this]
      _ = 12 * (8 * 329 * (countTrue n S : Int) * (countTrue n S : Int)) := by ac_rfl
  omega

private theorem hi_pad_sum_nonneg {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (hdeg : ∀ u : Fin n, 2 * (deg n adj u : Int) ≤ 1 * (n : Int))
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w)
    (S : Fin n → Bool) :
    0 ≤ finSum n (fun x => finSum n (fun y => padHiInt (S x) (S y) (adj x y))) := by
  have h := sound_pad_4s2 hn hsym (B_num := 329) (B_den := 12500)
    (d0_num := 1) (d0_den := 2) (eps_num := 3) (eps_den := 100)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hdeg hfrac S
  dsimp only at h
  let s : Int := countTrue n S
  let δ2 : Int := (n : Int) - 2 * s
  have hde := dirEdges_eq_finSum n adj S
  unfold quadInt at hde
  have hsum_d : finSum n (fun x => 1 - 2 * b2i (S x)) = δ2 := by
    rw [finSum_sub, finSum_const, finSum_mul_left, finSum_bool_eq_countTrue, Int.mul_one]
  have hs2 : finSum n (fun x => finSum n (fun y => b2i (S x) * b2i (S y))) = s * s := by
    rw [finSum_congr (fun x => finSum_mul_left (b2i (S x)) (fun y => b2i (S y))),
        finSum_mul_right, finSum_bool_eq_countTrue]
  have hd2 : finSum n (fun x => finSum n (fun y => (1 - 2 * b2i (S x)) * (1 - 2 * b2i (S y)))) = δ2 * δ2 := by
    rw [finSum_congr (fun x => finSum_mul_left (1 - 2 * b2i (S x)) (fun y => 1 - 2 * b2i (S y))),
        finSum_mul_right, hsum_d]
  have hd1 : finSum n (fun x => finSum n (fun y => (1 - 2 * b2i (S x)) + (1 - 2 * b2i (S y)))) = 2 * (n : Int) * δ2 := by
    rw [finSum_congr (fun x => by rw [finSum_add, finSum_const, hsum_d]),
        finSum_add, finSum_mul_left, hsum_d, finSum_const]
    rw [Int.mul_assoc]; omega
  have h1 : finSum n (fun x => finSum n (fun y => (1 : Int))) = (n : Int) * (n : Int) := by
    rw [finSum_congr (fun _ => by rw [finSum_const, Int.mul_one]), finSum_const]
  have hpt : ∀ x y : Fin n, padHiInt (S x) (S y) (adj x y) =
      150000 * (b2i (adj x y) * b2i (S x) * b2i (S y)) +
      312500 * ((1 - 2 * b2i (S x)) * (1 - 2 * b2i (S y))) +
      1125 +
      18750 * ((1 - 2 * b2i (S x)) + (1 - 2 * b2i (S y))) -
      31584 * (b2i (S x) * b2i (S y)) := fun x y => by
    unfold padHiInt; cases S x <;> cases S y <;> cases adj x y <;> rfl
  rw [finSum_congr (fun x => by
    rw [finSum_congr (fun y => hpt x y), finSum_sub, finSum_add, finSum_add, finSum_add,
        finSum_mul_left 150000, finSum_mul_left 312500, finSum_const, finSum_mul_left 18750, finSum_mul_left 31584])]
  rw [finSum_sub, finSum_add, finSum_add, finSum_add,
      finSum_mul_left 150000, finSum_mul_left 312500, finSum_const, finSum_mul_left 18750, finSum_mul_left 31584,
      ← hde, hd2, hd1, hs2]
  have h1125 : (n : Int) * ((n : Int) * 1125) = 1125 * ((n : Int) * (n : Int)) := by ac_rfl
  rw [h1125]
  have heq_l : 64 * 329 * 2 * 3 * 100 * s * s = 400 * (31584 * (s * s)) := by
    have : (64 : Int) * 329 * 2 * 3 * 100 = 400 * 31584 := rfl
    calc 64 * 329 * 2 * 3 * 100 * s * s
      _ = (64 * 329 * 2 * 3 * 100) * (s * s) := by ac_rfl
      _ = (400 * 31584) * (s * s) := by rw [this]
      _ = 400 * (31584 * (s * s)) := by ac_rfl
  have heq_r : 12500 * (8 * 2 * 3 * 100 * (dirEdges n adj S : Int) +
      1 * (100 * 100 * δ2 * δ2 + 4 * 3 * 3 * (n : Int) * (n : Int) + 4 * 3 * 100 * (n : Int) * δ2)) =
      400 * (150000 * (dirEdges n adj S : Int) + 312500 * (δ2 * δ2) + 1125 * ((n : Int) * (n : Int)) +
             18750 * (2 * (n : Int) * δ2)) := by
    have c1 : (12500 : Int) * (8 * 2 * 3 * 100) = 400 * 150000 := rfl
    have c2 : (12500 : Int) * (100 * 100) = 400 * 312500 := rfl
    have c3 : (12500 : Int) * (4 * 3 * 3) = 400 * 1125 := rfl
    have c4 : (12500 : Int) * (4 * 3 * 100) = 400 * (18750 * 2) := rfl
    rw [Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : 12500 * (8 * 2 * 3 * 100 * (dirEdges n adj S : Int)) = 400 * (150000 * (dirEdges n adj S : Int)) := by
      calc _ = (12500 * (8 * 2 * 3 * 100)) * (dirEdges n adj S : Int) := by ac_rfl
        _ = (400 * 150000) * (dirEdges n adj S : Int) := by rw [c1]
        _ = _ := by ac_rfl
    have t2 : 12500 * (100 * 100 * δ2 * δ2) = 400 * (312500 * (δ2 * δ2)) := by
      calc _ = (12500 * (100 * 100)) * (δ2 * δ2) := by ac_rfl
        _ = (400 * 312500) * (δ2 * δ2) := by rw [c2]
        _ = _ := by ac_rfl
    have t3 : 12500 * (4 * 3 * 3 * (n : Int) * (n : Int)) = 400 * (1125 * ((n : Int) * (n : Int))) := by
      calc _ = (12500 * (4 * 3 * 3)) * ((n : Int) * (n : Int)) := by ac_rfl
        _ = (400 * 1125) * ((n : Int) * (n : Int)) := by rw [c3]
        _ = _ := by ac_rfl
    have t4 : 12500 * (4 * 3 * 100 * (n : Int) * δ2) = 400 * (18750 * (2 * (n : Int) * δ2)) := by
      calc _ = (12500 * (4 * 3 * 100)) * ((n : Int) * δ2) := by ac_rfl
        _ = (400 * (18750 * 2)) * ((n : Int) * δ2) := by rw [c4]
        _ = _ := by ac_rfl
    rw [t1, t2, t3, t4, Int.mul_add, Int.mul_add, Int.mul_add]; omega
  change 64 * 329 * 2 * 3 * 100 * s * s ≤
      12500 * (8 * 2 * 3 * 100 * (dirEdges n adj S : Int) +
        1 * (100 * 100 * δ2 * δ2 + 4 * 3 * 3 * (n : Int) * (n : Int) + 4 * 3 * 100 * (n : Int) * δ2)) at h
  omega

private theorem mul3_dist (K W A B C X Y Z : Int) :
    K * (A * X + B * Y + C * Z) - W * X =
    (K * A - W) * X + (K * B) * Y + (K * C) * Z := by
  rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_assoc K A X, Int.mul_assoc K B Y, Int.mul_assoc K C Z]; omega

private theorem mul3_dist_hi (A B C X Y Z : Int) :
    125 * (300 * (A * X + B * Y + C * Z)) - 7896 * X =
    (37500 * A - 7896) * X + (37500 * B) * Y + (37500 * C) * Z := by
  rw [← Int.mul_assoc 125 300]
  exact mul3_dist 37500 7896 A B C X Y Z

private theorem hi_tau_sum_nonneg {n : Nat} {adj : Fin n → Fin n → Bool}
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w)
    (Fix Fill : Fin n → Bool)
    (hdisj : ∀ u, Fix u = true → Fill u = false)
    (hfix : 2 * countTrue n Fix ≤ n)
    (hcov : n ≤ 2 * (countTrue n Fix + countTrue n Fill)) :
    0 ≤ finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
      tauHiInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y))))) := by
  have h := sound_exact_tau (B_num := 329) (B_den := 12500) hfrac Fix Fill hdisj hfix hcov
  dsimp only at h
  let a : Int := countTrue n Fix
  let c : Int := countTrue n Fill
  let t : Int := (n : Int) - 2 * a
  let w : Fin n → Int := fun u => 2 * c * b2i (Fix u) + t * b2i (Fill u)
  -- Sum over `a1, a2` FIRST for fixed `(x, y)`!
  have hsum_c : finSum n (fun u => b2i (Fill u)) = c := finSum_bool_eq_countTrue Fill
  have hsum_t : finSum n (fun u => 1 - 2 * b2i (Fix u)) = t := by
    rw [finSum_sub, finSum_const, finSum_mul_left, finSum_bool_eq_countTrue, Int.mul_one]
  have hc2 : finSum n (fun a1 => finSum n (fun a2 => b2i (Fill a1) * b2i (Fill a2))) = c * c := by
    rw [finSum_congr (fun a1 => finSum_mul_left (b2i (Fill a1)) (fun a2 => b2i (Fill a2))),
        finSum_mul_right, hsum_c]
  have hct : finSum n (fun a1 => finSum n (fun a2 =>
      b2i (Fill a1) * (1 - 2 * b2i (Fix a2)) + b2i (Fill a2) * (1 - 2 * b2i (Fix a1)))) = 2 * c * t := by
    rw [finSum_congr (fun a1 => by
      rw [finSum_add, finSum_mul_left, hsum_t, finSum_mul_right, hsum_c])]
    rw [finSum_add, finSum_mul_right, hsum_c, finSum_mul_left, hsum_t]
    rw [Int.mul_assoc]; omega
  have ht2 : finSum n (fun a1 => finSum n (fun a2 =>
      (1 - 2 * b2i (Fix a1)) * (1 - 2 * b2i (Fix a2)))) = t * t := by
    rw [finSum_congr (fun a1 => finSum_mul_left (1 - 2 * b2i (Fix a1)) (fun a2 => 1 - 2 * b2i (Fix a2))),
        finSum_mul_right, hsum_t]
  -- Commute `(a1, a2)` inside `(x, y)`
  have hcomm : finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
      tauHiInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y))))) =
      finSum n (fun x => finSum n (fun y => finSum n (fun a1 => finSum n (fun a2 =>
      tauHiInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y))))) := by
    rw [finSum_congr (fun a1 => finSum_comm _)]
    rw [finSum_comm]
    apply finSum_congr; intro x
    rw [finSum_congr (fun a1 => finSum_comm _)]
    rw [finSum_comm]
  rw [hcomm]
  have hinner : ∀ x y : Fin n,
      finSum n (fun a1 => finSum n (fun a2 =>
        tauHiInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y))) =
      37500 * (b2i (adj x y) * w x * w y) - 7896 * (c * c) := by
    intro x y
    have hpt : ∀ a1 a2 : Fin n,
        tauHiInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y) =
        (37500 * (4 * b2i (adj x y) * b2i (Fix x) * b2i (Fix y)) - 7896) * (b2i (Fill a1) * b2i (Fill a2)) +
        (37500 * (b2i (adj x y) * (b2i (Fix x) * b2i (Fill y) + b2i (Fill x) * b2i (Fix y)))) *
          (b2i (Fill a1) * (1 - 2 * b2i (Fix a2)) + b2i (Fill a2) * (1 - 2 * b2i (Fix a1))) +
        (37500 * (b2i (adj x y) * b2i (Fill x) * b2i (Fill y))) *
          ((1 - 2 * b2i (Fix a1)) * (1 - 2 * b2i (Fix a2))) := fun a1 a2 => by
      unfold tauHiInt
      dsimp only
      cases adj x y
      · simp only [b2i, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.zero_sub, Int.zero_add, Int.add_zero]
        rw [Int.neg_mul]
      · simp only [b2i, ↓reduceIte, Int.mul_one, Int.one_mul]
        exact mul3_dist_hi _ _ _ _ _ _
    rw [finSum_congr (fun a1 => by
      rw [finSum_congr (fun a2 => hpt a1 a2), finSum_add, finSum_add,
          finSum_mul_left (37500 * (4 * b2i (adj x y) * b2i (Fix x) * b2i (Fix y)) - 7896),
          finSum_mul_left (37500 * (b2i (adj x y) * (b2i (Fix x) * b2i (Fill y) + b2i (Fill x) * b2i (Fix y)))),
          finSum_mul_left (37500 * (b2i (adj x y) * b2i (Fill x) * b2i (Fill y)))]),
      finSum_add, finSum_add,
      finSum_mul_left (37500 * (4 * b2i (adj x y) * b2i (Fix x) * b2i (Fix y)) - 7896),
      finSum_mul_left (37500 * (b2i (adj x y) * (b2i (Fix x) * b2i (Fill y) + b2i (Fill x) * b2i (Fix y)))),
      finSum_mul_left (37500 * (b2i (adj x y) * b2i (Fill x) * b2i (Fill y))),
      hc2, hct, ht2]
    -- Now expand `w x * w y`!
    have hwx : b2i (adj x y) * w x * w y =
        (4 * b2i (adj x y) * b2i (Fix x) * b2i (Fix y)) * (c * c) +
        (b2i (adj x y) * (b2i (Fix x) * b2i (Fill y) + b2i (Fill x) * b2i (Fix y))) * (2 * c * t) +
        (b2i (adj x y) * b2i (Fill x) * b2i (Fill y)) * (t * t) := by
      dsimp [w]
      cases adj x y <;> cases Fix x <;> cases Fix y <;> cases Fill x <;> cases Fill y <;>
        simp [b2i, Int.mul_add, Int.add_mul] <;>
        first | rfl | (have h4 : (2 : Int) * 2 = 4 := rfl; try (calc _ = _ := by ac_rfl)) | omega
      all_goals (
        have e1 : (2 * c) * (2 * c) = 4 * (c * c) := by
          have : (2 : Int) * 2 = 4 := rfl
          calc (2 * c) * (2 * c) = (2 * 2) * (c * c) := by ac_rfl
            _ = 4 * (c * c) := by rw [this]
        have e2 : 2 * c * t = t * (2 * c) := by ac_rfl
        have e3 : (2 * c + t) * (2 * c) = 4 * (c * c) + 2 * c * t := by rw [Int.add_mul, e1, e2]
        have e4 : (2 * c) * (2 * c + t) = 4 * (c * c) + 2 * c * t := by rw [Int.mul_add, e1]
        have e5 : (2 * c + t) * (2 * c + t) = 4 * (c * c) + (2 * c * t + 2 * c * t) + t * t := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, e1]
          have : t * (2 * c) = 2 * c * t := by ac_rfl
          rw [this]; omega
        try rw [e1]; try rw [e2]; try rw [e3]; try rw [e4]; try rw [e5]
        try omega
        try ac_rfl)
    rw [hwx]
    exact (mul3_dist 37500 7896 _ _ _ _ _ _).symm
  rw [finSum_congr (fun x => finSum_congr (fun y => hinner x y)),
      finSum_congr (fun x => by rw [finSum_sub, finSum_mul_left, finSum_const]),
      finSum_sub, finSum_mul_left, finSum_const]
  change 0 ≤ 37500 * quadInt n adj w - (n : Int) * ((n : Int) * (7896 * (c * c)))
  have h1 : 37500 * quadInt n adj w = 3 * (12500 * quadInt n adj w) := by omega
  have h2 : (n : Int) * ((n : Int) * (7896 * (c * c))) = 3 * (8 * 329 * (n : Int) * (n : Int) * c * c) := by
    have : (7896 : Int) = 3 * (8 * 329) := rfl
    calc (n : Int) * ((n : Int) * (7896 * (c * c)))
      _ = 7896 * ((n : Int) * (n : Int) * c * c) := by ac_rfl
      _ = (3 * (8 * 329)) * ((n : Int) * (n : Int) * c * c) := by rw [this]
      _ = 3 * (8 * 329 * (n : Int) * (n : Int) * c * c) := by ac_rfl
  change 8 * 329 * (n : Int) * (n : Int) * c * c ≤ 12500 * quadInt n adj w at h
  omega

private theorem psd1_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (f : Fin n → Nat) :
    0 ≤ finSum n (fun x => finSum n (fun y => qAtPN nf q (f x) (f y))) := by
  rw [← hnf]
  have h := gram_psd_sum hchk 1 n (fun t => f (t ⟨0, by omega⟩))
  simpa [sumTuple, consFin] using h

private theorem psd2_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (f : Fin n → Fin n → Nat) :
    0 ≤ finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
      qAtPN nf q (f a1 a2) (f x y))))) := by
  rw [← hnf]
  have h := gram_psd_sum hchk 2 n (fun t => f (t ⟨0, by omega⟩) (t ⟨1, by omega⟩))
  simpa [sumTuple, consFin] using h

private theorem weighted_psd1_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (wt : Fin n → Int) (hwt : 0 ≤ finSum n wt) (f : Fin n → Nat) :
    0 ≤ finSum n (fun a2 => finSum n (fun x => finSum n (fun y => wt y * qAtPN nf q (f a2) (f x)))) := by
  have hfactor : finSum n (fun a2 => finSum n (fun x => finSum n (fun y => wt y * qAtPN nf q (f a2) (f x)))) =
      finSum n wt * finSum n (fun a2 => finSum n (fun x => qAtPN nf q (f a2) (f x))) := by
    rw [finSum_congr (fun a2 => finSum_congr (fun x => finSum_mul_right wt (qAtPN nf q (f a2) (f x)))),
        finSum_congr (fun a2 => finSum_mul_left (finSum n wt) (fun x => qAtPN nf q (f a2) (f x))),
        finSum_mul_left]
  rw [hfactor]
  exact Int.mul_nonneg hwt (psd1_nonneg hchk nf hnf n f)

private theorem weighted_psd1_mid_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (wt : Fin n → Int) (hwt : 0 ≤ finSum n wt) (f : Fin n → Nat) :
    0 ≤ finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun _y =>
      wt a2 * qAtPN nf q (f a1) (f x))))) := by
  have h1 : finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun _y =>
      wt a2 * qAtPN nf q (f a1) (f x))))) =
      (n : Int) * (finSum n wt * finSum n (fun a1 => finSum n (fun x => qAtPN nf q (f a1) (f x)))) := by
    rw [finSum_congr (fun a1 => finSum_congr (fun a2 => finSum_congr (fun x => finSum_const n _)))]
    rw [finSum_congr (fun a1 => finSum_congr (fun a2 => finSum_mul_left (n : Int) _))]
    rw [finSum_congr (fun a1 => finSum_mul_left (n : Int) _), finSum_mul_left]
    congr 1
    rw [finSum_congr (fun a1 => finSum_congr (fun a2 => finSum_mul_left (wt a2) _)),
        finSum_congr (fun a1 => finSum_mul_right wt _),
        finSum_mul_left]
  rw [h1]
  exact Int.mul_nonneg (Int.ofNat_nonneg n) (Int.mul_nonneg hwt (psd1_nonneg hchk nf hnf n f))

private theorem weighted_psd2_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (wt : Fin n → Int) (hwt : 0 ≤ finSum n wt) (f : Fin n → Fin n → Nat) :
    0 ≤ finSum n (fun u => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
      wt y * qAtPN nf q (f u a1) (f a2 x)))))) := by
  have h1 : finSum n (fun u => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
      wt y * qAtPN nf q (f u a1) (f a2 x)))))) =
      finSum n wt * finSum n (fun u => finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x =>
        qAtPN nf q (f u a1) (f a2 x))))) := by
    rw [finSum_congr (fun u => finSum_congr (fun a1 => finSum_congr (fun a2 => finSum_congr (fun x =>
          finSum_mul_right wt _)))),
        finSum_congr (fun u => finSum_congr (fun a1 => finSum_congr (fun a2 => finSum_mul_left (finSum n wt) _))),
        finSum_congr (fun u => finSum_congr (fun a1 => finSum_mul_left (finSum n wt) _)),
        finSum_congr (fun u => finSum_mul_left (finSum n wt) _),
        finSum_mul_left]
  rw [h1]
  exact Int.mul_nonneg hwt (psd2_nonneg hchk nf hnf n f)

private theorem hiTotalGen_map {α β : Type} (E1 : α → α → Bool) (E2 : β → β → Bool) (φ : β → α)
    (hφ : ∀ i j, E1 (φ i) (φ j) = E2 i j) (v0 v1 v2 v3 v4 v5 : β) :
    hiTotalGen E1 (φ v0) (φ v1) (φ v2) (φ v3) (φ v4) (φ v5) =
    hiTotalGen E2 v0 v1 v2 v3 v4 v5 := by
  have h1 : hiTotalGen E1 (φ v0) (φ v1) (φ v2) (φ v3) (φ v4) (φ v5) =
      hiTotalGen (fun i j => E1 (φ i) (φ j)) v0 v1 v2 v3 v4 v5 := rfl
  rw [h1]
  have heq : (fun i j => E1 (φ i) (φ j)) = E2 := funext fun i => funext fun j => hφ i j
  rw [heq]

private theorem hi_sym_neg_pt {n : Nat} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (r : Fin n) (t : Fin 5 → Fin n) :
    sumAllPerm 5 (fun p => hiTotalGen adj r (t (p 0)) (t (p 1)) (t (p 2)) (t (p 3)) (t (p 4))) ≤ -1 := by
  let y : Fin 6 → Fin n := fun i => if h0 : i.val = 0 then r else t ⟨i.val - 1, by omega⟩
  let H : Fin 6 → Fin 6 → Bool := fun i j => adj (y i) (y j)
  have hH_sym : ∀ u v, H u v = H v u := fun u v => hsym (y u) (y v)
  have hH_tf : ∀ u v w, H u v = true → H v w = true → H u w = false := fun u v w => htf (y u) (y v) (y w)
  obtain ⟨m, hm, π, hπ_inj, hπ0, hmatch⟩ := hi_canon_iso H hH_sym hH_tf
  have hπ_pos : ∀ k : Fin 5, 0 < (π k.succ).val := by
    intro k
    by_cases hz : (π k.succ).val = 0
    · exfalso
      have hEq : π k.succ = π ⟨0, by omega⟩ := by rw [hπ0]; exact Fin.ext hz
      have hbad := congrArg Fin.val (hπ_inj _ _ hEq)
      simp [Fin.succ] at hbad
    · omega
  let π5 : Fin 5 → Fin 5 := fun k => ⟨(π k.succ).val - 1, by have := (π k.succ).isLt; have := hπ_pos k; omega⟩
  have hπ5_inj : ∀ a b : Fin 5, π5 a = π5 b → a = b := by
    intro a b hab
    have hv : (π a.succ).val - 1 = (π b.succ).val - 1 := congrArg Fin.val hab
    have ha := hπ_pos a; have hb := hπ_pos b
    have hEq : π a.succ = π b.succ := Fin.ext (by omega)
    have hs := congrArg Fin.val (hπ_inj _ _ hEq)
    simp [Fin.succ] at hs
    exact Fin.ext hs
  have hπ5_succ : ∀ k : Fin 5, (π5 k).succ = π k.succ := fun k => by
    apply Fin.ext; rw [Fin.val_succ]; dsimp only [π5]; have := hπ_pos k; omega
  have hy_succ : ∀ k : Fin 5, y k.succ = t k := fun k => by
    simp [y, Fin.succ]
  have hy_0 : y ⟨0, by omega⟩ = r := rfl
  have hrew : sumAllPerm 5 (fun p => hiTotalGen adj r (t (p 0)) (t (p 1)) (t (p 2)) (t (p 3)) (t (p 4))) =
      sumAllPerm 5 (fun p => hiTotalGen (fun i j : Fin 6 => hedge 6 (hiCanonMasks[6]!)[m]! i.val j.val)
        ⟨0, by omega⟩ (p 0).succ (p 1).succ (p 2).succ (p 3).succ (p 4).succ) := by
    rw [← sumAllPerm_comp_left π5 hπ5_inj (fun p => hiTotalGen adj r (t (p 0)) (t (p 1)) (t (p 2)) (t (p 3)) (t (p 4)))]
    apply sumAllPerm_congr; intro p _
    have hed_eq : ∀ i j : Fin 6, adj (y (π i)) (y (π j)) = hedge 6 (hiCanonMasks[6]!)[m]! i.val j.val := hmatch
    have harg : ∀ k : Fin 5, t (π5 (p k)) = y (π (p k).succ) := fun k => by
      rw [← hπ5_succ, hy_succ]
    have hr_eq : r = y (π ⟨0, by omega⟩) := by rw [hπ0, hy_0]
    rw [hr_eq, harg 0, harg 1, harg 2, harg 3, harg 4]
    exact hiTotalGen_map adj (fun i j : Fin 6 => hedge 6 (hiCanonMasks[6]!)[m]! i.val j.val)
      (fun i => y (π i)) hed_eq ⟨0, by omega⟩ (p 0).succ (p 1).succ (p 2).succ (p 3).succ (p 4).succ
  have hlt := hi_all_111_neg m hm
  rw [hrew]
  exact Int.le_sub_one_of_lt hlt

private theorem false_of_nonneg_le_neg_pow {k n : Nat} (hn : 0 < n) {s : Int}
    (h1 : 0 ≤ s) (h2 : s ≤ ((n ^ k : Nat) : Int) * (-1)) : False := by
  have hpos : 0 < n ^ k := Nat.pow_pos hn
  omega

private theorem hi_contra_finish {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (r : Fin n)
    (hSym_nn : 0 ≤ sumTuple 5 n (fun t => sumAllPerm 5 (fun p =>
      hiTotalGen adj r (t (p 0)) (t (p 1)) (t (p 2)) (t (p 3)) (t (p 4))))) : False := by
  have hle := sumTuple_le (fun t => hi_sym_neg_pt hsym htf r t)
  rw [sumTuple_const] at hle
  exact false_of_nonneg_le_neg_pow hn hSym_nn hle

/-! ### 4. Complete HI Branch Impossibility Theorem (`hi_branch_impossible`) -/

theorem hi_branch_impossible {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (hcontra : ∀ S : Fin n → Bool, 2 * countTrue n S + 1 ≥ n →
      2 * 329 * (n : Int) * (n : Int) < 12500 * (dirEdges n adj S : Int))
    (r : Fin n)
    (hmax : ∀ u : Fin n, deg n adj u ≤ deg n adj r)
    (hhi : 91 * n ≤ 250 * deg n adj r) : False := by
  have hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w :=
    fun _ hD => frac_quad_gt_int hsym hirr (B_num := 329) (B_den := 12500) (by omega) hcontra hD
  have hdeg_half : ∀ u : Fin n, 2 * deg n adj u ≤ n := fun u => by
    have hlt := deg_lt_half_of_contra htf (B_num := 329) (B_den := 12500) (by omega) hcontra u
    omega
  have hdeg_half_int : ∀ u : Fin n, 2 * (deg n adj u : Int) ≤ 1 * (n : Int) := fun u => by
    have := hdeg_half u; omega
  -- Helper: weight sums for PSD blocks
  have hw250 : 0 ≤ finSum n (fun _ : Fin n => (250 : Int)) := by rw [finSum_const]; omega
  have hw1 : 0 ≤ finSum n (fun z : Fin n => 250 * b2i (adj r z) - 91) := by
    rw [finSum_sub, finSum_mul_left, finSum_b2i_deg, finSum_const]; omega
  have hw2 : 0 ≤ finSum n (fun z : Fin n => 125 - 250 * b2i (adj r z)) := by
    rw [finSum_sub, finSum_const, finSum_mul_left, finSum_b2i_deg]
    have := hdeg_half r; omega
  have hw3 : ∀ u : Fin n, 0 ≤ finSum n (fun z : Fin n => 250 * b2i (adj r z) - 250 * b2i (adj u z)) := fun u => by
    rw [finSum_sub, finSum_mul_left, finSum_mul_left, finSum_b2i_deg, finSum_b2i_deg]
    have := hmax u; omega
  -- Helper: `S = !adj u` has `n ≤ 2 * countTrue S`
  have hnot_deg : ∀ u : Fin n, n ≤ 2 * countTrue n (fun v => !(adj u v)) := fun u => by
    have hc := countTrue_compl (fun v => adj u v)
    have hd := hdeg_half u
    rw [countTrue_eq_deg] at hc; omega
  -- 1. Prove `0 ≤ sumTuple 5 n (fun t => hiPolSumGen adj r (t 0) (t 1) (t 2) (t 3) (t 4))`!
  have hpol_nn : 0 ≤ sumTuple 5 n (fun t => hiPolSumGen adj r (t 0) (t 1) (t 2) (t 3) (t 4)) := by
    rw [sumTuple5_eq]
    unfold hiPolSumGen
    -- Peel sums term-by-term (14 terms, each ≥ 0!)
    have hsum14 : ∀ (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 : Fin n → Fin n → Fin n → Fin n → Fin n → Int),
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f0 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f1 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f2 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f3 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f4 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f5 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f6 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f7 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f8 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f9 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f10 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f11 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f12 u a1 a2 x y) →
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => f13 u a1 a2 x y) →
        0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
          f0 u a1 a2 x y + f1 u a1 a2 x y + f2 u a1 a2 x y + f3 u a1 a2 x y + f4 u a1 a2 x y +
          f5 u a1 a2 x y + f6 u a1 a2 x y + f7 u a1 a2 x y + f8 u a1 a2 x y + f9 u a1 a2 x y +
          f10 u a1 a2 x y + f11 u a1 a2 x y + f12 u a1 a2 x y + f13 u a1 a2 x y := by
      intro f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      simp only [finSum_add]
      exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
        (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
          (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13
    have mul5_nn : ∀ (k : Nat) (g : Fin n → Fin n → Fin n → Fin n → Fin n → Int),
        (0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => g u a1 a2 x y) →
        0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y => (k : Int) * g u a1 a2 x y := by
      intro k g hg
      simp only [finSum_mul_left]
      exact Int.mul_nonneg (Int.ofNat_nonneg k) hg
    apply hsum14
    · -- p0: UniformHalf
      apply mul5_nn; exact finSum_nonneg fun _ => finSum_nonneg fun _ => finSum_nonneg fun _ => hi_unif_sum_nonneg hn hfrac
    · -- p1: ~N(r)
      apply mul5_nn; exact finSum_nonneg fun _ => finSum_nonneg fun _ => finSum_nonneg fun _ => hi_exact4s2_sum_nonneg hn hfrac _ (hnot_deg r)
    · -- p2: TAU(Fix=N(r), Fill=~N(r))
      apply mul5_nn; apply finSum_nonneg; intro _
      apply hi_tau_sum_nonneg hfrac (fun v => adj r v) (fun v => !(adj r v))
      · intro v hv; simp [hv]
      · exact hdeg_half r
      · have hc := countTrue_compl (fun v => adj r v); omega
    · -- p3: if adj r u then TAU(Fix=N(r), Fill=~N(r)&~N(u))
      apply mul5_nn; apply finSum_nonneg; intro u
      by_cases hru : adj r u = true
      · simp only [hru, ↓reduceIte]
        apply hi_tau_sum_nonneg hfrac (fun v => adj r v) (fun v => !(adj r v) && !(adj u v))
        · intro v hv; simp [hv]
        · exact hdeg_half r
        · have hu := countTrue_union_ge (fun v => adj r v) (fun v => !(adj r v) && !(adj u v)) (fun v => !(adj u v))
            (fun v hv => by cases hr : adj r v <;> simp_all)
          have hnd := hnot_deg u; omega
      · simp only [hru, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p4: if !adj r u then TAU(Fix=N(r), Fill=~N(r)&~N(u))
      apply mul5_nn; apply finSum_nonneg; intro u
      by_cases hru : (!adj r u) = true
      · simp only [hru, ↓reduceIte]
        apply hi_tau_sum_nonneg hfrac (fun v => adj r v) (fun v => !(adj r v) && !(adj u v))
        · intro v hv; simp [hv]
        · exact hdeg_half r
        · have hu := countTrue_union_ge (fun v => adj r v) (fun v => !(adj r v) && !(adj u v)) (fun v => !(adj u v))
            (fun v hv => by cases hr : adj r v <;> simp_all)
          have hnd := hnot_deg u; omega
      · simp only [hru, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p5: if adj r u then TAU(Fix=N(u), Fill=~N(r)&~N(u))
      apply mul5_nn; apply finSum_nonneg; intro u
      by_cases hru : adj r u = true
      · simp only [hru, ↓reduceIte]
        apply hi_tau_sum_nonneg hfrac (fun v => adj u v) (fun v => !(adj r v) && !(adj u v))
        · intro v hv; simp [hv]
        · exact hdeg_half u
        · have hu := countTrue_union_ge (fun v => adj u v) (fun v => !(adj r v) && !(adj u v)) (fun v => !(adj r v))
            (fun v hv => by cases hu' : adj u v <;> simp_all)
          have hnd := hnot_deg r; omega
      · simp only [hru, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p6: if !adj r u then ~N(u)
      apply mul5_nn; apply finSum_nonneg; intro u
      by_cases hru : (!adj r u) = true
      · simp only [hru, ↓reduceIte]
        exact finSum_nonneg fun _ => finSum_nonneg fun _ => hi_exact4s2_sum_nonneg hn hfrac _ (hnot_deg u)
      · simp only [hru, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p7: if adj r u then ~N(u)
      apply mul5_nn; apply finSum_nonneg; intro u
      by_cases hru : adj r u = true
      · simp only [hru, ↓reduceIte]
        exact finSum_nonneg fun _ => finSum_nonneg fun _ => hi_exact4s2_sum_nonneg hn hfrac _ (hnot_deg u)
      · simp only [hru, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p8: if adj u a1 && adj u a2 then ~N(u)
      apply mul5_nn; apply finSum_nonneg; intro u; apply finSum_nonneg; intro a1; apply finSum_nonneg; intro a2
      by_cases hcond : (adj u a1 && adj u a2) = true
      · simp only [hcond, ↓reduceIte]; exact hi_exact4s2_sum_nonneg hn hfrac _ (hnot_deg u)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p9: if !adj r u then TAU(Fix=N(u), Fill=~N(r)&~N(u))
      apply mul5_nn; apply finSum_nonneg; intro u
      by_cases hru : (!adj r u) = true
      · simp only [hru, ↓reduceIte]
        apply hi_tau_sum_nonneg hfrac (fun v => adj u v) (fun v => !(adj r v) && !(adj u v))
        · intro v hv; simp [hv]
        · exact hdeg_half u
        · have hu := countTrue_union_ge (fun v => adj u v) (fun v => !(adj r v) && !(adj u v)) (fun v => !(adj r v))
            (fun v hv => by cases hu' : adj u v <;> simp_all)
          have hnd := hnot_deg r; omega
      · simp only [hru, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p10: if !adj r u then TAU(Fix=N(r)\N(u), Fill=~N(r)&~N(u))
      apply mul5_nn; apply finSum_nonneg; intro u
      by_cases hru : (!adj r u) = true
      · simp only [hru, ↓reduceIte]
        apply hi_tau_sum_nonneg hfrac (fun v => adj r v && !(adj u v)) (fun v => !(adj r v) && !(adj u v))
        · intro v hv; simp_all
        · have hle := countTrue_le_of_imp (fun v => adj r v && !(adj u v)) (fun v => adj r v) (fun v hv => by simp_all)
          have hhr := hdeg_half r; unfold deg at hhr; omega
        · have hu := countTrue_union_ge (fun v => adj r v && !(adj u v)) (fun v => !(adj r v) && !(adj u v)) (fun v => !(adj u v))
            (fun v hv => by cases hr : adj r v <;> simp_all)
          have hnd := hnot_deg u; omega
      · simp only [hru, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p11: if !adj r u then TAU(Fix=N(u)\N(r), Fill=~N(r)&~N(u))
      apply mul5_nn; apply finSum_nonneg; intro u
      by_cases hru : (!adj r u) = true
      · simp only [hru, ↓reduceIte]
        apply hi_tau_sum_nonneg hfrac (fun v => adj u v && !(adj r v)) (fun v => !(adj r v) && !(adj u v))
        · intro v hv; simp_all
        · have hle := countTrue_le_of_imp (fun v => adj u v && !(adj r v)) (fun v => adj u v) (fun v hv => by simp_all)
          have hhu := hdeg_half u; unfold deg at hhu; omega
        · have hu := countTrue_union_ge (fun v => adj u v && !(adj r v)) (fun v => !(adj r v) && !(adj u v)) (fun v => !(adj r v))
            (fun v hv => by cases hu' : adj u v <;> simp_all)
          have hnd := hnot_deg r; omega
      · simp only [hru, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p12: PAD_4S2 (S = !((N(r)|N(u)) & (N(a1)|N(a2))))
      apply mul5_nn; apply finSum_nonneg; intro u; apply finSum_nonneg; intro a1; apply finSum_nonneg; intro a2
      by_cases hcond : (adj r u && adj a1 a2 && !(adj r a1) && !(adj r a2) && !(adj u a1) && !(adj u a2)) = true
      · simp only [hcond, ↓reduceIte]
        exact hi_pad_sum_nonneg hn hsym hdeg_half_int hfrac (fun v => !((adj r v || adj u v) && (adj a1 v || adj a2 v)))
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    · -- p13: PAD_4S2 (S = ~N(r) & ~N(a2))
      apply mul5_nn; apply finSum_nonneg; intro u; apply finSum_nonneg; intro a1; apply finSum_nonneg; intro a2
      by_cases hcond : (adj r u && adj u a1 && adj a1 a2 && !(adj r a1) && !(adj r a2) && !(adj u a2)) = true
      · simp only [hcond, ↓reduceIte]
        exact hi_pad_sum_nonneg hn hsym hdeg_half_int hfrac (fun v => !(adj r v) && !(adj a2 v))
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0

  -- 2. Prove `0 ≤ sumTuple 5 n (fun t => hiBlkSumGen adj r (t 0) (t 1) (t 2) (t 3) (t 4))`!
  have hblk_nn : 0 ≤ sumTuple 5 n (fun t => hiBlkSumGen adj r (t 0) (t 1) (t 2) (t 3) (t 4)) := by
    rw [sumTuple5_eq]
    unfold hiBlkSumGen
    simp only [finSum_add]
    have hk1 : 0 ≤
        (finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
          250 * qAtPN 5 hiQ_0 (hiFM_0.get (Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.mul 4 (bN (adj u a1))))))
                              (hiFM_0.get (Nat.add (bN (adj r a2)) (Nat.add (Nat.mul 2 (bN (adj r x))) (Nat.mul 4 (bN (adj a2 x))))))) +
        ((finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
          (250 * b2i (adj r y) - 91) * qAtPN 5 hiQ_1 (hiFM_1.get (Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.mul 4 (bN (adj u a1))))))
                              (hiFM_1.get (Nat.add (bN (adj r a2)) (Nat.add (Nat.mul 2 (bN (adj r x))) (Nat.mul 4 (bN (adj a2 x))))))) +
         (finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
          (125 - 250 * b2i (adj r y)) * qAtPN 5 hiQ_2 (hiFM_2.get (Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.mul 4 (bN (adj u a1))))))
                              (hiFM_2.get (Nat.add (bN (adj r a2)) (Nat.add (Nat.mul 2 (bN (adj r x))) (Nat.mul 4 (bN (adj a2 x)))))))) := by
      have b0 := weighted_psd2_nonneg hiQ_ok_0 5 rfl n (fun _ => 250) hw250 (fun z0 z1 => hiFM_0.get (Nat.add (bN (adj r z0)) (Nat.add (Nat.mul 2 (bN (adj r z1))) (Nat.mul 4 (bN (adj z0 z1))))))
      have b1 := weighted_psd2_nonneg hiQ_ok_1 5 rfl n (fun z => 250 * b2i (adj r z) - 91) hw1 (fun z0 z1 => hiFM_1.get (Nat.add (bN (adj r z0)) (Nat.add (Nat.mul 2 (bN (adj r z1))) (Nat.mul 4 (bN (adj z0 z1))))))
      have b2 := weighted_psd2_nonneg hiQ_ok_2 5 rfl n (fun z => 125 - 250 * b2i (adj r z)) hw2 (fun z0 z1 => hiFM_2.get (Nat.add (bN (adj r z0)) (Nat.add (Nat.mul 2 (bN (adj r z1))) (Nat.mul 4 (bN (adj z0 z1))))))
      exact Int.add_nonneg b0 (Int.add_nonneg b1 b2)
    have hk2 : 0 ≤ finSum n fun u =>
        finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
          if !(adj r u) then
            250 * qAtPN 15 hiQ_3 (hiFM_3.get (Nat.add (Nat.add (bN (adj r a1)) (Nat.mul 2 (bN (adj u a1)))) (Nat.add (Nat.mul 4 (bN (adj r a2))) (Nat.add (Nat.mul 8 (bN (adj u a2))) (Nat.mul 16 (bN (adj a1 a2)))))))
                                 (hiFM_3.get (Nat.add (Nat.add (bN (adj r x)) (Nat.mul 2 (bN (adj u x)))) (Nat.add (Nat.mul 4 (bN (adj r y))) (Nat.add (Nat.mul 8 (bN (adj u y))) (Nat.mul 16 (bN (adj x y))))))) +
            ((250 * b2i (adj r a2) - 91) * qAtPN 4 hiQ_4 (hiFM_4.get (Nat.add (bN (adj r a1)) (Nat.mul 2 (bN (adj u a1))))) (hiFM_4.get (Nat.add (bN (adj r x)) (Nat.mul 2 (bN (adj u x))))) +
             (250 * b2i (adj r a2) - 250 * b2i (adj u a2)) * qAtPN 4 hiQ_5 (hiFM_5.get (Nat.add (bN (adj r a1)) (Nat.mul 2 (bN (adj u a1))))) (hiFM_5.get (Nat.add (bN (adj r x)) (Nat.mul 2 (bN (adj u x))))))
          else
            250 * qAtPN 10 hiQ_6 (hiFM_6.get (Nat.add (Nat.add (bN (adj r a1)) (Nat.mul 2 (bN (adj u a1)))) (Nat.add (Nat.mul 4 (bN (adj r a2))) (Nat.add (Nat.mul 8 (bN (adj u a2))) (Nat.mul 16 (bN (adj a1 a2)))))))
                                 (hiFM_6.get (Nat.add (Nat.add (bN (adj r x)) (Nat.mul 2 (bN (adj u x)))) (Nat.add (Nat.mul 4 (bN (adj r y))) (Nat.add (Nat.mul 8 (bN (adj u y))) (Nat.mul 16 (bN (adj x y))))))) +
            ((250 * b2i (adj r a2) - 91) * qAtPN 3 hiQ_7 (hiFM_7.get (Nat.add (bN (adj r a1)) (Nat.mul 2 (bN (adj u a1))))) (hiFM_7.get (Nat.add (bN (adj r x)) (Nat.mul 2 (bN (adj u x))))) +
             (250 * b2i (adj r a2) - 250 * b2i (adj u a2)) * qAtPN 3 hiQ_8 (hiFM_8.get (Nat.add (bN (adj r a1)) (Nat.mul 2 (bN (adj u a1))))) (hiFM_8.get (Nat.add (bN (adj r x)) (Nat.mul 2 (bN (adj u x)))))) := by
      apply finSum_nonneg; intro u
      cases adj r u <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, finSum_add]
      · have b3 : 0 ≤ finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
            250 * qAtPN 15 hiQ_3 (hiFM_3.get (Nat.add (Nat.add (bN (adj r a1)) (Nat.mul 2 (bN (adj u a1)))) (Nat.add (Nat.mul 4 (bN (adj r a2))) (Nat.add (Nat.mul 8 (bN (adj u a2))) (Nat.mul 16 (bN (adj a1 a2)))))))
                                 (hiFM_3.get (Nat.add (Nat.add (bN (adj r x)) (Nat.mul 2 (bN (adj u x)))) (Nat.add (Nat.mul 4 (bN (adj r y))) (Nat.add (Nat.mul 8 (bN (adj u y))) (Nat.mul 16 (bN (adj x y))))))) := by
          simp only [finSum_mul_left]
          exact Int.mul_nonneg (by decide : (0 : Int) ≤ 250) (psd2_nonneg hiQ_ok_3 15 rfl n (fun z0 z1 => hiFM_3.get (Nat.add (Nat.add (bN (adj r z0)) (Nat.mul 2 (bN (adj u z0)))) (Nat.add (Nat.mul 4 (bN (adj r z1))) (Nat.add (Nat.mul 8 (bN (adj u z1))) (Nat.mul 16 (bN (adj z0 z1))))))))
        have b4 := weighted_psd1_mid_nonneg hiQ_ok_4 4 rfl n (fun z => 250 * b2i (adj r z) - 91) hw1 (fun z => hiFM_4.get (Nat.add (bN (adj r z)) (Nat.mul 2 (bN (adj u z)))))
        have b5 := weighted_psd1_mid_nonneg hiQ_ok_5 4 rfl n (fun z => 250 * b2i (adj r z) - 250 * b2i (adj u z)) (hw3 u) (fun z => hiFM_5.get (Nat.add (bN (adj r z)) (Nat.mul 2 (bN (adj u z)))))
        exact Int.add_nonneg b3 (Int.add_nonneg b4 b5)
      · have b6 : 0 ≤ finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
            250 * qAtPN 10 hiQ_6 (hiFM_6.get (Nat.add (Nat.add (bN (adj r a1)) (Nat.mul 2 (bN (adj u a1)))) (Nat.add (Nat.mul 4 (bN (adj r a2))) (Nat.add (Nat.mul 8 (bN (adj u a2))) (Nat.mul 16 (bN (adj a1 a2)))))))
                                 (hiFM_6.get (Nat.add (Nat.add (bN (adj r x)) (Nat.mul 2 (bN (adj u x)))) (Nat.add (Nat.mul 4 (bN (adj r y))) (Nat.add (Nat.mul 8 (bN (adj u y))) (Nat.mul 16 (bN (adj x y))))))) := by
          simp only [finSum_mul_left]
          exact Int.mul_nonneg (by decide : (0 : Int) ≤ 250) (psd2_nonneg hiQ_ok_6 10 rfl n (fun z0 z1 => hiFM_6.get (Nat.add (Nat.add (bN (adj r z0)) (Nat.mul 2 (bN (adj u z0)))) (Nat.add (Nat.mul 4 (bN (adj r z1))) (Nat.add (Nat.mul 8 (bN (adj u z1))) (Nat.mul 16 (bN (adj z0 z1))))))))
        have b7 := weighted_psd1_mid_nonneg hiQ_ok_7 3 rfl n (fun z => 250 * b2i (adj r z) - 91) hw1 (fun z => hiFM_7.get (Nat.add (bN (adj r z)) (Nat.mul 2 (bN (adj u z)))))
        have b8 := weighted_psd1_mid_nonneg hiQ_ok_8 3 rfl n (fun z => 250 * b2i (adj r z) - 250 * b2i (adj u z)) (hw3 u) (fun z => hiFM_8.get (Nat.add (bN (adj r z)) (Nat.mul 2 (bN (adj u z)))))
        exact Int.add_nonneg b6 (Int.add_nonneg b7 b8)
    have hk3_trip : ∀ (nf : Nat) (b0 b1 b2 : BlkCert) (q0 q1 q2 : PNMatTree) (fm0 fm1 fm2 : NatTree)
        (h0 : checkGramBlock b0 q0 = true) (h1 : checkGramBlock b1 q1 = true) (h2 : checkGramBlock b2 q2 = true)
        (hnf0 : b0.nFlags = nf) (hnf1 : b1.nFlags = nf) (hnf2 : b2.nFlags = nf)
        (u a1 : Fin n),
        0 ≤ finSum n fun a2 => finSum n fun x => finSum n fun y =>
          250 * qAtPN nf q0 (fm0.get (Nat.add (bN (adj r a2)) (Nat.add (Nat.mul 2 (bN (adj u a2))) (Nat.mul 4 (bN (adj a1 a2))))))
                            (fm0.get (Nat.add (bN (adj r x)) (Nat.add (Nat.mul 2 (bN (adj u x))) (Nat.mul 4 (bN (adj a1 x)))))) +
          ((250 * b2i (adj r y) - 91) * qAtPN nf q1 (fm1.get (Nat.add (bN (adj r a2)) (Nat.add (Nat.mul 2 (bN (adj u a2))) (Nat.mul 4 (bN (adj a1 a2))))))
                            (fm1.get (Nat.add (bN (adj r x)) (Nat.add (Nat.mul 2 (bN (adj u x))) (Nat.mul 4 (bN (adj a1 x)))))) +
           (250 * b2i (adj r y) - 250 * b2i (adj u y)) * qAtPN nf q2 (fm2.get (Nat.add (bN (adj r a2)) (Nat.add (Nat.mul 2 (bN (adj u a2))) (Nat.mul 4 (bN (adj a1 a2))))))
                            (fm2.get (Nat.add (bN (adj r x)) (Nat.add (Nat.mul 2 (bN (adj u x))) (Nat.mul 4 (bN (adj a1 x))))))) := by
      intro nf b0 b1 b2 q0 q1 q2 fm0 fm1 fm2 h0 h1 h2 hnf0 hnf1 hnf2 u a1
      simp only [finSum_add]
      have p0 := weighted_psd1_nonneg h0 nf hnf0 n (fun _ => 250) hw250 (fun z => fm0.get (Nat.add (bN (adj r z)) (Nat.add (Nat.mul 2 (bN (adj u z))) (Nat.mul 4 (bN (adj a1 z))))))
      have p1 := weighted_psd1_nonneg h1 nf hnf1 n (fun z => 250 * b2i (adj r z) - 91) hw1 (fun z => fm1.get (Nat.add (bN (adj r z)) (Nat.add (Nat.mul 2 (bN (adj u z))) (Nat.mul 4 (bN (adj a1 z))))))
      have p2 := weighted_psd1_nonneg h2 nf hnf2 n (fun z => 250 * b2i (adj r z) - 250 * b2i (adj u z)) (hw3 u) (fun z => fm2.get (Nat.add (bN (adj r z)) (Nat.add (Nat.mul 2 (bN (adj u z))) (Nat.mul 4 (bN (adj a1 z))))))
      exact Int.add_nonneg p0 (Int.add_nonneg p1 p2)
    have hk3 : 0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
        let m3 := Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.mul 4 (bN (adj u a1))))
        let nr3A := Nat.add (bN (adj r a2)) (Nat.add (Nat.mul 2 (bN (adj u a2))) (Nat.mul 4 (bN (adj a1 a2))))
        let nr3B := Nat.add (bN (adj r x)) (Nat.add (Nat.mul 2 (bN (adj u x))) (Nat.mul 4 (bN (adj a1 x))))
        let w1y : Int := 250 * b2i (adj r y) - 91
        let w3y : Int := 250 * b2i (adj r y) - 250 * b2i (adj u y)
        if Nat.beq m3 0 then 250 * qAtPN 8 hiQ_9 (hiFM_9.get nr3A) (hiFM_9.get nr3B) + (w1y * qAtPN 8 hiQ_10 (hiFM_10.get nr3A) (hiFM_10.get nr3B) + w3y * qAtPN 8 hiQ_11 (hiFM_11.get nr3A) (hiFM_11.get nr3B))
        else if Nat.beq m3 1 then 250 * qAtPN 6 hiQ_12 (hiFM_12.get nr3A) (hiFM_12.get nr3B) + (w1y * qAtPN 6 hiQ_13 (hiFM_13.get nr3A) (hiFM_13.get nr3B) + w3y * qAtPN 6 hiQ_14 (hiFM_14.get nr3A) (hiFM_14.get nr3B))
        else if Nat.beq m3 3 then 250 * qAtPN 5 hiQ_15 (hiFM_15.get nr3A) (hiFM_15.get nr3B) + (w1y * qAtPN 5 hiQ_16 (hiFM_16.get nr3A) (hiFM_16.get nr3B) + w3y * qAtPN 5 hiQ_17 (hiFM_17.get nr3A) (hiFM_17.get nr3B))
        else if Nat.beq m3 4 then 250 * qAtPN 6 hiQ_18 (hiFM_18.get nr3A) (hiFM_18.get nr3B) + (w1y * qAtPN 6 hiQ_19 (hiFM_19.get nr3A) (hiFM_19.get nr3B) + w3y * qAtPN 6 hiQ_20 (hiFM_20.get nr3A) (hiFM_20.get nr3B))
        else if Nat.beq m3 5 then 250 * qAtPN 5 hiQ_21 (hiFM_21.get nr3A) (hiFM_21.get nr3B) + (w1y * qAtPN 5 hiQ_22 (hiFM_22.get nr3A) (hiFM_22.get nr3B) + w3y * qAtPN 5 hiQ_23 (hiFM_23.get nr3A) (hiFM_23.get nr3B))
        else 0 := by
      apply finSum_nonneg; intro u; apply finSum_nonneg; intro a1
      dsimp only
      by_cases c0 : Nat.beq (Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.mul 4 (bN (adj u a1))))) 0 = true
      · simp only [c0, ↓reduceIte]; exact hk3_trip 8 hiBlk_9 hiBlk_10 hiBlk_11 hiQ_9 hiQ_10 hiQ_11 hiFM_9 hiFM_10 hiFM_11 hiQ_ok_9 hiQ_ok_10 hiQ_ok_11 rfl rfl rfl u a1
      · by_cases c1 : Nat.beq (Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.mul 4 (bN (adj u a1))))) 1 = true
        · simp only [c0, c1, ↓reduceIte]; exact hk3_trip 6 hiBlk_12 hiBlk_13 hiBlk_14 hiQ_12 hiQ_13 hiQ_14 hiFM_12 hiFM_13 hiFM_14 hiQ_ok_12 hiQ_ok_13 hiQ_ok_14 rfl rfl rfl u a1
        · by_cases c3 : Nat.beq (Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.mul 4 (bN (adj u a1))))) 3 = true
          · simp only [c0, c1, c3, ↓reduceIte]; exact hk3_trip 5 hiBlk_15 hiBlk_16 hiBlk_17 hiQ_15 hiQ_16 hiQ_17 hiFM_15 hiFM_16 hiFM_17 hiQ_ok_15 hiQ_ok_16 hiQ_ok_17 rfl rfl rfl u a1
          · by_cases c4 : Nat.beq (Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.mul 4 (bN (adj u a1))))) 4 = true
            · simp only [c0, c1, c3, c4, ↓reduceIte]; exact hk3_trip 6 hiBlk_18 hiBlk_19 hiBlk_20 hiQ_18 hiQ_19 hiQ_20 hiFM_18 hiFM_19 hiFM_20 hiQ_ok_18 hiQ_ok_19 hiQ_ok_20 rfl rfl rfl u a1
            · by_cases c5 : Nat.beq (Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.mul 4 (bN (adj u a1))))) 5 = true
              · simp only [c0, c1, c3, c4, c5, ↓reduceIte]; exact hk3_trip 5 hiBlk_21 hiBlk_22 hiBlk_23 hiQ_21 hiQ_22 hiQ_23 hiFM_21 hiFM_22 hiFM_23 hiQ_ok_21 hiQ_ok_22 hiQ_ok_23 rfl rfl rfl u a1
              · simp only [c0, c1, c3, c4, c5, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    have hk4_one : ∀ (nf : Nat) (b0 : BlkCert) (q0 : PNMatTree) (fm0 : NatTree)
        (h0 : checkGramBlock b0 q0 = true) (hnf0 : b0.nFlags = nf)
        (u a1 a2 : Fin n),
        0 ≤ finSum n fun x => finSum n fun y =>
          qAtPN nf q0
            (fm0.get (Nat.add (bN (adj r x)) (Nat.add (Nat.mul 2 (bN (adj u x))) (Nat.add (Nat.mul 4 (bN (adj a1 x))) (Nat.mul 8 (bN (adj a2 x)))))))
            (fm0.get (Nat.add (bN (adj r y)) (Nat.add (Nat.mul 2 (bN (adj u y))) (Nat.add (Nat.mul 4 (bN (adj a1 y))) (Nat.mul 8 (bN (adj a2 y))))))) := by
      intro nf b0 q0 fm0 h0 hnf0 u a1 a2
      exact psd1_nonneg h0 nf hnf0 n (fun z => fm0.get (Nat.add (bN (adj r z)) (Nat.add (Nat.mul 2 (bN (adj u z))) (Nat.add (Nat.mul 4 (bN (adj a1 z))) (Nat.mul 8 (bN (adj a2 z)))))))
    have hk4 : 0 ≤ finSum n fun u => finSum n fun a1 => finSum n fun a2 => finSum n fun x => finSum n fun y =>
        let m4 := Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.add (Nat.mul 4 (bN (adj r a2))) (Nat.add (Nat.mul 8 (bN (adj u a1))) (Nat.add (Nat.mul 16 (bN (adj u a2))) (Nat.mul 32 (bN (adj a1 a2)))))))
        let nr4A := Nat.add (bN (adj r x)) (Nat.add (Nat.mul 2 (bN (adj u x))) (Nat.add (Nat.mul 4 (bN (adj a1 x))) (Nat.mul 8 (bN (adj a2 x)))))
        let nr4B := Nat.add (bN (adj r y)) (Nat.add (Nat.mul 2 (bN (adj u y))) (Nat.add (Nat.mul 4 (bN (adj a1 y))) (Nat.mul 8 (bN (adj a2 y)))))
        250 *
        (if Nat.beq m4 0 then qAtPN 16 hiQ_24 (hiFM_24.get nr4A) (hiFM_24.get nr4B)
         else if Nat.beq m4 1 then qAtPN 12 hiQ_25 (hiFM_25.get nr4A) (hiFM_25.get nr4B)
         else if Nat.beq m4 3 then qAtPN 10 hiQ_26 (hiFM_26.get nr4A) (hiFM_26.get nr4B)
         else if Nat.beq m4 7 then qAtPN 9 hiQ_27 (hiFM_27.get nr4A) (hiFM_27.get nr4B)
         else if Nat.beq m4 8 then qAtPN 12 hiQ_28 (hiFM_28.get nr4A) (hiFM_28.get nr4B)
         else if Nat.beq m4 9 then qAtPN 10 hiQ_29 (hiFM_29.get nr4A) (hiFM_29.get nr4B)
         else if Nat.beq m4 12 then qAtPN 9 hiQ_30 (hiFM_30.get nr4A) (hiFM_30.get nr4B)
         else if Nat.beq m4 13 then qAtPN 8 hiQ_31 (hiFM_31.get nr4A) (hiFM_31.get nr4B)
         else if Nat.beq m4 24 then qAtPN 10 hiQ_32 (hiFM_32.get nr4A) (hiFM_32.get nr4B)
         else if Nat.beq m4 25 then qAtPN 9 hiQ_33 (hiFM_33.get nr4A) (hiFM_33.get nr4B)
         else if Nat.beq m4 26 then qAtPN 8 hiQ_34 (hiFM_34.get nr4A) (hiFM_34.get nr4B)
         else if Nat.beq m4 30 then qAtPN 7 hiQ_35 (hiFM_35.get nr4A) (hiFM_35.get nr4B)
         else 0) := by
      simp only [finSum_mul_left]
      apply Int.mul_nonneg (by decide : (0 : Int) ≤ 250)
      apply finSum_nonneg; intro u; apply finSum_nonneg; intro a1; apply finSum_nonneg; intro a2
      let m4 := Nat.add (bN (adj r u)) (Nat.add (Nat.mul 2 (bN (adj r a1))) (Nat.add (Nat.mul 4 (bN (adj r a2))) (Nat.add (Nat.mul 8 (bN (adj u a1))) (Nat.add (Nat.mul 16 (bN (adj u a2))) (Nat.mul 32 (bN (adj a1 a2)))))))
      by_cases c0 : Nat.beq m4 0 = true
      · simp only [m4] at c0; simp only [c0, ↓reduceIte]; exact hk4_one 16 hiBlk_24 hiQ_24 hiFM_24 hiQ_ok_24 rfl u a1 a2
      · by_cases c1 : Nat.beq m4 1 = true
        · simp only [m4] at c0 c1; simp only [c0, c1, ↓reduceIte]; exact hk4_one 12 hiBlk_25 hiQ_25 hiFM_25 hiQ_ok_25 rfl u a1 a2
        · by_cases c3 : Nat.beq m4 3 = true
          · simp only [m4] at c0 c1 c3; simp only [c0, c1, c3, ↓reduceIte]; exact hk4_one 10 hiBlk_26 hiQ_26 hiFM_26 hiQ_ok_26 rfl u a1 a2
          · by_cases c7 : Nat.beq m4 7 = true
            · simp only [m4] at c0 c1 c3 c7; simp only [c0, c1, c3, c7, ↓reduceIte]; exact hk4_one 9 hiBlk_27 hiQ_27 hiFM_27 hiQ_ok_27 rfl u a1 a2
            · by_cases c8 : Nat.beq m4 8 = true
              · simp only [m4] at c0 c1 c3 c7 c8; simp only [c0, c1, c3, c7, c8, ↓reduceIte]; exact hk4_one 12 hiBlk_28 hiQ_28 hiFM_28 hiQ_ok_28 rfl u a1 a2
              · by_cases c9 : Nat.beq m4 9 = true
                · simp only [m4] at c0 c1 c3 c7 c8 c9; simp only [c0, c1, c3, c7, c8, c9, ↓reduceIte]; exact hk4_one 10 hiBlk_29 hiQ_29 hiFM_29 hiQ_ok_29 rfl u a1 a2
                · by_cases c12 : Nat.beq m4 12 = true
                  · simp only [m4] at c0 c1 c3 c7 c8 c9 c12; simp only [c0, c1, c3, c7, c8, c9, c12, ↓reduceIte]; exact hk4_one 9 hiBlk_30 hiQ_30 hiFM_30 hiQ_ok_30 rfl u a1 a2
                  · by_cases c13 : Nat.beq m4 13 = true
                    · simp only [m4] at c0 c1 c3 c7 c8 c9 c12 c13; simp only [c0, c1, c3, c7, c8, c9, c12, c13, ↓reduceIte]; exact hk4_one 8 hiBlk_31 hiQ_31 hiFM_31 hiQ_ok_31 rfl u a1 a2
                    · by_cases c24 : Nat.beq m4 24 = true
                      · simp only [m4] at c0 c1 c3 c7 c8 c9 c12 c13 c24; simp only [c0, c1, c3, c7, c8, c9, c12, c13, c24, ↓reduceIte]; exact hk4_one 10 hiBlk_32 hiQ_32 hiFM_32 hiQ_ok_32 rfl u a1 a2
                      · by_cases c25 : Nat.beq m4 25 = true
                        · simp only [m4] at c0 c1 c3 c7 c8 c9 c12 c13 c24 c25; simp only [c0, c1, c3, c7, c8, c9, c12, c13, c24, c25, ↓reduceIte]; exact hk4_one 9 hiBlk_33 hiQ_33 hiFM_33 hiQ_ok_33 rfl u a1 a2
                        · by_cases c26 : Nat.beq m4 26 = true
                          · simp only [m4] at c0 c1 c3 c7 c8 c9 c12 c13 c24 c25 c26; simp only [c0, c1, c3, c7, c8, c9, c12, c13, c24, c25, c26, ↓reduceIte]; exact hk4_one 8 hiBlk_34 hiQ_34 hiFM_34 hiQ_ok_34 rfl u a1 a2
                          · by_cases c30 : Nat.beq m4 30 = true
                            · simp only [m4] at c0 c1 c3 c7 c8 c9 c12 c13 c24 c25 c26 c30; simp only [c0, c1, c3, c7, c8, c9, c12, c13, c24, c25, c26, c30, ↓reduceIte]; exact hk4_one 7 hiBlk_35 hiQ_35 hiFM_35 hiQ_ok_35 rfl u a1 a2
                            · simp only [m4] at c0 c1 c3 c7 c8 c9 c12 c13 c24 c25 c26 c30; simp only [c0, c1, c3, c7, c8, c9, c12, c13, c24, c25, c26, c30, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0
    exact Int.add_nonneg (Int.add_nonneg hk1 hk2) (Int.add_nonneg hk3 hk4)

  -- 3. Combine: `sumTuple 5 n F ≥ 0` ==> `sumTuple 5 n SymF = 120 * sumTuple 5 n F ≥ 0`!
  let F : (Fin 5 → Fin n) → Int := fun t => hiTotalGen adj r (t 0) (t 1) (t 2) (t 3) (t 4)
  have hF_nn : 0 ≤ sumTuple 5 n F := by
    have hEq : sumTuple 5 n F =
        sumTuple 5 n (fun t => hiPolSumGen adj r (t 0) (t 1) (t 2) (t 3) (t 4)) +
        1200 * sumTuple 5 n (fun t => hiBlkSumGen adj r (t 0) (t 1) (t 2) (t 3) (t 4)) := by
      unfold F hiTotalGen
      rw [sumTuple_add, sumTuple_mul_left]
    rw [hEq]
    exact Int.add_nonneg hpol_nn (Int.mul_nonneg (by decide : (0 : Int) ≤ 1200) hblk_nn)
  have hSym_nn : 0 ≤ sumTuple 5 n (fun t => sumAllPerm 5 (fun p => F (fun i => t (p i)))) := by
    rw [sumTuple_sumAllPerm]
    have h120 : 0 ≤ sumAllPerm 5 (fun _ => 1) := by
      unfold sumAllPerm; apply sumTuple_nonneg; intro p; cases isInjFin 5 p <;> simp
    exact Int.mul_nonneg h120 hF_nn
  exact hi_contra_finish hn hsym htf r hSym_nn

end NutzV9.HiProof
