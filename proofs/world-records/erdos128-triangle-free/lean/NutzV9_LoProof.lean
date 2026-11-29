/-
  Erdős #128 Pure Lean 4 Certificate: Complete Pure-Kernel LO Branch Theorem!
  Proves `lo_branch_impossible`: NO finite triangle-free graph `G` with `forall u, 250 * deg u ≤ 91 * n`
  can violate `12500 * dirEdges n adj S ≤ 2 * 329 * n^2` for all half-subsets `S`.
  ZERO Mathlib, ZERO sorry, ZERO native_decide, ZERO custom axioms!
-/

import NutzV9_Types
import NutzV9_FiniteReduction
import NutzV9_Symmetry
import NutzV9_CanonFast
import NutzV9_PSD
import NutzV9_LoCertData
import NutzV9_LoCanon
import NutzV9_LoGram
import NutzV9_LoCoset
import NutzV9_LoEval
import NutzV9_LoModels

namespace NutzV9.LoProof

open NutzV9 NutzV9.Finite NutzV9.Symmetry NutzV9.Fast NutzV9.PSD
open NutzV9.LoCertData NutzV9.LoCanon NutzV9.LoGram NutzV9.LoCoset NutzV9.LoEval NutzV9.LoModels

set_option maxHeartbeats 8000000

/-! ### 1. Nested 7-Tuple Sum Unrolling & `countTrue` Helpers -/

private theorem sumTuple7_eq {n : Nat} (g : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumTuple 7 n (fun t => g (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) =
    finSum n fun p0 => finSum n fun p1 => finSum n fun p2 => finSum n fun p3 =>
      finSum n fun p4 => finSum n fun p5 => finSum n fun p6 =>
        g p0 p1 p2 p3 p4 p5 p6 := rfl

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

/-! ### 2. The 4 Reusable LO Policy Sum Non-Negativity Lemmas -/

private theorem lo_unif_sum_nonneg {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w) :
    0 ≤ finSum n (fun x => finSum n (fun y => unifLoInt (adj x y))) := by
  have h := sound_uniform_half (B_num := 329) (B_den := 12500) hfrac
  have hq : quadInt n adj (fun _ => 1) = finSum n (fun x => finSum n (fun y => b2i (adj x y))) := by
    unfold quadInt; exact finSum_congr fun x => finSum_congr fun y => by simp
  have hexp : finSum n (fun x => finSum n (fun y => unifLoInt (adj x y))) =
      6250000 * quadInt n adj (fun _ => 1) - 1316000 * ((n : Int) * (n : Int)) := by
    rw [hq]
    have hpt : ∀ x y : Fin n, unifLoInt (adj x y) = 6250000 * b2i (adj x y) - 1316000 := fun _ _ => rfl
    rw [finSum_congr (fun x => by rw [finSum_congr (fun y => hpt x y), finSum_sub, finSum_mul_left, finSum_const])]
    rw [finSum_sub, finSum_mul_left, finSum_const]
    have hre : (n : Int) * ((n : Int) * 1316000) = 1316000 * ((n : Int) * (n : Int)) := by ac_rfl
    rw [hre]
  rw [hexp]
  have hre2 : 8 * 329 * (n : Int) * (n : Int) = 2632 * ((n : Int) * (n : Int)) := by
    have : (8 : Int) * 329 = 2632 := rfl
    calc 8 * 329 * (n : Int) * (n : Int) = (8 * 329) * ((n : Int) * (n : Int)) := by ac_rfl
      _ = 2632 * ((n : Int) * (n : Int)) := by rw [this]
  omega

private theorem lo_exact4s2_sum_nonneg {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w)
    (S : Fin n → Bool) (hS : n ≤ 2 * countTrue n S) :
    0 ≤ finSum n (fun x => finSum n (fun y => exact4s2LoInt (S x) (S y) (adj x y))) := by
  have h := sound_exact_4s2 hn (B_num := 329) (B_den := 12500) hfrac S hS
  have hde := dirEdges_eq_finSum n adj S
  unfold quadInt at hde
  have hs : finSum n (fun x => finSum n (fun y => b2i (S x) * b2i (S y))) =
      (countTrue n S : Int) * (countTrue n S : Int) := by
    rw [finSum_congr (fun x => finSum_mul_left (b2i (S x)) (fun y => b2i (S y))),
        finSum_mul_right, finSum_bool_eq_countTrue]
  have hpt : ∀ x y : Fin n, exact4s2LoInt (S x) (S y) (adj x y) =
      25000000 * (b2i (adj x y) * b2i (S x) * b2i (S y)) - 5264000 * (b2i (S x) * b2i (S y)) := fun x y => by
    unfold exact4s2LoInt; cases S x <;> cases S y <;> cases adj x y <;> rfl
  rw [finSum_congr (fun x => by
    rw [finSum_congr (fun y => hpt x y), finSum_sub, finSum_mul_left, finSum_mul_left]),
    finSum_sub, finSum_mul_left, finSum_mul_left, ← hde, hs]
  have h1 : (25000000 : Int) * (dirEdges n adj S : Int) = 2000 * (12500 * (dirEdges n adj S : Int)) := by omega
  have h2 : (5264000 : Int) * ((countTrue n S : Int) * (countTrue n S : Int)) =
      2000 * (8 * 329 * (countTrue n S : Int) * (countTrue n S : Int)) := by
    have : (5264000 : Int) = 2000 * (8 * 329) := rfl
    calc 5264000 * ((countTrue n S : Int) * (countTrue n S : Int))
      _ = (2000 * (8 * 329)) * ((countTrue n S : Int) * (countTrue n S : Int)) := by rw [this]
      _ = 2000 * (8 * 329 * (countTrue n S : Int) * (countTrue n S : Int)) := by ac_rfl
  omega

private theorem lo_pad_sum_nonneg {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (hdeg : ∀ u : Fin n, 250 * (deg n adj u : Int) ≤ 91 * (n : Int))
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w)
    (ei : Nat) (hei : 0 < ei) (S : Fin n → Bool) :
    0 ≤ finSum n (fun x => finSum n (fun y => padLoInt ei (S x) (S y) (adj x y))) := by
  have h := sound_pad_4s2 hn hsym (B_num := 329) (B_den := 12500)
    (d0_num := 91) (d0_den := 250) (eps_num := (ei : Int)) (eps_den := 10000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hdeg hfrac S
  dsimp only at h
  let s : Int := countTrue n S
  let δ2 : Int := (n : Int) - 2 * s
  let eI : Int := (ei : Int)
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
  have hpt : ∀ x y : Fin n, padLoInt ei (S x) (S y) (adj x y) =
      (25000000 * eI) * (b2i (adj x y) * b2i (S x) * b2i (S y)) +
      (455 * 25000000) * ((1 - 2 * b2i (S x)) * (1 - 2 * b2i (S y))) +
      (455 * (eI * eI)) +
      (455 * (5000 * eI)) * ((1 - 2 * b2i (S x)) + (1 - 2 * b2i (S y))) -
      (5264000 * eI) * (b2i (S x) * b2i (S y)) := fun x y => by
    unfold padLoInt
    dsimp only [eI]
    rw [Int.mul_add 455, Int.mul_add 455, ← Int.mul_assoc 455 25000000, ← Int.mul_assoc 455 (5000 * (ei : Int))]
    omega
  rw [finSum_congr (fun x => by
    rw [finSum_congr (fun y => hpt x y), finSum_sub, finSum_add, finSum_add, finSum_add,
        finSum_mul_left (25000000 * eI), finSum_mul_left (455 * 25000000), finSum_const,
        finSum_mul_left (455 * (5000 * eI)), finSum_mul_left (5264000 * eI)])]
  rw [finSum_sub, finSum_add, finSum_add, finSum_add,
      finSum_mul_left (25000000 * eI), finSum_mul_left (455 * 25000000), finSum_const,
      finSum_mul_left (455 * (5000 * eI)), finSum_mul_left (5264000 * eI),
      ← hde, hd2, hd1, hs2]
  have hconst : (n : Int) * ((n : Int) * (455 * (eI * eI))) = (455 * (eI * eI)) * ((n : Int) * (n : Int)) := by ac_rfl
  rw [hconst]
  have heq_l : 64 * 329 * 250 * eI * 10000 * s * s = 10000 * ((5264000 * eI) * (s * s)) := by
    have c0 : (64 : Int) * 329 * 250 * 10000 = 10000 * 5264000 := rfl
    calc 64 * 329 * 250 * eI * 10000 * s * s
      _ = (64 * 329 * 250 * 10000) * (eI * (s * s)) := by ac_rfl
      _ = (10000 * 5264000) * (eI * (s * s)) := by rw [c0]
      _ = 10000 * ((5264000 * eI) * (s * s)) := by ac_rfl
  have heq_r : 12500 * (8 * 250 * eI * 10000 * (dirEdges n adj S : Int) +
      91 * (10000 * 10000 * δ2 * δ2 + 4 * eI * eI * (n : Int) * (n : Int) + 4 * eI * 10000 * (n : Int) * δ2)) =
      10000 * ((25000000 * eI) * (dirEdges n adj S : Int) + (455 * 25000000) * (δ2 * δ2) +
               (455 * (eI * eI)) * ((n : Int) * (n : Int)) + (455 * (5000 * eI)) * (2 * (n : Int) * δ2)) := by
    have c1 : (12500 : Int) * (8 * 250 * 10000) = 10000 * 25000000 := rfl
    have c2 : (12500 : Int) * (91 * (10000 * 10000)) = 10000 * (455 * 25000000) := rfl
    have c3 : (12500 : Int) * (91 * 4) = 10000 * 455 := rfl
    have c4 : (12500 : Int) * (91 * (4 * 10000)) = 10000 * (455 * 5000 * 2) := rfl
    rw [Int.mul_add 91, Int.mul_add 91, Int.mul_add 12500, Int.mul_add 12500, Int.mul_add 12500]
    have t1 : 12500 * (8 * 250 * eI * 10000 * (dirEdges n adj S : Int)) = 10000 * ((25000000 * eI) * (dirEdges n adj S : Int)) := by
      calc _ = (12500 * (8 * 250 * 10000)) * (eI * (dirEdges n adj S : Int)) := by ac_rfl
        _ = (10000 * 25000000) * (eI * (dirEdges n adj S : Int)) := by rw [c1]
        _ = _ := by ac_rfl
    have t2 : 12500 * (91 * (10000 * 10000 * δ2 * δ2)) = 10000 * ((455 * 25000000) * (δ2 * δ2)) := by
      calc _ = (12500 * (91 * (10000 * 10000))) * (δ2 * δ2) := by ac_rfl
        _ = (10000 * (455 * 25000000)) * (δ2 * δ2) := by rw [c2]
        _ = _ := by ac_rfl
    have t3 : 12500 * (91 * (4 * eI * eI * (n : Int) * (n : Int))) = 10000 * ((455 * (eI * eI)) * ((n : Int) * (n : Int))) := by
      calc _ = (12500 * (91 * 4)) * ((eI * eI) * ((n : Int) * (n : Int))) := by ac_rfl
        _ = (10000 * 455) * ((eI * eI) * ((n : Int) * (n : Int))) := by rw [c3]
        _ = _ := by ac_rfl
    have t4 : 12500 * (91 * (4 * eI * 10000 * (n : Int) * δ2)) = 10000 * ((455 * (5000 * eI)) * (2 * (n : Int) * δ2)) := by
      calc _ = (12500 * (91 * (4 * 10000))) * (eI * ((n : Int) * δ2)) := by ac_rfl
        _ = (10000 * (455 * 5000 * 2)) * (eI * ((n : Int) * δ2)) := by rw [c4]
        _ = _ := by ac_rfl
    rw [t1, t2, t3, t4, Int.mul_add, Int.mul_add, Int.mul_add]; omega
  change 64 * 329 * 250 * eI * 10000 * s * s ≤
      12500 * (8 * 250 * eI * 10000 * (dirEdges n adj S : Int) +
        91 * (10000 * 10000 * δ2 * δ2 + 4 * eI * eI * (n : Int) * (n : Int) + 4 * eI * 10000 * (n : Int) * δ2)) at h
  omega

private theorem mul3_dist (K W A B C X Y Z : Int) :
    K * (A * X + B * Y + C * Z) - W * X =
    (K * A - W) * X + (K * B) * Y + (K * C) * Z := by
  rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_assoc K A X, Int.mul_assoc K B Y, Int.mul_assoc K C Z]; omega

private theorem lo_tau_sum_nonneg {n : Nat} {adj : Fin n → Fin n → Bool}
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w)
    (Fix Fill : Fin n → Bool)
    (hdisj : ∀ u, Fix u = true → Fill u = false)
    (hfix : 2 * countTrue n Fix ≤ n)
    (hcov : n ≤ 2 * (countTrue n Fix + countTrue n Fill)) :
    0 ≤ finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
      tauLoInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y))))) := by
  have h := sound_exact_tau (B_num := 329) (B_den := 12500) hfrac Fix Fill hdisj hfix hcov
  dsimp only at h
  let a : Int := countTrue n Fix
  let c : Int := countTrue n Fill
  let t : Int := (n : Int) - 2 * a
  let w : Fin n → Int := fun u => 2 * c * b2i (Fix u) + t * b2i (Fill u)
  have hsum_c : finSum n (fun u => b2i (Fill u)) = c := finSum_bool_eq_countTrue Fill
  have hsum_t : finSum n (fun u => 1 - 2 * b2i (Fix u)) = t := by
    rw [finSum_sub, finSum_const, finSum_mul_left, finSum_bool_eq_countTrue, Int.mul_one]
  have hc2 : finSum n (fun a1 => finSum n (fun a2 => b2i (Fill a1) * b2i (Fill a2))) = c * c := by
    rw [finSum_congr (fun a1 => finSum_mul_left (b2i (Fill a1)) (fun a2 => b2i (Fill a2))),
        finSum_mul_right, hsum_c]
  have hct : finSum n (fun a1 => finSum n (fun a2 =>
      b2i (Fill a1) * (1 - 2 * b2i (Fix a2)) + b2i (Fill a2) * (1 - 2 * b2i (Fix a1)))) = 2 * c * t := by
    rw [finSum_congr (fun a1 => by rw [finSum_add, finSum_mul_left, hsum_t, finSum_mul_right, hsum_c])]
    rw [finSum_add, finSum_mul_right, hsum_c, finSum_mul_left, hsum_t]
    rw [Int.mul_assoc]; omega
  have ht2 : finSum n (fun a1 => finSum n (fun a2 =>
      (1 - 2 * b2i (Fix a1)) * (1 - 2 * b2i (Fix a2)))) = t * t := by
    rw [finSum_congr (fun a1 => finSum_mul_left (1 - 2 * b2i (Fix a1)) (fun a2 => 1 - 2 * b2i (Fix a2))),
        finSum_mul_right, hsum_t]
  have hcomm : finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
      tauLoInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y))))) =
      finSum n (fun x => finSum n (fun y => finSum n (fun a1 => finSum n (fun a2 =>
      tauLoInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y))))) := by
    rw [finSum_congr (fun a1 => finSum_comm _), finSum_comm]
    apply finSum_congr; intro x
    rw [finSum_congr (fun a1 => finSum_comm _), finSum_comm]
  rw [hcomm]
  have hinner : ∀ x y : Fin n,
      finSum n (fun a1 => finSum n (fun a2 =>
        tauLoInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y))) =
      6250000 * (b2i (adj x y) * w x * w y) - 1316000 * (c * c) := by
    intro x y
    have hpt : ∀ a1 a2 : Fin n,
        tauLoInt (Fix a1) (Fix a2) (Fill a1) (Fill a2) (Fix x) (Fix y) (Fill x) (Fill y) (adj x y) =
        (6250000 * (4 * b2i (adj x y) * b2i (Fix x) * b2i (Fix y)) - 1316000) * (b2i (Fill a1) * b2i (Fill a2)) +
        (6250000 * (b2i (adj x y) * (b2i (Fix x) * b2i (Fill y) + b2i (Fill x) * b2i (Fix y)))) *
          (b2i (Fill a1) * (1 - 2 * b2i (Fix a2)) + b2i (Fill a2) * (1 - 2 * b2i (Fix a1))) +
        (6250000 * (b2i (adj x y) * b2i (Fill x) * b2i (Fill y))) *
          ((1 - 2 * b2i (Fix a1)) * (1 - 2 * b2i (Fix a2))) := fun a1 a2 => by
      unfold tauLoInt
      dsimp only
      cases adj x y
      · simp only [b2i, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.zero_sub, Int.zero_add, Int.add_zero]
        rw [Int.neg_mul]
      · simp only [b2i, ↓reduceIte, Int.mul_one, Int.one_mul]
        exact mul3_dist 6250000 1316000 _ _ _ _ _ _
    rw [finSum_congr (fun a1 => by
      rw [finSum_congr (fun a2 => hpt a1 a2), finSum_add, finSum_add,
          finSum_mul_left (6250000 * (4 * b2i (adj x y) * b2i (Fix x) * b2i (Fix y)) - 1316000),
          finSum_mul_left (6250000 * (b2i (adj x y) * (b2i (Fix x) * b2i (Fill y) + b2i (Fill x) * b2i (Fix y)))),
          finSum_mul_left (6250000 * (b2i (adj x y) * b2i (Fill x) * b2i (Fill y)))]),
      finSum_add, finSum_add,
      finSum_mul_left (6250000 * (4 * b2i (adj x y) * b2i (Fix x) * b2i (Fix y)) - 1316000),
      finSum_mul_left (6250000 * (b2i (adj x y) * (b2i (Fix x) * b2i (Fill y) + b2i (Fill x) * b2i (Fix y)))),
      finSum_mul_left (6250000 * (b2i (adj x y) * b2i (Fill x) * b2i (Fill y))),
      hc2, hct, ht2]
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
    exact (mul3_dist 6250000 1316000 _ _ _ _ _ _).symm
  rw [finSum_congr (fun x => finSum_congr (fun y => hinner x y)),
      finSum_congr (fun x => by rw [finSum_sub, finSum_mul_left, finSum_const]),
      finSum_sub, finSum_mul_left, finSum_const]
  change 0 ≤ 6250000 * quadInt n adj w - (n : Int) * ((n : Int) * (1316000 * (c * c)))
  have h1 : 6250000 * quadInt n adj w = 500 * (12500 * quadInt n adj w) := by omega
  have h2 : (n : Int) * ((n : Int) * (1316000 * (c * c))) = 500 * (8 * 329 * (n : Int) * (n : Int) * c * c) := by
    have : (1316000 : Int) = 500 * (8 * 329) := rfl
    calc (n : Int) * ((n : Int) * (1316000 * (c * c)))
      _ = 1316000 * ((n : Int) * (n : Int) * c * c) := by ac_rfl
      _ = (500 * (8 * 329)) * ((n : Int) * (n : Int) * c * c) := by rw [this]
      _ = 500 * (8 * 329 * (n : Int) * (n : Int) * c * c) := by ac_rfl
  change 8 * 329 * (n : Int) * (n : Int) * c * c ≤ 12500 * quadInt n adj w at h
  omega

/-! ### 3. Reusable LO PSD Block Non-Negativity Helpers (`extra = 1, 2, 3`) -/

private theorem psd1_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (f : Fin n → Nat) :
    0 ≤ finSum n (fun x => finSum n (fun y => qAtPN nf q (f x) (f y))) := by
  rw [← hnf]
  have h := gram_psd_sum hchk 1 n (fun t => f (t ⟨0, by omega⟩))
  simpa [sumTuple, consFin] using h

private theorem psd2_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (f : Fin n → Fin n → Nat) :
    0 ≤ finSum n (fun a0 => finSum n (fun a1 => finSum n (fun b0 => finSum n (fun b1 =>
      qAtPN nf q (f a0 a1) (f b0 b1))))) := by
  rw [← hnf]
  have h := gram_psd_sum hchk 2 n (fun t => f (t ⟨0, by omega⟩) (t ⟨1, by omega⟩))
  simpa [sumTuple, consFin] using h

private theorem psd3_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (f : Fin n → Fin n → Fin n → Nat) :
    0 ≤ finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 =>
        finSum n (fun b0 => finSum n (fun b1 => finSum n (fun b2 =>
          qAtPN nf q (f a0 a1 a2) (f b0 b1 b2))))))) := by
  rw [← hnf]
  have h := gram_psd_sum hchk 3 n (fun t => f (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) (t ⟨2, by omega⟩))
  simpa [sumTuple, consFin] using h

private theorem psd3_extra_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (f : Fin n → Fin n → Fin n → Nat) :
    0 ≤ finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 =>
        finSum n (fun b0 => finSum n (fun b1 => finSum n (fun b2 => finSum n (fun _u =>
          qAtPN nf q (f a0 a1 a2) (f b0 b1 b2)))))))) := by
  have h1 : finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 =>
      finSum n (fun b0 => finSum n (fun b1 => finSum n (fun b2 => finSum n (fun _u =>
        qAtPN nf q (f a0 a1 a2) (f b0 b1 b2)))))))) =
      (n : Int) * finSum n (fun a0 => finSum n (fun a1 => finSum n (fun a2 =>
        finSum n (fun b0 => finSum n (fun b1 => finSum n (fun b2 =>
          qAtPN nf q (f a0 a1 a2) (f b0 b1 b2))))))) := by
    simp only [finSum_const, finSum_mul_left]
  rw [h1]
  exact Int.mul_nonneg (Int.ofNat_nonneg n) (psd3_nonneg hchk nf hnf n f)

private theorem weighted_psd1_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (wt : Fin n → Int) (hwt : 0 ≤ finSum n wt) (f : Fin n → Nat) :
    0 ≤ finSum n (fun a => finSum n (fun b_ => finSum n (fun w => wt w * qAtPN nf q (f a) (f b_)))) := by
  have h1 : finSum n (fun a => finSum n (fun b_ => finSum n (fun w => wt w * qAtPN nf q (f a) (f b_)))) =
      finSum n wt * finSum n (fun a => finSum n (fun b_ => qAtPN nf q (f a) (f b_))) := by
    simp only [finSum_mul_right, finSum_mul_left]
  rw [h1]
  exact Int.mul_nonneg hwt (psd1_nonneg hchk nf hnf n f)

private theorem weighted_psd1_extra_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (wt : Fin n → Int) (hwt : 0 ≤ finSum n wt) (f : Fin n → Nat) :
    0 ≤ finSum n (fun a => finSum n (fun b_ => finSum n (fun w => finSum n (fun _u =>
      wt w * qAtPN nf q (f a) (f b_))))) := by
  have h1 : finSum n (fun a => finSum n (fun b_ => finSum n (fun w => finSum n (fun _u =>
      wt w * qAtPN nf q (f a) (f b_))))) =
      (n : Int) * finSum n (fun a => finSum n (fun b_ => finSum n (fun w => wt w * qAtPN nf q (f a) (f b_)))) := by
    simp only [finSum_const, finSum_mul_left]
  rw [h1]
  exact Int.mul_nonneg (Int.ofNat_nonneg n) (weighted_psd1_nonneg hchk nf hnf n wt hwt f)

private theorem weighted_psd2_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (wt : Fin n → Int) (hwt : 0 ≤ finSum n wt) (f : Fin n → Fin n → Nat) :
    0 ≤ finSum n (fun a0 => finSum n (fun a1 => finSum n (fun b0 => finSum n (fun b1 => finSum n (fun w =>
      wt w * qAtPN nf q (f a0 a1) (f b0 b1)))))) := by
  have h1 : finSum n (fun a0 => finSum n (fun a1 => finSum n (fun b0 => finSum n (fun b1 => finSum n (fun w =>
      wt w * qAtPN nf q (f a0 a1) (f b0 b1)))))) =
      finSum n wt * finSum n (fun a0 => finSum n (fun a1 => finSum n (fun b0 => finSum n (fun b1 =>
        qAtPN nf q (f a0 a1) (f b0 b1))))) := by
    simp only [finSum_mul_right, finSum_mul_left]
  rw [h1]
  exact Int.mul_nonneg hwt (psd2_nonneg hchk nf hnf n f)

private theorem weighted_psd2_extra_nonneg {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (n : Nat) (wt : Fin n → Int) (hwt : 0 ≤ finSum n wt) (f : Fin n → Fin n → Nat) :
    0 ≤ finSum n (fun a0 => finSum n (fun a1 => finSum n (fun b0 => finSum n (fun b1 => finSum n (fun w => finSum n (fun _u =>
      wt w * qAtPN nf q (f a0 a1) (f b0 b1))))))) := by
  have h1 : finSum n (fun a0 => finSum n (fun a1 => finSum n (fun b0 => finSum n (fun b1 => finSum n (fun w => finSum n (fun _u =>
      wt w * qAtPN nf q (f a0 a1) (f b0 b1))))))) =
      (n : Int) * finSum n (fun a0 => finSum n (fun a1 => finSum n (fun b0 => finSum n (fun b1 => finSum n (fun w =>
        wt w * qAtPN nf q (f a0 a1) (f b0 b1)))))) := by
    simp only [finSum_const, finSum_mul_left]
  rw [h1]
  exact Int.mul_nonneg (Int.ofNat_nonneg n) (weighted_psd2_nonneg hchk nf hnf n wt hwt f)

private theorem loTotalGen_map {α β : Type} (E1 : α → α → Bool) (E2 : β → β → Bool) (φ : β → α)
    (hφ : ∀ i j, E1 (φ i) (φ j) = E2 i j) (v0 v1 v2 v3 v4 v5 v6 : β) :
    loTotalGen E1 (φ v0) (φ v1) (φ v2) (φ v3) (φ v4) (φ v5) (φ v6) =
    loTotalGen E2 v0 v1 v2 v3 v4 v5 v6 := by
  have h1 : loTotalGen E1 (φ v0) (φ v1) (φ v2) (φ v3) (φ v4) (φ v5) (φ v6) =
      loTotalGen (fun i j => E1 (φ i) (φ j)) v0 v1 v2 v3 v4 v5 v6 := rfl
  rw [h1]
  have heq : (fun i j => E1 (φ i) (φ j)) = E2 := funext fun i => funext fun j => hφ i j
  rw [heq]

private theorem lo_sym_neg_pt {n : Nat} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (t : Fin 7 → Fin n) :
    sumAllPerm 7 (fun p => loTotalGen adj (t (p 0)) (t (p 1)) (t (p 2)) (t (p 3)) (t (p 4)) (t (p 5)) (t (p 6))) ≤ -1 := by
  let H : Fin 7 → Fin 7 → Bool := fun i j => adj (t i) (t j)
  have hH_sym : ∀ u v, H u v = H v u := fun u v => hsym (t u) (t v)
  have hH_tf : ∀ u v w, H u v = true → H v w = true → H u w = false := fun u v w => htf (t u) (t v) (t w)
  obtain ⟨m, hm, π, hπ_inj, hmatch⟩ := lo_canon_iso H hH_sym hH_tf
  have hrew : sumAllPerm 7 (fun p => loTotalGen adj (t (p 0)) (t (p 1)) (t (p 2)) (t (p 3)) (t (p 4)) (t (p 5)) (t (p 6))) =
      sumAllPerm 7 (fun p => loTotalGen (fun i j : Fin 7 => hedge 7 (loCanonMasks[7]!)[m]! i.val j.val)
        (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
    rw [← sumAllPerm_comp_left π hπ_inj (fun p => loTotalGen adj (t (p 0)) (t (p 1)) (t (p 2)) (t (p 3)) (t (p 4)) (t (p 5)) (t (p 6)))]
    apply sumAllPerm_congr; intro p _
    have hed_eq : ∀ i j : Fin 7, adj (t (π i)) (t (π j)) = hedge 7 (loCanonMasks[7]!)[m]! i.val j.val := hmatch
    exact loTotalGen_map adj (fun i j : Fin 7 => hedge 7 (loCanonMasks[7]!)[m]! i.val j.val)
      (fun i => t (π i)) hed_eq (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)
  have hlt := lo_all_107_neg m hm
  rw [hrew]
  exact Int.le_sub_one_of_lt hlt

private theorem false_of_nonneg_le_neg_pow {k n : Nat} (hn : 0 < n) {s : Int}
    (h1 : 0 ≤ s) (h2 : s ≤ ((n ^ k : Nat) : Int) * (-1)) : False := by
  have hpos : 0 < n ^ k := Nat.pow_pos hn
  omega

private theorem lo_contra_finish {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (hSym_nn : 0 ≤ sumTuple 7 n (fun t => sumAllPerm 7 (fun p =>
      loTotalGen adj (t (p 0)) (t (p 1)) (t (p 2)) (t (p 3)) (t (p 4)) (t (p 5)) (t (p 6))))) : False := by
  have hle := sumTuple_le (fun t => lo_sym_neg_pt hsym htf t)
  rw [sumTuple_const] at hle
  exact false_of_nonneg_le_neg_pow hn hSym_nn hle

/-! ### 4. Complete LO Branch Impossibility Theorem (`lo_branch_impossible`) -/

theorem lo_branch_impossible {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (hcontra : ∀ S : Fin n → Bool, 2 * countTrue n S + 1 ≥ n →
      2 * 329 * (n : Int) * (n : Int) < 12500 * (dirEdges n adj S : Int))
    (hlo : ∀ u : Fin n, 250 * deg n adj u ≤ 91 * n) : False := by
  have hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * 329 * (n : Int) * (n : Int) * D * D < 12500 * quadInt n adj w :=
    fun _ hD => frac_quad_gt_int hsym hirr (B_num := 329) (B_den := 12500) (by omega) hcontra hD
  have hdeg_lo : ∀ u : Fin n, 250 * (deg n adj u : Int) ≤ 91 * (n : Int) := fun u => by
    have := hlo u; omega
  have hdeg_half : ∀ u : Fin n, 2 * deg n adj u ≤ n := fun u => by
    have := hlo u; omega
  have hnot_deg : ∀ u : Fin n, n ≤ 2 * countTrue n (fun v => !(adj u v)) := fun u => by
    have hc := countTrue_compl (fun v => adj u v)
    have hd := hdeg_half u
    rw [countTrue_eq_deg] at hc; omega
  have hw250 : 0 ≤ finSum n (fun _ : Fin n => (250 : Int)) := by rw [finSum_const]; omega
  have hwLo : ∀ r0 : Fin n, 0 ≤ finSum n (fun w : Fin n => 91 - 250 * b2i (adj r0 w)) := fun r0 => by
    rw [finSum_sub, finSum_const, finSum_mul_left, finSum_b2i_deg]
    have := hdeg_lo r0; omega

  -- 1. Policy sum non-negativity (`sumTuple 7 n loPolSumGen ≥ 0`)!
  have hpol_unif : 0 ≤ sumTuple 7 n (fun t => loUnifGen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loUnifGen
    simp only [finSum_mul_left]
    exact Int.mul_nonneg (by omega) (finSum_nonneg fun _ => finSum_nonneg fun _ =>
      finSum_nonneg fun _ => finSum_nonneg fun _ => finSum_nonneg fun _ => lo_unif_sum_nonneg hn hfrac)

  have hpol_k3 : 0 ≤ sumTuple 7 n (fun t => loK3PolGen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loK3PolGen
    apply finSum_nonneg; intro r0; apply finSum_nonneg; intro r1; apply finSum_nonneg; intro r2
    simp only [finSum_add]
    have htau : 0 ≤ finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
        tauLoInt (adj r0 a1) (adj r0 a2) (!(adj r0 a1) && !(adj r1 a1)) (!(adj r0 a2) && !(adj r1 a2))
                 (adj r0 x) (adj r0 y) (!(adj r0 x) && !(adj r1 x)) (!(adj r0 y) && !(adj r1 y)) (adj x y))))) := by
      apply lo_tau_sum_nonneg hfrac (fun v => adj r0 v) (fun v => !(adj r0 v) && !(adj r1 v))
      · intro v hv; simp [hv]
      · exact hdeg_half r0
      · have hu := countTrue_union_ge (fun v => adj r0 v) (fun v => !(adj r0 v) && !(adj r1 v)) (fun v => !(adj r1 v))
          (fun v hv => by cases h0 : adj r0 v <;> simp_all)
        have hnd := hnot_deg r1; omega
    have h1 : 0 ≤ finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
        if Nat.beq (mk3 adj r0 r1 r2) 3 then
          (506307407458 : Int) *
            tauLoInt (adj r0 a1) (adj r0 a2) (!(adj r0 a1) && !(adj r1 a1)) (!(adj r0 a2) && !(adj r1 a2))
                     (adj r0 x) (adj r0 y) (!(adj r0 x) && !(adj r1 x)) (!(adj r0 y) && !(adj r1 y)) (adj x y)
        else 0)))) := by
      split
      · simp only [finSum_mul_left]; exact Int.mul_nonneg (by omega) htau
      · simp [finSum_zero]
    have h2 : 0 ≤ finSum n (fun a1 => finSum n (fun a2 => finSum n (fun x => finSum n (fun y =>
        if Nat.beq (mk3 adj r0 r1 r2) 1 then
          (1074104429 : Int) *
            tauLoInt (adj r0 a1) (adj r0 a2) (!(adj r0 a1) && !(adj r1 a1)) (!(adj r0 a2) && !(adj r1 a2))
                     (adj r0 x) (adj r0 y) (!(adj r0 x) && !(adj r1 x)) (!(adj r0 y) && !(adj r1 y)) (adj x y)
        else 0)))) := by
      split
      · simp only [finSum_mul_left]; exact Int.mul_nonneg (by omega) htau
      · simp [finSum_zero]
    omega

  have hpol_k5 : 0 ≤ sumTuple 7 n (fun t => loK5PolGen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]
    apply finSum_nonneg; intro r0; apply finSum_nonneg; intro r1; apply finSum_nonneg; intro r2
    apply finSum_nonneg; intro r3; apply finSum_nonneg; intro r4
    unfold loK5PolGen loK5PolAt
    have hpad_sc : ∀ (c : Int) (hc : 0 ≤ c) (ei : Nat) (hei : 0 < ei) (S : Fin n → Bool),
        0 ≤ finSum n (fun x => finSum n (fun y => c * padLoInt ei (S x) (S y) (adj x y))) := by
      intro c hc ei hei S
      simp only [finSum_mul_left]
      exact Int.mul_nonneg hc (lo_pad_sum_nonneg hn hsym hdeg_lo hfrac ei hei S)
    have hex_sc : ∀ (c : Int) (hc : 0 ≤ c) (S : Fin n → Bool) (hS : n ≤ 2 * countTrue n S),
        0 ≤ finSum n (fun x => finSum n (fun y => c * exact4s2LoInt (S x) (S y) (adj x y))) := by
      intro c hc S hS
      simp only [finSum_mul_left]
      exact Int.mul_nonneg hc (lo_exact4s2_sum_nonneg hn hfrac S hS)
    have hadd_nn : ∀ {f g : Fin n → Fin n → Int},
        (0 ≤ finSum n fun x => finSum n fun y => f x y) →
        (0 ≤ finSum n fun x => finSum n fun y => g x y) →
        0 ≤ finSum n fun x => finSum n fun y => f x y + g x y := by
      intro f g hf hg; simp only [finSum_add]; exact Int.add_nonneg hf hg
    split
    · exact hadd_nn (hex_sc _ (by omega) (fun v => !(adj r0 v)) (hnot_deg r0))
                    (hpad_sc _ (by omega) 2285 (by omega) (fun v => !(adj r0 v) && !(adj r1 v)))
    split
    · exact hadd_nn (hpad_sc _ (by omega) 643 (by omega) (fun v => !((adj r0 v || adj r3 v) && (adj r1 v || adj r2 v))))
            (hadd_nn (hpad_sc _ (by omega) 286 (by omega) (fun v => !(adj r0 v) && !(adj r1 v)))
                     (hpad_sc _ (by omega) 825 (by omega) (fun v => !((adj r0 v || adj r3 v) && (adj r1 v || adj r2 v)))))
    split
    · exact hadd_nn (hpad_sc _ (by omega) 267 (by omega) (fun v => !(adj r0 v) && !(adj r4 v)))
                    (hpad_sc _ (by omega) 337 (by omega) (fun v => !(adj r2 v) && !(adj r4 v)))
    split
    · exact hadd_nn (hpad_sc _ (by omega) 186 (by omega) (fun v => !(adj r0 v) && !(adj r1 v)))
            (hadd_nn (hpad_sc _ (by omega) 800 (by omega) (fun v => !((adj r0 v || adj r3 v) && (adj r1 v || adj r2 v))))
                     (hpad_sc _ (by omega) 272 (by omega) (fun v => !(adj r1 v) && !(adj r3 v))))
    split
    · exact hpad_sc _ (by omega) 324 (by omega) (fun v => !(adj r1 v) && !(adj r3 v))
    split
    · exact hadd_nn
        (hadd_nn (hadd_nn (hpad_sc _ (by omega) 482 (by omega) (fun v => !(adj r2 v) && !(adj r3 v)))
                          (hpad_sc _ (by omega) 329 (by omega) (fun v => !((adj r0 v || adj r4 v) && (adj r1 v || adj r3 v)))))
                 (hadd_nn (hpad_sc _ (by omega) 653 (by omega) (fun v => !((adj r0 v || adj r4 v) && (adj r1 v || adj r3 v))))
                          (hpad_sc _ (by omega) 244 (by omega) (fun v => !(adj r0 v) && !(adj r1 v)))))
        (hadd_nn (hadd_nn (hpad_sc _ (by omega) 235 (by omega) (fun v => !(adj r0 v) && !(adj r3 v)))
                          (hpad_sc _ (by omega) 280 (by omega) (fun v => !(adj r3 v) && !(adj r4 v))))
                 (hadd_nn (hadd_nn (hpad_sc _ (by omega) 360 (by omega) (fun v => !(adj r2 v) && !(adj r3 v)))
                                   (hpad_sc _ (by omega) 771 (by omega) (fun v => !((adj r0 v || adj r4 v) && (adj r1 v || adj r3 v)))))
                          (hpad_sc _ (by omega) 285 (by omega) (fun v => !(adj r0 v) && !(adj r1 v)))))
    split
    · exact hpad_sc _ (by omega) 346 (by omega) (fun v => !(adj r0 v) && !(adj r1 v))
    split
    · exact hpad_sc _ (by omega) 263 (by omega) (fun v => !(adj r0 v) && !(adj r1 v))
    simp [finSum_zero]

  have hpol_nn : 0 ≤ sumTuple 7 n (fun t => loPolSumGen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    unfold loPolSumGen
    rw [sumTuple_add, sumTuple_add]
    omega

  -- 2. PSD block sum non-negativity (`sumTuple 7 n loBlkSumGen ≥ 0`)!
  have hb0 : 0 ≤ sumTuple 7 n (fun t => loBlk0Gen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loBlk0Gen; simp only [finSum_mul_left]
    exact Int.mul_nonneg (by decide : (0 : Int) ≤ 250) (psd3_extra_nonneg loQ_ok_0 3 rfl n (fun a0 a1 a2 => loFM_0.get (nr03 adj a0 a1 a2)))

  have hb1 : 0 ≤ sumTuple 7 n (fun t => loBlk1Gen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loBlk1Gen
    apply finSum_nonneg; intro r0; simp only [finSum_mul_left]
    exact Int.mul_nonneg (by decide : (0 : Int) ≤ 250) (psd3_nonneg loQ_ok_1 12 rfl n (fun a0 a1 a2 => loFM_1.get (nr13 adj r0 a0 a1 a2)))

  have hb2 : 0 ≤ sumTuple 7 n (fun t => loBlk2Gen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loBlk2Gen
    apply finSum_nonneg; intro r0
    exact weighted_psd2_extra_nonneg loQ_ok_2 5 rfl n (fun w => 91 - 250 * b2i (adj r0 w)) (hwLo r0)
      (fun a0 a1 => loFM_2.get (nr12 adj r0 a0 a1))

  have hb36 : 0 ≤ sumTuple 7 n (fun t => loBlk36Gen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loBlk36Gen
    apply finSum_nonneg; intro r0; apply finSum_nonneg; intro r1
    cases adj r0 r1 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, finSum_add]
    · have p3 := weighted_psd2_nonneg loQ_ok_3 15 rfl n (fun _ => 250) hw250 (fun a0 a1 => loFM_3.get (nr22 adj r0 r1 a0 a1))
      have p4 := weighted_psd2_nonneg loQ_ok_4 15 rfl n (fun w => 91 - 250 * b2i (adj r0 w)) (hwLo r0) (fun a0 a1 => loFM_4.get (nr22 adj r0 r1 a0 a1))
      exact Int.add_nonneg p3 p4
    · have p5 := weighted_psd2_nonneg loQ_ok_5 10 rfl n (fun _ => 250) hw250 (fun a0 a1 => loFM_5.get (nr22 adj r0 r1 a0 a1))
      have p6 := weighted_psd2_nonneg loQ_ok_6 10 rfl n (fun w => 91 - 250 * b2i (adj r0 w)) (hwLo r0) (fun a0 a1 => loFM_6.get (nr22 adj r0 r1 a0 a1))
      exact Int.add_nonneg p5 p6

  have hb7 : 0 ≤ sumTuple 7 n (fun t => loBlk7Gen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loBlk7Gen
    apply finSum_nonneg; intro r0; apply finSum_nonneg; intro r1; apply finSum_nonneg; intro r2
    by_cases h3 : Nat.beq (mk3 adj r0 r1 r2) 3 = true
    · simp only [h3, ↓reduceIte, finSum_mul_left]
      exact Int.mul_nonneg (by decide : (0 : Int) ≤ 250) (psd2_nonneg loQ_ok_7 24 rfl n (fun a0 a1 => loFM_7.get (nr32 adj r0 r1 r2 a0 a1)))
    · simp only [h3, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0

  have hb813_pair : ∀ (nf : Nat) (b0 b1 : BlkCert) (q0 q1 : PNMatTree) (fm0 fm1 : NatTree)
      (h0 : checkGramBlock b0 q0 = true) (h1 : checkGramBlock b1 q1 = true)
      (hnf0 : b0.nFlags = nf) (hnf1 : b1.nFlags = nf) (r0 r1 r2 : Fin n),
      0 ≤ finSum n fun a => finSum n fun b_ => finSum n fun w => finSum n fun _u =>
        250 * qAtPN nf q0 (fm0.get (nr31 adj r0 r1 r2 a)) (fm0.get (nr31 adj r0 r1 r2 b_)) +
        (91 - 250 * b2i (adj r0 w)) * qAtPN nf q1 (fm1.get (nr31 adj r0 r1 r2 a)) (fm1.get (nr31 adj r0 r1 r2 b_)) := by
    intro nf b0 b1 q0 q1 fm0 fm1 h0 h1 hnf0 hnf1 r0 r1 r2
    simp only [finSum_add]
    have p0 := weighted_psd1_extra_nonneg h0 nf hnf0 n (fun _ => 250) hw250 (fun z => fm0.get (nr31 adj r0 r1 r2 z))
    have p1 := weighted_psd1_extra_nonneg h1 nf hnf1 n (fun w => 91 - 250 * b2i (adj r0 w)) (hwLo r0) (fun z => fm1.get (nr31 adj r0 r1 r2 z))
    exact Int.add_nonneg p0 p1

  have hb813 : 0 ≤ sumTuple 7 n (fun t => loBlk813Gen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loBlk813Gen
    apply finSum_nonneg; intro r0; apply finSum_nonneg; intro r1; apply finSum_nonneg; intro r2
    by_cases c0 : Nat.beq (mk3 adj r0 r1 r2) 0 = true
    · simp only [c0, ↓reduceIte]; exact hb813_pair 8 loBlk_8 loBlk_9 loQ_8 loQ_9 loFM_8 loFM_9 loQ_ok_8 loQ_ok_9 rfl rfl r0 r1 r2
    · by_cases c1 : Nat.beq (mk3 adj r0 r1 r2) 1 = true
      · simp only [c0, c1, ↓reduceIte]; exact hb813_pair 6 loBlk_10 loBlk_11 loQ_10 loQ_11 loFM_10 loFM_11 loQ_ok_10 loQ_ok_11 rfl rfl r0 r1 r2
      · by_cases c3 : Nat.beq (mk3 adj r0 r1 r2) 3 = true
        · simp only [c0, c1, c3, ↓reduceIte]; exact hb813_pair 5 loBlk_12 loBlk_13 loQ_12 loQ_13 loFM_12 loFM_13 loQ_ok_12 loQ_ok_13 rfl rfl r0 r1 r2
        · simp only [c0, c1, c3, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0

  have hb1427_pair : ∀ (nf : Nat) (b0 b1 : BlkCert) (q0 q1 : PNMatTree) (fm0 fm1 : NatTree)
      (h0 : checkGramBlock b0 q0 = true) (h1 : checkGramBlock b1 q1 = true)
      (hnf0 : b0.nFlags = nf) (hnf1 : b1.nFlags = nf) (r0 r1 r2 r3 : Fin n),
      0 ≤ finSum n fun a => finSum n fun b_ => finSum n fun w =>
        250 * qAtPN nf q0 (fm0.get (nr41 adj r0 r1 r2 r3 a)) (fm0.get (nr41 adj r0 r1 r2 r3 b_)) +
        (91 - 250 * b2i (adj r0 w)) * qAtPN nf q1 (fm1.get (nr41 adj r0 r1 r2 r3 a)) (fm1.get (nr41 adj r0 r1 r2 r3 b_)) := by
    intro nf b0 b1 q0 q1 fm0 fm1 h0 h1 hnf0 hnf1 r0 r1 r2 r3
    simp only [finSum_add]
    have p0 := weighted_psd1_nonneg h0 nf hnf0 n (fun _ => 250) hw250 (fun z => fm0.get (nr41 adj r0 r1 r2 r3 z))
    have p1 := weighted_psd1_nonneg h1 nf hnf1 n (fun w => 91 - 250 * b2i (adj r0 w)) (hwLo r0) (fun z => fm1.get (nr41 adj r0 r1 r2 r3 z))
    exact Int.add_nonneg p0 p1

  have hb1427 : 0 ≤ sumTuple 7 n (fun t => loBlk1427Gen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loBlk1427Gen loBlk1427At
    apply finSum_nonneg; intro r0; apply finSum_nonneg; intro r1; apply finSum_nonneg; intro r2; apply finSum_nonneg; intro r3
    by_cases c0 : Nat.beq (mk4 adj r0 r1 r2 r3) 0 = true
    · simp only [c0, ↓reduceIte]; exact hb1427_pair 16 loBlk_14 loBlk_15 loQ_14 loQ_15 loFM_14 loFM_15 loQ_ok_14 loQ_ok_15 rfl rfl r0 r1 r2 r3
    · by_cases c1 : Nat.beq (mk4 adj r0 r1 r2 r3) 1 = true
      · simp only [c0, c1, ↓reduceIte]; exact hb1427_pair 12 loBlk_16 loBlk_17 loQ_16 loQ_17 loFM_16 loFM_17 loQ_ok_16 loQ_ok_17 rfl rfl r0 r1 r2 r3
      · by_cases c3 : Nat.beq (mk4 adj r0 r1 r2 r3) 3 = true
        · simp only [c0, c1, c3, ↓reduceIte]; exact hb1427_pair 10 loBlk_18 loBlk_19 loQ_18 loQ_19 loFM_18 loFM_19 loQ_ok_18 loQ_ok_19 rfl rfl r0 r1 r2 r3
        · by_cases c7 : Nat.beq (mk4 adj r0 r1 r2 r3) 7 = true
          · simp only [c0, c1, c3, c7, ↓reduceIte]; exact hb1427_pair 9 loBlk_20 loBlk_21 loQ_20 loQ_21 loFM_20 loFM_21 loQ_ok_20 loQ_ok_21 rfl rfl r0 r1 r2 r3
          · by_cases c12 : Nat.beq (mk4 adj r0 r1 r2 r3) 12 = true
            · simp only [c0, c1, c3, c7, c12, ↓reduceIte]; exact hb1427_pair 9 loBlk_22 loBlk_23 loQ_22 loQ_23 loFM_22 loFM_23 loQ_ok_22 loQ_ok_23 rfl rfl r0 r1 r2 r3
            · by_cases c13 : Nat.beq (mk4 adj r0 r1 r2 r3) 13 = true
              · simp only [c0, c1, c3, c7, c12, c13, ↓reduceIte]; exact hb1427_pair 8 loBlk_24 loBlk_25 loQ_24 loQ_25 loFM_24 loFM_25 loQ_ok_24 loQ_ok_25 rfl rfl r0 r1 r2 r3
              · by_cases c30 : Nat.beq (mk4 adj r0 r1 r2 r3) 30 = true
                · simp only [c0, c1, c3, c7, c12, c13, c30, ↓reduceIte]; exact hb1427_pair 7 loBlk_26 loBlk_27 loQ_26 loQ_27 loFM_26 loFM_27 loQ_ok_26 loQ_ok_27 rfl rfl r0 r1 r2 r3
                · simp only [c0, c1, c3, c7, c12, c13, c30, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0

  have hb2841_one : ∀ (nf : Nat) (b0 : BlkCert) (q0 : PNMatTree) (fm0 : NatTree)
      (h0 : checkGramBlock b0 q0 = true) (hnf0 : b0.nFlags = nf)
      (r0 r1 r2 r3 r4 : Fin n),
      0 ≤ finSum n fun x => finSum n fun y =>
        qAtPN nf q0 (fm0.get (nr51 adj r0 r1 r2 r3 r4 x)) (fm0.get (nr51 adj r0 r1 r2 r3 r4 y)) := by
    intro nf b0 q0 fm0 h0 hnf0 r0 r1 r2 r3 r4
    exact psd1_nonneg h0 nf hnf0 n (fun z => fm0.get (nr51 adj r0 r1 r2 r3 r4 z))

  have hb2841 : 0 ≤ sumTuple 7 n (fun t => loBlk2841Gen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    rw [sumTuple7_eq]; unfold loBlk2841Gen loBlk2841At
    simp only [finSum_mul_left]
    apply Int.mul_nonneg (by decide : (0 : Int) ≤ 250)
    apply finSum_nonneg; intro r0; apply finSum_nonneg; intro r1; apply finSum_nonneg; intro r2
    apply finSum_nonneg; intro r3; apply finSum_nonneg; intro r4
    by_cases c0 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 0 = true
    · simp only [c0, ↓reduceIte]; exact hb2841_one 32 loBlk_28 loQ_28 loFM_28 loQ_ok_28 rfl r0 r1 r2 r3 r4
    · by_cases c1 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 1 = true
      · simp only [c0, c1, ↓reduceIte]; exact hb2841_one 24 loBlk_29 loQ_29 loFM_29 loQ_ok_29 rfl r0 r1 r2 r3 r4
      · by_cases c3 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 3 = true
        · simp only [c0, c1, c3, ↓reduceIte]; exact hb2841_one 20 loBlk_30 loQ_30 loFM_30 loQ_ok_30 rfl r0 r1 r2 r3 r4
        · by_cases c7 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 7 = true
          · simp only [c0, c1, c3, c7, ↓reduceIte]; exact hb2841_one 18 loBlk_31 loQ_31 loFM_31 loQ_ok_31 rfl r0 r1 r2 r3 r4
          · by_cases c15 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 15 = true
            · simp only [c0, c1, c3, c7, c15, ↓reduceIte]; exact hb2841_one 17 loBlk_32 loQ_32 loFM_32 loQ_ok_32 rfl r0 r1 r2 r3 r4
            · by_cases c20 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 20 = true
              · simp only [c0, c1, c3, c7, c15, c20, ↓reduceIte]; exact hb2841_one 18 loBlk_33 loQ_33 loFM_33 loQ_ok_33 rfl r0 r1 r2 r3 r4
              · by_cases c21 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 21 = true
                · simp only [c0, c1, c3, c7, c15, c20, c21, ↓reduceIte]; exact hb2841_one 16 loBlk_34 loQ_34 loFM_34 loQ_ok_34 rfl r0 r1 r2 r3 r4
                · by_cases c28 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 28 = true
                  · simp only [c0, c1, c3, c7, c15, c20, c21, c28, ↓reduceIte]; exact hb2841_one 15 loBlk_35 loQ_35 loFM_35 loQ_ok_35 rfl r0 r1 r2 r3 r4
                  · by_cases c29 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 29 = true
                    · simp only [c0, c1, c3, c7, c15, c20, c21, c28, c29, ↓reduceIte]; exact hb2841_one 14 loBlk_36 loQ_36 loFM_36 loQ_ok_36 rfl r0 r1 r2 r3 r4
                    · by_cases c54 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 54 = true
                      · simp only [c0, c1, c3, c7, c15, c20, c21, c28, c29, c54, ↓reduceIte]; exact hb2841_one 14 loBlk_37 loQ_37 loFM_37 loQ_ok_37 rfl r0 r1 r2 r3 r4
                      · by_cases c58 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 58 = true
                        · simp only [c0, c1, c3, c7, c15, c20, c21, c28, c29, c54, c58, ↓reduceIte]; exact hb2841_one 13 loBlk_38 loQ_38 loFM_38 loQ_ok_38 rfl r0 r1 r2 r3 r4
                        · by_cases c62 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 62 = true
                          · simp only [c0, c1, c3, c7, c15, c20, c21, c28, c29, c54, c58, c62, ↓reduceIte]; exact hb2841_one 12 loBlk_39 loQ_39 loFM_39 loQ_ok_39 rfl r0 r1 r2 r3 r4
                          · by_cases c126 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 126 = true
                            · simp only [c0, c1, c3, c7, c15, c20, c21, c28, c29, c54, c58, c62, c126, ↓reduceIte]; exact hb2841_one 11 loBlk_40 loQ_40 loFM_40 loQ_ok_40 rfl r0 r1 r2 r3 r4
                            · by_cases c220 : Nat.beq (mk5 adj r0 r1 r2 r3 r4) 220 = true
                              · simp only [c0, c1, c3, c7, c15, c20, c21, c28, c29, c54, c58, c62, c126, c220, ↓reduceIte]; exact hb2841_one 11 loBlk_41 loQ_41 loFM_41 loQ_ok_41 rfl r0 r1 r2 r3 r4
                              · simp only [c0, c1, c3, c7, c15, c20, c21, c28, c29, c54, c58, c62, c126, c220, Bool.false_eq_true, ↓reduceIte, finSum_zero]; exact Int.le_refl 0

  have hblk_nn : 0 ≤ sumTuple 7 n (fun t => loBlkSumGen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
    unfold loBlkSumGen
    rw [sumTuple_add, sumTuple_add, sumTuple_add, sumTuple_add, sumTuple_add, sumTuple_add, sumTuple_add]
    exact Int.add_nonneg (Int.add_nonneg hb0 hb1)
      (Int.add_nonneg (Int.add_nonneg hb2 hb36)
        (Int.add_nonneg (Int.add_nonneg hb7 hb813) (Int.add_nonneg hb1427 hb2841)))

  -- 3. Combine: `sumTuple 7 n F ≥ 0` ==> `sumTuple 7 n SymF = 5040 * sumTuple 7 n F ≥ 0`!
  let F : (Fin 7 → Fin n) → Int := fun t => loTotalGen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)
  have hF_nn : 0 ≤ sumTuple 7 n F := by
    have hEq : sumTuple 7 n F =
        sumTuple 7 n (fun t => loPolSumGen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) +
        200000 * sumTuple 7 n (fun t => loBlkSumGen adj (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
      unfold F loTotalGen; rw [sumTuple_add, sumTuple_mul_left]
    rw [hEq]; exact Int.add_nonneg hpol_nn (Int.mul_nonneg (by decide : (0 : Int) ≤ 200000) hblk_nn)
  have hSym_nn : 0 ≤ sumTuple 7 n (fun t => sumAllPerm 7 (fun p => F (fun i => t (p i)))) := by
    rw [sumTuple_sumAllPerm]
    have h5040 : 0 ≤ sumAllPerm 7 (fun _ => 1) := by
      unfold sumAllPerm; apply sumTuple_nonneg; intro p; cases isInjFin 7 p <;> simp
    exact Int.mul_nonneg h5040 hF_nn
  exact lo_contra_finish hn hsym htf hSym_nn

end NutzV9.LoProof
