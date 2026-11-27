module

public import Erdos36Lower.NodesA
public import Erdos36Lower.Discrete
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

/-! ## Section 4b: Continuous Dual Test Functions QFun, PFun & C^2 Bounds -/

lemma trigDot_listOf12_real (jOff : ℕ) (f1 f2 f3 f4 : ℕ → ℕ) :
    let res := trigDot jOff 1 (listOf12 f1) (listOf12 f2) (listOf12 f3) (listOf12 f4) 0 0
    ((res.1 : ℝ) - (res.2 : ℝ)) / (SC_val : ℝ) =
      ∑ k ∈ Finset.range 12,
        (((f1 k : ℝ) - (f2 k : ℝ)) * cosR ((k + 1) * jOff) +
         ((f3 k : ℝ) - (f4 k : ℝ)) * sinR ((k + 1) * jOff)) :=
  trigDot_listOf12_real_raw jOff f1 f2 f3 f4

noncomputable def a0R (B : BoxCert) : ℝ := ((B.a0p : ℝ) - (B.a0n : ℝ)) / (DC_val : ℝ)
noncomputable def a1R (B : BoxCert) : ℝ := ((B.a1p : ℝ) - (B.a1n : ℝ)) / (DC_val : ℝ)
noncomputable def a2R (B : BoxCert) : ℝ := ((B.a2p : ℝ) - (B.a2n : ℝ)) / (DC_val : ℝ)
noncomputable def l0R (B : BoxCert) : ℝ := ((B.l0p : ℝ) - (B.l0n : ℝ)) / (DC_val : ℝ)
noncomputable def betaR (B : BoxCert) (k : ℕ) : ℝ :=
  (((betaPN B k).1 : ℝ) - ((betaPN B k).2 : ℝ)) / (DC_val : ℝ)
noncomputable def gammaR (B : BoxCert) (k : ℕ) : ℝ :=
  ((B.gp.getD k 0 : ℝ) - (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ)
noncomputable def uR (B : BoxCert) (k : ℕ) : ℝ :=
  (((uPN B k).1 : ℝ) - ((uPN B k).2 : ℝ)) / ((DC_val : ℝ) ^ 2)
noncomputable def vR (B : BoxCert) (k : ℕ) : ℝ :=
  (((vPN B k).1 : ℝ) - ((vPN B k).2 : ℝ)) / ((DC_val : ℝ) ^ 2)
noncomputable def lamzR (B : BoxCert) : ℝ :=
  (((lamzPN B).1 : ℝ) - ((lamzPN B).2 : ℝ)) / ((DC_val : ℝ) ^ 2)

noncomputable def QFun (B : BoxCert) (x : ℝ) : ℝ :=
  a0R B + a1R B * x + a2R B * x ^ 2 +
  (1 / 2) * ∑ k ∈ Finset.range 12,
    (betaR B k * Real.cos (omegaR k * x) + gammaR B k * Real.sin (omegaR k * x))

noncomputable def PFun (B : BoxCert) (u : ℝ) : ℝ :=
  l0R B - lamzR B * u -
  (1 / 2) * ∑ k ∈ Finset.range 12,
    (uR B k * Real.cos (omegaR k * u) + vR B k * Real.sin (omegaR k * u))

noncomputable def L2Q (B : BoxCert) : ℝ :=
  2 * ((B.a2p : ℝ) + (B.a2n : ℝ)) / (DC_val : ℝ) +
  (2467402 / (2 * 1000000 : ℝ)) *
    ∑ k ∈ Finset.range 12,
      (((k + 1 : ℕ) : ℝ) ^ 2) *
        ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ))

noncomputable def L2P (B : BoxCert) : ℝ :=
  (2467402 / (2 * 1000000 : ℝ)) *
    ∑ k ∈ Finset.range 12,
      (((k + 1 : ℕ) : ℝ) ^ 2) *
        ((((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2))

noncomputable def JQB (B : BoxCert) : ℝ :=
  (B.qChunks.sum : ℝ) / (4 * (G_val : ℝ) ^ 3 * (DC_val : ℝ) * (SC_val : ℝ))

noncomputable def JPB (B : BoxCert) : ℝ :=
  (B.pChunks.sum : ℝ) / (4 * (G_val : ℝ) ^ 2 * (DC_val : ℝ) ^ 2 * (SC_val : ℝ))

noncomputable def KB (B : BoxCert) : ℝ :=
  let sumIodd := sum12Nat (fun k => match Nat.beq (k % 2) 0 with
    | true => absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0
    | false => 0)
  (10 * ((kNum3PN B).1 : ℝ) - (10 * ((kNum3PN B).2 : ℝ) + 9 * (sumIodd : ℝ) * (DC_val : ℝ))) /
    (30 * (DC_val : ℝ) ^ 3)

noncomputable def inBox (B : BoxCert) (N : ℕ) (A : Finset ℤ) : Prop :=
  (B.p1 : ℝ) / (DC_val : ℝ) ≤ cOf N A 1 ∧ cOf N A 1 ≤ (B.p2 : ℝ) / (DC_val : ℝ) ∧
  ((B.q1p : ℝ) - (B.q1n : ℝ)) / (DC_val : ℝ) ≤ sOf N A 1 ∧ sOf N A 1 ≤ ((B.q2p : ℝ) - (B.q2n : ℝ)) / (DC_val : ℝ) ∧
  (B.z1 : ℝ) / (DC_val : ℝ) ≤ zOf N A ∧ zOf N A ≤ (B.z2 : ℝ) / (DC_val : ℝ)

private lemma omegaR_sq_le (k : ℕ) :
    (omegaR k) ^ 2 ≤ (2467402 / (1000000 : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2) := by
  unfold omegaR
  have hpi_lo : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi2 : Real.pi ^ 2 / 4 ≤ 2467402 / (1000000 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
  have hsq : (((k + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 = (Real.pi ^ 2 / 4) * (((k + 1 : ℕ) : ℝ) ^ 2) := by ring
  rw [hsq]
  exact mul_le_mul_of_nonneg_right hpi2 (sq_nonneg _)

private lemma trig_sum_hasDerivAt (c d : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun x => ∑ k ∈ Finset.range 12, (c k * Real.cos (omegaR k * x) + d k * Real.sin (omegaR k * x)))
      (∑ k ∈ Finset.range 12, (-(c k * omegaR k) * Real.sin (omegaR k * t) + (d k * omegaR k) * Real.cos (omegaR k * t))) t := by
  have h := HasDerivAt.fun_sum (u := Finset.range 12)
    (A := fun k x => c k * Real.cos (omegaR k * x) + d k * Real.sin (omegaR k * x))
    (A' := fun k => -(c k * omegaR k) * Real.sin (omegaR k * t) + (d k * omegaR k) * Real.cos (omegaR k * t))
    (fun k _ => by
      have hlin : HasDerivAt (fun x : ℝ => omegaR k * x) (omegaR k) t :=
        ((hasDerivAt_id t).const_mul (omegaR k)).congr_deriv (mul_one _)
      have hc := ((Real.hasDerivAt_cos (omegaR k * t)).comp t hlin).const_mul (c k)
      have hs := ((Real.hasDerivAt_sin (omegaR k * t)).comp t hlin).const_mul (d k)
      exact (hc.add hs).congr_deriv (by ring))
  exact h

lemma QFun_c2 (B : BoxCert) :
    0 ≤ L2Q B ∧
    ∃ f' f'' : ℝ → ℝ, (∀ t, HasDerivAt (QFun B) (f' t) t) ∧
      (∀ t, HasDerivAt f' (f'' t) t) ∧ (∀ t, -L2Q B ≤ f'' t) := by
  have hDC : (0 : ℝ) < (DC_val : ℝ) := by norm_num [DC_val]
  have hL2_nn : 0 ≤ L2Q B := by
    unfold L2Q
    refine add_nonneg (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (le_of_lt hDC))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
        (div_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (le_of_lt hDC))))
  refine ⟨hL2_nn,
    fun t => a1R B + 2 * a2R B * t + (1 / 2) * ∑ k ∈ Finset.range 12,
      (-(betaR B k * omegaR k) * Real.sin (omegaR k * t) + (gammaR B k * omegaR k) * Real.cos (omegaR k * t)),
    fun t => 2 * a2R B + (1 / 2) * ∑ k ∈ Finset.range 12,
      (-(betaR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t) - (gammaR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)),
    ?_, ?_, ?_⟩
  · intro t
    unfold QFun
    have hpoly : HasDerivAt (fun x : ℝ => a0R B + a1R B * x + a2R B * x ^ 2) (a1R B + 2 * a2R B * t) t := by
      have h1 := (hasDerivAt_const t (a0R B)).add ((hasDerivAt_id t).const_mul (a1R B))
      have h2 := (hasDerivAt_pow 2 t).const_mul (a2R B)
      exact (h1.add h2).congr_deriv (by ring)
    have htr := (trig_sum_hasDerivAt (betaR B) (gammaR B) t).const_mul (1 / 2 : ℝ)
    exact hpoly.add htr
  · intro t
    have hpoly : HasDerivAt (fun x : ℝ => a1R B + 2 * a2R B * x) (2 * a2R B) t :=
      ((hasDerivAt_const t (a1R B)).add ((hasDerivAt_id t).const_mul (2 * a2R B))).congr_deriv (by ring)
    have htr := (trig_sum_hasDerivAt (fun k => gammaR B k * omegaR k) (fun k => -(betaR B k * omegaR k)) t).const_mul (1 / 2 : ℝ)
    have heq1 : (fun x : ℝ => a1R B + 2 * a2R B * x + (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
        (-(betaR B k * omegaR k) * Real.sin (omegaR k * x) + (gammaR B k * omegaR k) * Real.cos (omegaR k * x))) =
        (fun x : ℝ => a1R B + 2 * a2R B * x + (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
        ((gammaR B k * omegaR k) * Real.cos (omegaR k * x) + (-(betaR B k * omegaR k)) * Real.sin (omegaR k * x))) := by
      funext x; congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq1]
    exact (hpoly.add htr).congr_deriv (by congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => by ring)
  · intro t
    unfold L2Q
    have ha2 : -(2 * ((B.a2p : ℝ) + (B.a2n : ℝ)) / (DC_val : ℝ)) ≤ 2 * a2R B := by
      unfold a2R
      have h1 : (0 : ℝ) ≤ (B.a2p : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (B.a2n : ℝ) := Nat.cast_nonneg _
      rw [← neg_div, show 2 * (((B.a2p : ℝ) - (B.a2n : ℝ)) / (DC_val : ℝ)) = (2 * ((B.a2p : ℝ) - (B.a2n : ℝ))) / (DC_val : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hDC)
    have hsum : -((2467402 / (2 * 1000000 : ℝ)) *
        ∑ k ∈ Finset.range 12,
          (((k + 1 : ℕ) : ℝ) ^ 2) *
            ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ))) ≤
        (1 / 2) * ∑ k ∈ Finset.range 12,
          (-(betaR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t) - (gammaR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)) := by
      have hL : -((2467402 / (2 * 1000000 : ℝ)) *
          ∑ k ∈ Finset.range 12,
            (((k + 1 : ℕ) : ℝ) ^ 2) *
              ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ))) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
            -((2467402 / (1000000 : ℝ)) * ((((k + 1 : ℕ) : ℝ) ^ 2) *
              ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ)))) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      rw [hL]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
      have hb_abs : |betaR B k| = ((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) / (DC_val : ℝ) := by
        unfold betaR; rw [abs_div, abs_of_pos hDC, absDiff_cast_eq]
      have hg_abs : |gammaR B k| ≤ ((B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) := by
        unfold gammaR; rw [abs_div, abs_of_pos hDC]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hDC)
        have h1 : (0 : ℝ) ≤ (B.gp.getD k 0 : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (B.gn.getD k 0 : ℝ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
      have hterm1 : |-(betaR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t) -
          (gammaR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)| ≤
          (omegaR k) ^ 2 * (|betaR B k| + |gammaR B k|) := by
        have h1 := abs_sub (-(betaR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t))
          ((gammaR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t))
        have h2 : |-(betaR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t)| ≤ (omegaR k) ^ 2 * |betaR B k| := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (omegaR k))]
          have hc1 := Real.abs_cos_le_one (omegaR k * t)
          have hnn := mul_nonneg (abs_nonneg (betaR B k)) (sq_nonneg (omegaR k))
          calc |betaR B k| * (omegaR k) ^ 2 * |Real.cos (omegaR k * t)|
              ≤ |betaR B k| * (omegaR k) ^ 2 * 1 := mul_le_mul_of_nonneg_left hc1 hnn
            _ = (omegaR k) ^ 2 * |betaR B k| := by ring
        have h3 : |(gammaR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)| ≤ (omegaR k) ^ 2 * |gammaR B k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (omegaR k))]
          have hs1 := Real.abs_sin_le_one (omegaR k * t)
          have hnn := mul_nonneg (abs_nonneg (gammaR B k)) (sq_nonneg (omegaR k))
          calc |gammaR B k| * (omegaR k) ^ 2 * |Real.sin (omegaR k * t)|
              ≤ |gammaR B k| * (omegaR k) ^ 2 * 1 := mul_le_mul_of_nonneg_left hs1 hnn
            _ = (omegaR k) ^ 2 * |gammaR B k| := by ring
        linarith
      have hterm2 : (omegaR k) ^ 2 * (|betaR B k| + |gammaR B k|) ≤
          (2467402 / (1000000 : ℝ)) * ((((k + 1 : ℕ) : ℝ) ^ 2) *
            ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ))) := by
        have hbg : |betaR B k| + |gammaR B k| ≤
            (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) := by
          have hsplit : (((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) =
              ((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) / (DC_val : ℝ) +
              ((B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ) := by ring
          linarith
        have hw := omegaR_sq_le k
        calc (omegaR k) ^ 2 * (|betaR B k| + |gammaR B k|)
            ≤ ((2467402 / (1000000 : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)) *
              ((((absDiff (betaPN B k).1 (betaPN B k).2 : ℕ) : ℝ) + (B.gp.getD k 0 : ℝ) + (B.gn.getD k 0 : ℝ)) / (DC_val : ℝ)) :=
              mul_le_mul hw hbg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
          _ = _ := by ring
      exact neg_le_of_abs_le (hterm1.trans hterm2)
    linarith

lemma PFun_c2 (B : BoxCert) :
    0 ≤ L2P B ∧
    ∃ f' f'' : ℝ → ℝ, (∀ t, HasDerivAt (PFun B) (f' t) t) ∧
      (∀ t, HasDerivAt f' (f'' t) t) ∧ (∀ t, -L2P B ≤ f'' t) := by
  have hDC2 : (0 : ℝ) < (DC_val : ℝ) ^ 2 := by norm_num [DC_val]
  have hL2_nn : 0 ≤ L2P B := by
    unfold L2P
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
      (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hDC2)))
  refine ⟨hL2_nn,
    fun t => -lamzR B - (1 / 2) * ∑ k ∈ Finset.range 12,
      (-(uR B k * omegaR k) * Real.sin (omegaR k * t) + (vR B k * omegaR k) * Real.cos (omegaR k * t)),
    fun t => -(1 / 2) * ∑ k ∈ Finset.range 12,
      (-(uR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t) - (vR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)),
    ?_, ?_, ?_⟩
  · intro t
    unfold PFun
    have hlin : HasDerivAt (fun x : ℝ => l0R B - lamzR B * x) (-lamzR B) t :=
      ((hasDerivAt_const t (l0R B)).sub ((hasDerivAt_id t).const_mul (lamzR B))).congr_deriv (by ring)
    have htr := (trig_sum_hasDerivAt (uR B) (vR B) t).const_mul (1 / 2 : ℝ)
    exact hlin.sub htr
  · intro t
    have htr := (trig_sum_hasDerivAt (fun k => vR B k * omegaR k) (fun k => -(uR B k * omegaR k)) t).const_mul (1 / 2 : ℝ)
    have h0 := (hasDerivAt_const t (-lamzR B)).sub htr
    have heq1 : (fun x : ℝ => -lamzR B - (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
        (-(uR B k * omegaR k) * Real.sin (omegaR k * x) + (vR B k * omegaR k) * Real.cos (omegaR k * x))) =
        (fun x : ℝ => -lamzR B - (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
        ((vR B k * omegaR k) * Real.cos (omegaR k * x) + (-(uR B k * omegaR k)) * Real.sin (omegaR k * x))) := by
      funext x; congr 1; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq1]
    exact h0.congr_deriv (by dsimp only; rw [zero_sub, ← neg_mul]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring)
  · intro t
    dsimp only
    unfold L2P
    have hL : -((2467402 / (2 * 1000000 : ℝ)) *
        ∑ k ∈ Finset.range 12,
          (((k + 1 : ℕ) : ℝ) ^ 2) *
            ((((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2))) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
          -((2467402 / (1000000 : ℝ)) * ((((k + 1 : ℕ) : ℝ) ^ 2) *
            ((((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2)))) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    have hneg_sum : -(1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
        (-(uR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t) - (vR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
        ((uR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t) + (vR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)) := by
      have h1 : (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
          ((uR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t) + (vR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range 12,
          -(-(uR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t) - (vR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)) := by
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, Finset.sum_neg_distrib]; ring
    rw [hL, hneg_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
    have hu_abs : |uR B k| = ((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) / ((DC_val : ℝ) ^ 2) := by
      unfold uR; rw [abs_div, abs_of_pos hDC2, absDiff_cast_eq]
    have hv_abs : |vR B k| = ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ) / ((DC_val : ℝ) ^ 2) := by
      unfold vR; rw [abs_div, abs_of_pos hDC2, absDiff_cast_eq]
    have hterm1 : |(uR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t) +
        (vR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)| ≤
        (omegaR k) ^ 2 * (|uR B k| + |vR B k|) := by
      have h1 := abs_add_le ((uR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t))
        ((vR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t))
      have h2 : |(uR B k * (omegaR k) ^ 2) * Real.cos (omegaR k * t)| ≤ (omegaR k) ^ 2 * |uR B k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (omegaR k))]
        have hc1 := Real.abs_cos_le_one (omegaR k * t)
        have hnn := mul_nonneg (abs_nonneg (uR B k)) (sq_nonneg (omegaR k))
        calc |uR B k| * (omegaR k) ^ 2 * |Real.cos (omegaR k * t)|
            ≤ |uR B k| * (omegaR k) ^ 2 * 1 := mul_le_mul_of_nonneg_left hc1 hnn
          _ = (omegaR k) ^ 2 * |uR B k| := by ring
      have h3 : |(vR B k * (omegaR k) ^ 2) * Real.sin (omegaR k * t)| ≤ (omegaR k) ^ 2 * |vR B k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (omegaR k))]
        have hs1 := Real.abs_sin_le_one (omegaR k * t)
        have hnn := mul_nonneg (abs_nonneg (vR B k)) (sq_nonneg (omegaR k))
        calc |vR B k| * (omegaR k) ^ 2 * |Real.sin (omegaR k * t)|
            ≤ |vR B k| * (omegaR k) ^ 2 * 1 := mul_le_mul_of_nonneg_left hs1 hnn
          _ = (omegaR k) ^ 2 * |vR B k| := by ring
      linarith
    have hterm2 : (omegaR k) ^ 2 * (|uR B k| + |vR B k|) ≤
        (2467402 / (1000000 : ℝ)) * ((((k + 1 : ℕ) : ℝ) ^ 2) *
          ((((absDiff (uPN B k).1 (uPN B k).2 : ℕ) : ℝ) + ((absDiff (vPN B k).1 (vPN B k).2 : ℕ) : ℝ)) / ((DC_val : ℝ) ^ 2))) := by
      rw [hu_abs, hv_abs, ← add_div]
      have hw := omegaR_sq_le k
      calc (omegaR k) ^ 2 * _ ≤ ((2467402 / (1000000 : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ 2)) * _ :=
            mul_le_mul_of_nonneg_right hw (div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hDC2))
        _ = _ := by ring
    exact neg_le_of_abs_le (hterm1.trans hterm2)

lemma cos_sin_node_x (k j : ℕ) :
    Real.cos ((((k + 1) * (j + 2 * G_val) : ℕ) : ℝ) * θ₀) =
      Real.cos (omegaR k * (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ))) ∧
    Real.sin ((((k + 1) * (j + 2 * G_val) : ℕ) : ℝ) * θ₀) =
      Real.sin (omegaR k * (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ))) := by
  have harg : ((((k + 1) * (j + 2 * G_val) : ℕ) : ℝ) * θ₀) =
      omegaR k * (((j : ℝ) - 2 * (G_val : ℝ)) / (G_val : ℝ)) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold θ₀ omegaR G_val; push_cast; ring
  rw [harg]
  exact ⟨Real.cos_add_nat_mul_two_pi _ (k + 1), Real.sin_add_nat_mul_two_pi _ (k + 1)⟩

lemma cos_sin_node_u (k j : ℕ) :
    Real.cos ((((k + 1) * (j + 3 * G_val) : ℕ) : ℝ) * θ₀) =
      Real.cos (omegaR k * (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ))) ∧
    Real.sin ((((k + 1) * (j + 3 * G_val) : ℕ) : ℝ) * θ₀) =
      Real.sin (omegaR k * (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ))) := by
  have harg : ((((k + 1) * (j + 3 * G_val) : ℕ) : ℝ) * θ₀) =
      omegaR k * (((j : ℝ) - (G_val : ℝ)) / (G_val : ℝ)) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold θ₀ omegaR G_val; push_cast; ring
  rw [harg]
  exact ⟨Real.cos_add_nat_mul_two_pi _ (k + 1), Real.sin_add_nat_mul_two_pi _ (k + 1)⟩

end Erdos36
