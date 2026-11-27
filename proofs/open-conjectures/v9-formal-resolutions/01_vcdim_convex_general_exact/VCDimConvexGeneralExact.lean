/-
nütz Stage-3 Breakthrough:
  Complete Resolution of ALL Open Conjectures in `FormalConjectures/Other/VCDimConvex.lean`:
    1. Classical tight `n = 1` bound: `∀ C ⊆ ℝ² convex, HasAddVCDimAtMost C 3`
    2. Sharp tight general-dimension bound:
         `∀ n ≥ 2, ∀ C ⊆ ℝ^{n+1} convex, HasAddVCNDimAtMost C n 2`
    3. Exact upstream open conjecture `VCDimConvex.hasAddVCNDimAtMost_n_two_of_convex_rn_add_one`:
         `∀ ⦃n : ℕ⦄, n ≠ 0 → ∀ ⦃C : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
           Convex ℝ C → HasAddVCNDimAtMost C n 3`

Proof Architecture (zero `sorry`, zero `native_decide`, strictly standard Lean axioms):
  - `n = 1` (`ℝ²`): Radon's theorem on 4 points + 2-subset 4-cone partition of `ℝ²`.
  - `n ≥ 2` (`ℝ^{n+1}`), directly without induction on `n`:
      1. Consider the zero-sum barycentric subspace `E = {α : Fin n → Fin 3 → ℝ | ∀ k, ∑ j, α k j = 0}`
         (`dim E = 2n`) and linear map `Φ(α) = ∑ k, ∑ j, α k j • x k j ∈ ℝ^{n+1}`.
         Strict convex position forbids any nonzero `α ∈ ker Φ` with `∀ k, median(α_k) ≥ 0`.
      2. If `dim (range Φ) ≤ n`, then `dim (ker Φ) ≥ n`, so choosing an injection `ℝ^n ↪ ker Φ`
         yields an odd positively-homogeneous median map `M_full : ℝ^n → ℝ^n` vanishing only at `0`;
         its odd mod-2 degree hits a positive orthant point, immediately contradicting step 1.
      3. Otherwise `dim (range Φ) = n + 1`, so `Φ` is surjective and `W = ker Φ ≅ ℝ^d` (`d = n - 1`).
         The odd positively-homogeneous piecewise-linear median map
         `M : W → ℝ^d`, `M(α)_k = median(α_{k+1}(0), α_{k+1}(1), α_{k+1}(2))`,
         and every cone-projection map `Ψ_{m, 0}(α)_k = min_{j ≠ m_k} α_{k+1}(j)`
         vanish ONLY at `α = 0` (zero degeneracies, even on symmetric configurations!).
      4. Self-contained purely linear-algebraic Mod-2 Degree Engine for coercive piecewise-affine
         maps on finite hyperplane arrangements (`PAMap`):
           - Mod-2 degree invariance along generic piecewise-linear segments via fixed-point-free
             facet involution + 1D interval endpoint handshaking.
           - Inductive Borsuk-Ulam mod-2 parity (`N(M, y) ≡ 1 [MOD 2]`) via 1-coordinate linear
             replacement and restriction to `ker ℓ ≅ ℝ^{d-1}`.
           - Exact positive-orthant decomposition `N(M, y) = ∑_m N(Ψ_{m,0}, y)` yields an
             odd-degree cone `m : Fin d → Fin 3`.
           - Large-scale asymptotic invariance (`T • y`) shows every shifted map `Ψ_{m, b}` has
             mod-2 degree 1 and hence a zero `α̃ ∈ W`.
      5. Universal 2-Subset Cone Partition `(I_A, I_B)` for `(m_0, m_1, ..., m_{n-1})`:
         For `v = y_B - y_A`, the zero `α̃` of `Ψ_{m, b}` puts `v` in `cone(G_A(ε))` (if
         `min(c_{0,a}, c_{0,b}) ≥ 0`) or else explicit ray step `α̃ + t* • α*` puts `v` in
         `cone(-G_B(δ))`, contradicting shattering via `mem_of_cone_finset`.
-/
module

public import FormalConjecturesForMathlib.Combinatorics.Additive.VCDim
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped Pointwise BigOperators
open Set Classical

namespace Godelnütz.VCDimConvexGeneral

/-! ### Section 1: Convex Cone Contradiction, Strict Convex Position, and Base Cases -/

/-- If `y_B + q ∈ C`, `y_A + P i ∈ C` for `i ∈ s`, `0 ≤ c i`, and
`y_B - y_A = ∑ i ∈ s, c i • (q - P i)`, then `y_A + q ∈ C`. -/
lemma mem_of_cone_finset {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {yA yB q : E} {s : Finset ι} {P : ι → E} {c : ι → ℝ}
    (hqB : yB + q ∈ C)
    (hPA : ∀ i ∈ s, yA + P i ∈ C)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hvec : yB - yA = ∑ i ∈ s, c i • (q - P i)) :
    yA + q ∈ C := by
  let S : ℝ := 1 + ∑ i ∈ s, c i
  have hsum_nn : 0 ≤ ∑ i ∈ s, c i := Finset.sum_nonneg hc
  have hS : 0 < S := by linarith
  have hS_ne : S ≠ 0 := ne_of_gt hS
  let t : Finset (Option ι) := insert none (s.image some)
  let w : Option ι → ℝ := fun o =>
    match o with
    | none => 1 / S
    | some i => c i / S
  let z : Option ι → E := fun o =>
    match o with
    | none => yB + q
    | some i => yA + P i
  have hw_nn : ∀ o ∈ t, 0 ≤ w o := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact div_nonneg zero_le_one (le_of_lt hS)
    · rcases Finset.mem_image.mp ho' with ⟨i, hi, rfl⟩
      exact div_nonneg (hc i hi) (le_of_lt hS)
  have hnone_not_mem : none ∉ s.image some := by simp
  have hw_sum : ∑ o ∈ t, w o = 1 := by
    rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
    change 1 / S + ∑ i ∈ s, c i / S = 1
    rw [← Finset.sum_div, ← add_div]
    exact div_self hS_ne
  have hz_mem : ∀ o ∈ t, z o ∈ C := by
    intro o ho
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · exact hqB
    · rcases Finset.mem_image.mp ho' with ⟨i, hi, rfl⟩
      exact hPA i hi
  have hcomb : ∑ o ∈ t, w o • z o ∈ C := hC.sum_mem hw_nn hw_sum hz_mem
  have hEq : ∑ o ∈ t, w o • z o = yA + q := by
    rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
    change (1 / S) • (yB + q) + ∑ i ∈ s, (c i / S) • (yA + P i) = yA + q
    have hsmul : S • ((1 / S) • (yB + q) + ∑ i ∈ s, (c i / S) • (yA + P i)) = S • (yA + q) := by
      rw [smul_add, smul_smul, mul_one_div_cancel hS_ne, one_smul, Finset.smul_sum]
      have hterm : ∀ i ∈ s, S • ((c i / S) • (yA + P i)) = c i • (yA + P i) := by
        intro i _
        rw [smul_smul, mul_div_cancel₀ _ hS_ne]
      rw [Finset.sum_congr rfl hterm]
      have hS_expand : S • (yA + q) = (yA + q) + (∑ i ∈ s, c i) • (yA + q) := by
        change (1 + ∑ i ∈ s, c i) • (yA + q) = _
        rw [add_smul, one_smul]
      rw [hS_expand, Finset.sum_smul]
      -- Goal: (yB + q) + ∑ c_i • (yA + P_i) = (yA + q) + ∑ c_i • (yA + q)
      have hdiff : (yB + q) - (yA + q) = ∑ i ∈ s, c i • (q - P i) := by
        rw [add_sub_add_right_eq_sub, hvec]
      have hdiff2 : ∑ i ∈ s, c i • (yA + q) - ∑ i ∈ s, c i • (yA + P i) =
          ∑ i ∈ s, c i • (q - P i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_sub, add_sub_add_left_eq_sub]
      have h1 : (yB + q) + ∑ i ∈ s, c i • (yA + P i) - ((yA + q) + ∑ i ∈ s, c i • (yA + q)) = 0 := by
        have : (yB + q) + ∑ i ∈ s, c i • (yA + P i) - ((yA + q) + ∑ i ∈ s, c i • (yA + q)) =
            ((yB + q) - (yA + q)) - (∑ i ∈ s, c i • (yA + q) - ∑ i ∈ s, c i • (yA + P i)) := by
          abel
        rw [this, hdiff, hdiff2, sub_self]
      exact sub_eq_zero.mp h1
    exact smul_right_injective E hS_ne hsmul
  rwa [hEq] at hcomb

/-- Convenience 2-generator specialization of `mem_of_cone_finset`. -/
lemma mem_of_cone2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {yA yB q P₁ P₂ : E} {c₁ c₂ : ℝ}
    (hqB : yB + q ∈ C) (h1 : yA + P₁ ∈ C) (h2 : yA + P₂ ∈ C)
    (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂)
    (hvec : yB - yA = c₁ • (q - P₁) + c₂ • (q - P₂)) :
    yA + q ∈ C := by
  have h := mem_of_cone_finset hC (s := (Finset.univ : Finset (Fin 2)))
    (P := ![P₁, P₂]) (c := ![c₁, c₂]) hqB
    (fun i _ => by fin_cases i <;> simpa)
    (fun i _ => by fin_cases i <;> simpa)
    (by rw [Fin.sum_univ_two]; simpa using hvec)
  exact h

/-! #### Classical `n = 1` Bound: Every convex set in `ℝ²` has `HasAddVCDimAtMost C 3` -/

lemma not_convex_comb_of_shatters4 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {p : Fin 4 → E}
    {y : Set (Fin 4) → E} (hxy : ∀ i s, y s + p i ∈ C ↔ i ∈ s)
    (k : Fin 4) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hwk : w k = 0)
    (hwsum : ∑ i, w i = 1) (heq : ∑ i, w i • p i = p k) : False := by
  let S : Set (Fin 4) := {i | i ≠ k}
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 4)), w i = 0 ∨ y S + p i ∈ C := by
    intro i _
    by_cases hi : i = k
    · left; rw [hi, hwk]
    · right; exact (hxy i S).mpr hi
  let s' : Finset (Fin 4) := Finset.univ.erase k
  have hs'_sum : ∑ i ∈ s', w i = 1 := by
    have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k)
    linarith
  have hs'_comb : ∑ i ∈ s', w i • (y S + p i) ∈ C := by
    refine hC.sum_mem (fun i _ => hw i) hs'_sum (fun i hi => ?_)
    exact (hxy i S).mpr (Finset.ne_of_mem_erase hi)
  have hcalc : ∑ i ∈ s', w i • (y S + p i) = y S + p k := by
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hs'_sum, one_smul]
    congr 1
    have := Finset.add_sum_erase Finset.univ (fun i => w i • p i) (Finset.mem_univ k)
    rw [hwk, zero_smul, zero_add] at this
    rw [this, heq]
  rw [hcalc] at hs'_comb
  exact ((hxy k S).mp hs'_comb) rfl

/-- Helper: Any 4 points in `ℝ²` have a nontrivial zero-sum affine dependence. -/
lemma exists_affine_dep4 (p : Fin 4 → (Fin 2 → ℝ)) :
    ∃ α : Fin 4 → ℝ, (∃ i, α i ≠ 0) ∧ (∑ i, α i = 0) ∧ (∑ i, α i • p i = 0) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun α => ![∑ i, α i, ∑ i, α i * p i 0, ∑ i, α i * p i 1]
      map_add' := fun a b => by
        ext j; fin_cases j <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext j; fin_cases j <;> simp [mul_assoc, Finset.mul_sum] }
  have hrank : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ (Fin 4 → ℝ) := by
    simp
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨α, hα_mem, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hα_exists : ∃ i, α i ≠ 0 := by
    by_contra h
    push Not at h
    exact hα_ne (funext h)
  have hL0 := LinearMap.mem_ker.mp hα_mem
  have hsum0 : ∑ i, α i = 0 := congrFun hL0 0
  have hp0 : ∑ i, α i * p i 0 = 0 := congrFun hL0 1
  have hp1 : ∑ i, α i * p i 1 = 0 := congrFun hL0 2
  refine ⟨α, hα_exists, hsum0, ?_⟩
  ext j
  fin_cases j
  · simpa [Finset.sum_apply, smul_eq_mul] using hp0
  · simpa [Finset.sum_apply, smul_eq_mul] using hp1

/-- In `ℝ²`, if 4 shattered points have intersecting diagonals `w0•p0 + w2•p2 = w1•p1 + w3•p3`,
the 4-cone partition on `A = {0, 2}` and `B = {1, 3}` yields a contradiction. -/
lemma contradiction_quad_r2 {C : Set (Fin 2 → ℝ)} (hC : Convex ℝ C)
    {p : Fin 4 → (Fin 2 → ℝ)} {y : Set (Fin 4) → (Fin 2 → ℝ)}
    (hxy : ∀ i s, y s + p i ∈ C ↔ i ∈ s)
    {w0 w1 w2 w3 : ℝ} (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (h02 : w0 + w2 = 1) (h13 : w1 + w3 = 1)
    (hdiag : w0 • p 0 + w2 • p 2 = w1 • p 1 + w3 • p 3) : False := by
  let m : Fin 2 → ℝ := w0 • p 0 + w2 • p 2
  let eA : Fin 2 → ℝ := p 0 - m
  let eB : Fin 2 → ℝ := p 1 - m
  have hp2 : p 2 - m = (-(w0 / w2)) • eA := by
    have h0 : w0 • (p 0 - m) + w2 • (p 2 - m) = 0 := by
      have : w0 • (p 0 - m) + w2 • (p 2 - m) = (w0 • p 0 + w2 • p 2) - (w0 + w2) • m := by
        rw [smul_sub, smul_sub, add_smul]; abel
      rw [this, h02, one_smul, sub_self]
    have h1 : w2 • (p 2 - m) = (-w0) • eA := by
      have := eq_neg_of_add_eq_zero_right h0
      simpa [eA, neg_smul] using this
    calc p 2 - m = w2⁻¹ • (w2 • (p 2 - m)) := by rw [inv_smul_smul₀ (ne_of_gt hw2)]
      _ = w2⁻¹ • ((-w0) • eA) := by rw [h1]
      _ = (-(w0 / w2)) • eA := by rw [smul_smul]; congr 1; ring
  have hp3 : p 3 - m = (-(w1 / w3)) • eB := by
    have h0 : w1 • (p 1 - m) + w3 • (p 3 - m) = 0 := by
      have : w1 • (p 1 - m) + w3 • (p 3 - m) = (w1 • p 1 + w3 • p 3) - (w1 + w3) • m := by
        rw [smul_sub, smul_sub, add_smul]; abel
      rw [this, ← hdiag, h13, one_smul, sub_self]
    have h1 : w3 • (p 3 - m) = (-w1) • eB := by
      have := eq_neg_of_add_eq_zero_right h0
      simpa [eB, neg_smul] using this
    calc p 3 - m = w3⁻¹ • (w3 • (p 3 - m)) := by rw [inv_smul_smul₀ (ne_of_gt hw3)]
      _ = w3⁻¹ • ((-w1) • eB) := by rw [h1]
      _ = (-(w1 / w3)) • eB := by rw [smul_smul]; congr 1; ring
  -- Check eA, eB are linearly independent (otherwise 3 points collinear, violating SCP!)
  have hdet_ne : eA 0 * eB 1 - eA 1 * eB 0 ≠ 0 := by
    intro hdet
    -- If eA, eB are linearly dependent, then ∃ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧ a•eA + b•eB = 0
    have hdep : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • eA + b • eB = 0 := by
      by_cases hA0 : eA = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hA0]⟩
      · by_cases ha0 : eA 0 ≠ 0
        · refine ⟨-eB 0, eA 0, Or.inr ha0, ?_⟩
          ext j; fin_cases j
          · simp; ring
          · simp; linarith
        · push Not at ha0
          have ha1 : eA 1 ≠ 0 := by
            intro ha1; exact hA0 (by ext j; fin_cases j <;> assumption)
          refine ⟨-eB 1, eA 1, Or.inr ha1, ?_⟩
          ext j; fin_cases j
          · simp; linarith
          · simp; ring
    rcases hdep with ⟨a, b, hab, hlin⟩
    -- Wait: p0 - m = eA, p2 - m = -(w0/w2) eA, p1 - m = eB, p3 - m = -(w1/w3) eB!
    -- All 4 points lie on a single line through m, so one of {p0, p1, p2, p3} lies in conv of two others!
    -- Even simpler: if a = 0 then b ≠ 0 so eB = 0 so p 1 = m = w0•p0 + w2•p2, violating SCP!
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      have heB0 : eB = 0 := by
        rw [ha, zero_smul, zero_add] at hlin
        exact (smul_eq_zero.mp hlin).resolve_left hb
      have hp1m : p 1 = m := sub_eq_zero.mp heB0
      exact not_convex_comb_of_shatters4 hC hxy 1 (w := ![w0, 0, w2, 0])
        (fun i => by fin_cases i <;> simp <;> linarith) (by simp)
        (by rw [Fin.sum_univ_four]; simp; linarith)
        (by rw [Fin.sum_univ_four]; simp [hp1m, m])
    · by_cases hb : b = 0
      · have heA0 : eA = 0 := by
          rw [hb, zero_smul, add_zero] at hlin
          exact (smul_eq_zero.mp hlin).resolve_left ha
        have hp0m : p 0 = m := sub_eq_zero.mp heA0
        exact not_convex_comb_of_shatters4 hC hxy 0 (w := ![0, w1, 0, w3])
          (fun i => by fin_cases i <;> simp <;> linarith) (by simp)
          (by rw [Fin.sum_univ_four]; simp; linarith)
          (by rw [Fin.sum_univ_four]; simp [hp0m, m, hdiag])
      · let t : ℝ := -a / b
        have heB : eB = t • eA := by
          have : b • eB = (-a) • eA := by
            have := eq_neg_of_add_eq_zero_right hlin
            simpa [neg_smul] using this
          calc eB = b⁻¹ • (b • eB) := by rw [inv_smul_smul₀ hb]
            _ = b⁻¹ • ((-a) • eA) := by rw [this]
            _ = t • eA := by rw [smul_smul]; congr 1; ring
        have ht_ne : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
        rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
        · by_cases ht_ge : -(w0 / w2) ≤ t
          · let s : ℝ := -t * w2 / w0
            have hs0 : 0 ≤ s := div_nonneg (by nlinarith) (le_of_lt hw0)
            have hs1 : s ≤ 1 := by
              rw [div_le_one hw0]
              have := mul_le_mul_of_nonneg_right ht_ge (le_of_lt hw2)
              rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hw2)] at this
              linarith
            have hp1_eq : ((1 - s) * w0) • p 0 + ((1 - s) * w2 + s) • p 2 = p 1 := by
              have hm1 : p 1 - m = s • (p 2 - m) := by
                rw [hp2, smul_smul]
                have hcoeff : s * -(w0 / w2) = t := by
                  dsimp only [s]; field_simp [ne_of_gt hw0, ne_of_gt hw2]
                rw [hcoeff]; exact heB
              have h1m : (1 - s) • m + s • p 2 = p 1 := by
                have hadd := congrArg (· + m) hm1
                simp only [sub_add_cancel] at hadd
                rw [hadd, smul_sub, sub_smul, one_smul]; abel
              rw [← h1m]
              dsimp only [m]
              rw [smul_add, smul_smul, smul_smul, add_smul]; abel
            exact not_convex_comb_of_shatters4 hC hxy 1
              (w := ![(1 - s) * w0, 0, (1 - s) * w2 + s, 0])
              (fun i => by fin_cases i <;> simp <;> nlinarith) (by simp)
              (by rw [Fin.sum_univ_four]; simp; nlinarith)
              (by rw [Fin.sum_univ_four]; simp [hp1_eq])
          · push Not at ht_ge
            let r : ℝ := -(w0 / (w2 * t))
            have hden : w2 * t < 0 := mul_neg_of_pos_of_neg hw2 ht_neg
            have hr0 : 0 ≤ r := by
              have : w0 / (w2 * t) ≤ 0 := le_of_lt (div_neg_of_pos_of_neg hw0 hden)
              dsimp only [r]; linarith
            have hr1 : r ≤ 1 := by
              have h1 : w2 * t < -w0 := by
                have := mul_lt_mul_of_pos_left ht_ge hw2
                rw [mul_neg, mul_div_cancel₀ _ (ne_of_gt hw2)] at this
                linarith
              have h2 : w0 / (w2 * t) * (w2 * t) = w0 := div_mul_cancel₀ w0 (ne_of_lt hden)
              dsimp only [r]; nlinarith
            have hp2_eq : ((1 - r) * w1 + r) • p 1 + ((1 - r) * w3) • p 3 = p 2 := by
              have hm2 : p 2 - m = r • (p 1 - m) := by
                change p 2 - m = r • eB
                rw [hp2, heB, smul_smul]
                congr 1; dsimp only [r]; field_simp [ne_of_gt hw2, ht_ne]
              have h2m : (1 - r) • m + r • p 1 = p 2 := by
                have hadd := congrArg (· + m) hm2
                simp only [sub_add_cancel] at hadd
                rw [hadd, smul_sub, sub_smul, one_smul]; abel
              rw [← h2m, show m = w1 • p 1 + w3 • p 3 from hdiag]
              rw [smul_add, smul_smul, smul_smul, add_smul]; abel
            exact not_convex_comb_of_shatters4 hC hxy 2
              (w := ![0, (1 - r) * w1 + r, 0, (1 - r) * w3])
              (fun i => by fin_cases i <;> simp <;> nlinarith) (by simp)
              (by rw [Fin.sum_univ_four]; simp; nlinarith)
              (by rw [Fin.sum_univ_four]; simp [hp2_eq])
        · by_cases ht_le : t ≤ 1
          · have hp1_eq : ((1 - t) * w0 + t) • p 0 + ((1 - t) * w2) • p 2 = p 1 := by
              have h1m : (1 - t) • m + t • p 0 = p 1 := by
                have hadd := congrArg (· + m) heB
                dsimp only [eB, eA] at hadd
                simp only [sub_add_cancel] at hadd
                rw [hadd, smul_sub, sub_smul, one_smul]; abel
              rw [← h1m]; dsimp only [m]
              rw [smul_add, smul_smul, smul_smul, add_smul]; abel
            exact not_convex_comb_of_shatters4 hC hxy 1
              (w := ![(1 - t) * w0 + t, 0, (1 - t) * w2, 0])
              (fun i => by fin_cases i <;> simp <;> nlinarith) (by simp)
              (by rw [Fin.sum_univ_four]; simp; nlinarith)
              (by rw [Fin.sum_univ_four]; simp [hp1_eq])
          · push Not at ht_le
            let r : ℝ := 1 / t
            have hr0 : 0 ≤ r := div_nonneg zero_le_one (le_of_lt ht_pos)
            have hr1 : r ≤ 1 := (div_le_one ht_pos).mpr (le_of_lt ht_le)
            have hp0_eq : ((1 - r) * w1 + r) • p 1 + ((1 - r) * w3) • p 3 = p 0 := by
              have hm0 : p 0 - m = r • (p 1 - m) := by
                change eA = r • eB
                rw [heB, smul_smul]
                have : r * t = 1 := one_div_mul_cancel ht_ne
                rw [this, one_smul]
              have h0m : (1 - r) • m + r • p 1 = p 0 := by
                have hadd := congrArg (· + m) hm0
                simp only [sub_add_cancel] at hadd
                rw [hadd, smul_sub, sub_smul, one_smul]; abel
              rw [← h0m, show m = w1 • p 1 + w3 • p 3 from hdiag]
              rw [smul_add, smul_smul, smul_smul, add_smul]; abel
            exact not_convex_comb_of_shatters4 hC hxy 0
              (w := ![0, (1 - r) * w1 + r, 0, (1 - r) * w3])
              (fun i => by fin_cases i <;> simp <;> nlinarith) (by simp)
              (by rw [Fin.sum_univ_four]; simp; nlinarith)
              (by rw [Fin.sum_univ_four]; simp [hp0_eq])
  -- Now eA, eB form a basis of ℝ²! Apply the 4-cone partition on A = {0, 2}, B = {1, 3}!
  let A : Set (Fin 4) := {0, 2}
  let B : Set (Fin 4) := {1, 3}
  let yA := y A
  let yB := y B
  let v := yB - yA
  let det := eA 0 * eB 1 - eA 1 * eB 0
  let a : ℝ := (v 0 * eB 1 - v 1 * eB 0) / det
  let b : ℝ := (eA 0 * v 1 - eA 1 * v 0) / det
  have hv_eq : v = a • eA + b • eB := by
    have hdet_ne' : eB 1 * eA 0 - eB 0 * eA 1 ≠ 0 := by intro h; apply hdet_ne; linarith
    ext j; fin_cases j
    · change v 0 = a * eA 0 + b * eB 0
      dsimp only [a, b, det]; field_simp [hdet_ne, hdet_ne']; ring
    · change v 1 = a * eA 1 + b * eB 1
      dsimp only [a, b, det]; field_simp [hdet_ne, hdet_ne']; ring
  have h0A : yA + p 0 ∈ C := (hxy 0 A).mpr (by simp [A])
  have h2A : yA + p 2 ∈ C := (hxy 2 A).mpr (by simp [A])
  have h1B : yB + p 1 ∈ C := (hxy 1 B).mpr (by simp [B])
  have h3B : yB + p 3 ∈ C := (hxy 3 B).mpr (by simp [B])
  have h1nA : yA + p 1 ∉ C := fun h => by have := (hxy 1 A).mp h; simp [A] at this
  have h3nA : yA + p 3 ∉ C := fun h => by have := (hxy 3 A).mp h; simp [A] at this
  have h0nB : yB + p 0 ∉ C := fun h => by have := (hxy 0 B).mp h; simp [B] at this
  have h2nB : yB + p 2 ∉ C := fun h => by have := (hxy 2 B).mp h; simp [B] at this
  let lam : ℝ := w2 / w0
  let mu : ℝ := w1 / w3
  have hlam : 0 < lam := div_pos hw2 hw0
  have hmu : 0 < mu := div_pos hw1 hw3
  have hw2_sub : w2 = 1 - w0 := by linarith
  have hw3_sub : w3 = 1 - w1 := by linarith
  -- Cone 1 (q = p 1 ∉ A): b ≥ -a ∧ b ≥ lam * a
  have hCone1 : -a ≤ b → lam * a ≤ b → False := by
    intro h1 h2
    let c0 : ℝ := w0 * b - w2 * a
    let c2 : ℝ := w2 * (a + b)
    have hc0 : 0 ≤ c0 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hw0)
      have hEq : w0 * (lam * a) = w2 * a := by dsimp only [lam]; field_simp [ne_of_gt hw0]
      dsimp only [c0]; linarith
    have hc2 : 0 ≤ c2 := mul_nonneg (le_of_lt hw2) (by linarith)
    have hvec : yB - yA = c0 • (p 1 - p 0) + c2 • (p 1 - p 2) := by
      have h10 : p 1 - p 0 = eB - eA := by dsimp only [eA, eB]; abel
      have h12 : p 1 - p 2 = eB + (w0 / w2) • eA := by
        have : p 1 - p 2 = (p 1 - m) - (p 2 - m) := by abel
        rw [this, hp2]; change eB - (-(w0 / w2)) • eA = _; rw [neg_smul, sub_neg_eq_add]
      rw [h10, h12, show yB - yA = v from rfl, hv_eq]
      have hA_c : -c0 + c2 * (w0 / w2) = a := by
        dsimp only [c0, c2]; field_simp [ne_of_gt hw2]; rw [hw2_sub]; ring
      have hB_c : c0 + c2 = b := by dsimp only [c0, c2]; rw [hw2_sub]; ring
      rw [← hA_c, ← hB_c]; module
    exact h1nA (mem_of_cone2 hC h1B h0A h2A hc0 hc2 hvec)
  -- Cone 2 (q = p 3 ∉ A): b ≤ mu * a ∧ b ≤ -(lam * mu) * a
  have hCone2 : b ≤ mu * a → b ≤ -(lam * mu) * a → False := by
    intro h1 h2
    let c0 : ℝ := -(w0 * w3 * b + w2 * w1 * a) / w1
    let c2 : ℝ := w2 * (w1 * a - w3 * b) / w1
    have hc0 : 0 ≤ c0 := by
      have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt hw0) (le_of_lt hw3))
      have hEq : w0 * w3 * (-(lam * mu) * a) = -(w2 * w1 * a) := by
        dsimp only [lam, mu]; field_simp [ne_of_gt hw0, ne_of_gt hw3]
      exact div_nonneg (by linarith) (le_of_lt hw1)
    have hc2 : 0 ≤ c2 := by
      have h1' := mul_le_mul_of_nonneg_left h1 (le_of_lt hw3)
      have hEq : w3 * (mu * a) = w1 * a := by dsimp only [mu]; field_simp [ne_of_gt hw3]
      exact div_nonneg (mul_nonneg (le_of_lt hw2) (by linarith)) (le_of_lt hw1)
    have hvec : yB - yA = c0 • (p 3 - p 0) + c2 • (p 3 - p 2) := by
      have h30 : p 3 - p 0 = (-(w1 / w3)) • eB - eA := by
        have : p 3 - p 0 = (p 3 - m) - (p 0 - m) := by abel
        rw [this, hp3]
      have h32 : p 3 - p 2 = (-(w1 / w3)) • eB + (w0 / w2) • eA := by
        have : p 3 - p 2 = (p 3 - m) - (p 2 - m) := by abel
        rw [this, hp3, hp2, neg_smul (w0 / w2) eA, sub_neg_eq_add]
      rw [h30, h32, show yB - yA = v from rfl, hv_eq]
      have hA_c : -c0 + c2 * (w0 / w2) = a := by
        dsimp only [c0, c2]; field_simp [ne_of_gt hw1, ne_of_gt hw2]; rw [hw2_sub]; ring
      have hB_c : c0 * -(w1 / w3) + c2 * -(w1 / w3) = b := by
        dsimp only [c0, c2]; field_simp [ne_of_gt hw1, ne_of_gt hw3]; rw [hw2_sub]; ring
      rw [← hA_c, ← hB_c]; module
    exact h3nA (mem_of_cone2 hC h3B h0A h2A hc0 hc2 hvec)
  -- Cone 3 (q = p 0 ∉ B): b ≤ -a ∧ mu * a ≤ b
  have hCone3 : b ≤ -a → mu * a ≤ b → False := by
    intro h1 h2
    let c1 : ℝ := w3 * b - w1 * a
    let c3 : ℝ := w3 * (-a - b)
    have hc1 : 0 ≤ c1 := by
      have h2' := mul_le_mul_of_nonneg_left h2 (le_of_lt hw3)
      have hEq : w3 * (mu * a) = w1 * a := by dsimp only [mu]; field_simp [ne_of_gt hw3]
      dsimp only [c1]; linarith
    have hc3 : 0 ≤ c3 := mul_nonneg (le_of_lt hw3) (by linarith)
    have hvec : yA - yB = c1 • (p 0 - p 1) + c3 • (p 0 - p 3) := by
      have h01 : p 0 - p 1 = eA - eB := by dsimp only [eA, eB]; abel
      have h03 : p 0 - p 3 = eA + (w1 / w3) • eB := by
        have : p 0 - p 3 = (p 0 - m) - (p 3 - m) := by abel
        rw [this, hp3]; change eA - (-(w1 / w3)) • eB = _; rw [neg_smul, sub_neg_eq_add]
      have hneg : yA - yB = (-a) • eA + (-b) • eB := by
        have : yA - yB = -v := by dsimp only [v]; abel
        rw [this, hv_eq, neg_add, neg_smul, neg_smul]
      rw [h01, h03, hneg]
      have hA_c : c1 + c3 = -a := by dsimp only [c1, c3]; rw [hw3_sub]; ring
      have hB_c : -c1 + c3 * (w1 / w3) = -b := by
        dsimp only [c1, c3]; field_simp [ne_of_gt hw3]; rw [hw3_sub]; ring
      rw [← hA_c, ← hB_c]; module
    exact h0nB (mem_of_cone2 hC h0A h1B h3B hc1 hc3 hvec)
  -- Cone 4 (q = p 2 ∉ B): b ≤ lam * a ∧ -(lam * mu) * a ≤ b
  have hCone4 : b ≤ lam * a → -(lam * mu) * a ≤ b → False := by
    intro h1 h2
    let c1 : ℝ := (w0 * w3 * b + w2 * w1 * a) / w0
    let c3 : ℝ := w3 * (w2 * a - w0 * b) / w0
    have hc1 : 0 ≤ c1 := by
      have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt hw0) (le_of_lt hw3))
      have hEq : w0 * w3 * (-(lam * mu) * a) = -(w2 * w1 * a) := by
        dsimp only [lam, mu]; field_simp [ne_of_gt hw0, ne_of_gt hw3]
      exact div_nonneg (by linarith) (le_of_lt hw0)
    have hc3 : 0 ≤ c3 := by
      have h1' := mul_le_mul_of_nonneg_left h1 (le_of_lt hw0)
      have hEq : w0 * (lam * a) = w2 * a := by dsimp only [lam]; field_simp [ne_of_gt hw0]
      exact div_nonneg (mul_nonneg (le_of_lt hw3) (by linarith)) (le_of_lt hw0)
    have hvec : yA - yB = c1 • (p 2 - p 1) + c3 • (p 2 - p 3) := by
      have h21 : p 2 - p 1 = (-(w0 / w2)) • eA - eB := by
        have : p 2 - p 1 = (p 2 - m) - (p 1 - m) := by abel
        rw [this, hp2]
      have h23 : p 2 - p 3 = (-(w0 / w2)) • eA + (w1 / w3) • eB := by
        have : p 2 - p 3 = (p 2 - m) - (p 3 - m) := by abel
        rw [this, hp2, hp3, neg_smul (w1 / w3) eB, sub_neg_eq_add]
      have hneg : yA - yB = (-a) • eA + (-b) • eB := by
        have : yA - yB = -v := by dsimp only [v]; abel
        rw [this, hv_eq, neg_add, neg_smul, neg_smul]
      rw [h21, h23, hneg]
      have hA_c : c1 * -(w0 / w2) + c3 * -(w0 / w2) = -a := by
        dsimp only [c1, c3]; field_simp [ne_of_gt hw0, ne_of_gt hw2]; rw [hw3_sub]; ring
      have hB_c : -c1 + c3 * (w1 / w3) = -b := by
        dsimp only [c1, c3]; field_simp [ne_of_gt hw0, ne_of_gt hw3]; rw [hw3_sub]; ring
      rw [← hA_c, ← hB_c]; module
    exact h2nB (mem_of_cone2 hC h2A h1B h3B hc1 hc3 hvec)
  -- The 4 cones partition all of ℝ²!
  have hlm : 0 < lam * mu := mul_pos hlam hmu
  by_cases ha : 0 ≤ a
  · have h1_le : -a ≤ lam * a := by
      have : 0 ≤ lam * a := mul_nonneg (le_of_lt hlam) ha; linarith
    have h2_le : -(lam * mu) * a ≤ mu * a := by
      have hA : 0 ≤ (lam * mu) * a := mul_nonneg (le_of_lt hlm) ha
      have hB : 0 ≤ mu * a := mul_nonneg (le_of_lt hmu) ha
      linarith
    by_cases h1 : lam * a ≤ b
    · exact hCone1 (le_trans h1_le h1) h1
    · by_cases h2 : -(lam * mu) * a ≤ b
      · exact hCone4 (le_of_lt (not_le.mp h1)) h2
      · exact hCone2 (le_trans (le_of_lt (not_le.mp h2)) h2_le) (le_of_lt (not_le.mp h2))
  · push Not at ha
    have h1_le : lam * a ≤ -a := by
      have : lam * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam) (le_of_lt ha); linarith
    have h2_le : mu * a ≤ -(lam * mu) * a := by
      have hA : mu * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmu) (le_of_lt ha)
      have hB : (lam * mu) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlm) (le_of_lt ha)
      linarith
    by_cases h1 : -a ≤ b
    · exact hCone1 h1 (le_trans h1_le h1)
    · by_cases h2 : mu * a ≤ b
      · exact hCone3 (le_of_lt (not_le.mp h1)) h2
      · exact hCone2 (le_of_lt (not_le.mp h2)) (le_trans (le_of_lt (not_le.mp h2)) h2_le)

/-- Every convex set in `Fin 2 → ℝ` has `HasAddVCDimAtMost C 3`. -/
lemma hasAddVCDimAtMost_three_of_convex_fin2 {C : Set (Fin 2 → ℝ)} (hC : Convex ℝ C) :
    HasAddVCDimAtMost C 3 := by
  intro p y hxy
  obtain ⟨α, ⟨i0, hi0⟩, hsum0, hlin0⟩ := exists_affine_dep4 p
  -- Split indices into P = {i | 0 < α i} and N = {i | α i < 0}
  let P : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < α i)
  let N : Finset (Fin 4) := Finset.univ.filter (fun i => α i < 0)
  have hSpos : 0 < ∑ i ∈ P, α i := by
    by_contra hle
    push Not at hle
    have hP_eq : ∑ i ∈ P, α i = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
    have hP_empty : P = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]
      intro hi
      have hpos := (Finset.mem_filter.mp hi).2
      have hge := Finset.single_le_sum (fun j hj => le_of_lt (Finset.mem_filter.mp hj).2) hi
      linarith
    have hall_le : ∀ i, α i ≤ 0 := by
      intro i; by_contra hgt; push Not at hgt
      have : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      rw [hP_empty] at this; exact Finset.notMem_empty i this
    have hall_zero : ∀ i, α i = 0 := by
      intro i
      have hle' := Finset.single_le_sum (f := fun j => -α j) (fun j _ => by linarith [hall_le j]) (Finset.mem_univ i)
      have hsum_neg : ∑ j : Fin 4, -α j = 0 := by rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      linarith [hall_le i]
    exact hi0 (hall_zero i0)
  have hS_eq : ∑ i ∈ P, α i = ∑ i ∈ N, (-α i) := by
    have hpart : ∑ i : Fin 4, α i = (∑ i ∈ P, α i) + (∑ i ∈ N, α i) := by
      have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hi
      push Not at hi; linarith
    rw [Finset.sum_neg_distrib]; linarith
  have hP_nonempty : P.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h] at hSpos; simp at hSpos
  have hN_nonempty : N.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h] at hS_eq; simp at hS_eq; linarith
  let S : ℝ := ∑ i ∈ P, α i
  -- Helper: if P = {k}, then p k is a convex combination of N!
  have hnot_P_card1 : P.card ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
    have hSk : S = α k := by dsimp only [S]; rw [hk, Finset.sum_singleton]
    let w : Fin 4 → ℝ := fun i => if i ∈ N then (-α i) / S else 0
    have hw_nn : ∀ i, 0 ≤ w i := by
      intro i; dsimp only [w]; split_ifs with hi
      · exact div_nonneg (by linarith [(Finset.mem_filter.mp hi).2]) (le_of_lt hSpos)
      · exact le_refl 0
    have hwk : w k = 0 := by
      have hkP : k ∈ P := by rw [hk]; simp
      have hk_pos : 0 < α k := (Finset.mem_filter.mp hkP).2
      have hkN : k ∉ N := fun h => by linarith [(Finset.mem_filter.mp h).2]
      simp [w, hkN]
    have hw_sum : ∑ i, w i = 1 := by
      have : ∑ i, w i = ∑ i ∈ N, (-α i) / S := by
        dsimp only [w]; rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [this, ← Finset.sum_div, ← hS_eq]
      exact div_self (ne_of_gt hSpos)
    have heq : ∑ i, w i • p i = p k := by
      have h1' : ∑ i : Fin 4, α i • p i = (∑ i ∈ P, α i • p i) + (∑ i ∈ N, α i • p i) := by
        have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
        rw [← Finset.sum_union hdisj]; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hi
        push Not at hi
        have h0 : α i = 0 := by linarith
        rw [h0, zero_smul]
      rw [hlin0, hk, Finset.sum_singleton] at h1'
      have h2' : ∑ i ∈ N, (-α i) • p i = α k • p k := by
        have : ∑ i ∈ N, (-α i) • p i = -(∑ i ∈ N, α i • p i) := by
          simp [neg_smul, Finset.sum_neg_distrib]
        rw [this, eq_neg_of_add_eq_zero_right h1'.symm, neg_neg]
      have h3' : ∑ i, w i • p i = ∑ i ∈ N, ((-α i) / S) • p i := by
        dsimp only [w]
        simp_rw [ite_smul, zero_smul]
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [h3']
      simp_rw [div_eq_inv_mul, mul_smul]
      rw [← Finset.smul_sum, h2', ← hSk, inv_smul_smul₀ (ne_of_gt hSpos)]
    exact not_convex_comb_of_shatters4 hC hxy k hw_nn hwk hw_sum heq
  have hnot_N_card1 : N.card ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
    have hSk : S = -α k := by dsimp only [S]; rw [hS_eq, hk, Finset.sum_singleton]
    let w : Fin 4 → ℝ := fun i => if i ∈ P then α i / S else 0
    have hw_nn : ∀ i, 0 ≤ w i := by
      intro i; dsimp only [w]; split_ifs with hi
      · exact div_nonneg (le_of_lt (Finset.mem_filter.mp hi).2) (le_of_lt hSpos)
      · exact le_refl 0
    have hwk : w k = 0 := by
      have hkN : k ∈ N := by rw [hk]; simp
      have hk_neg : α k < 0 := (Finset.mem_filter.mp hkN).2
      have hkP : k ∉ P := fun h => by linarith [(Finset.mem_filter.mp h).2]
      simp [w, hkP]
    have hw_sum : ∑ i, w i = 1 := by
      have : ∑ i, w i = ∑ i ∈ P, α i / S := by
        dsimp only [w]; rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [this, ← Finset.sum_div]
      exact div_self (ne_of_gt hSpos)
    have heq : ∑ i, w i • p i = p k := by
      have h1' : ∑ i : Fin 4, α i • p i = (∑ i ∈ P, α i • p i) + (∑ i ∈ N, α i • p i) := by
        have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
        rw [← Finset.sum_union hdisj]; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hi
        push Not at hi
        have h0 : α i = 0 := by linarith
        rw [h0, zero_smul]
      rw [hlin0, hk, Finset.sum_singleton] at h1'
      have h2' : ∑ i ∈ P, α i • p i = (-α k) • p k := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left h1'.symm
      have h3' : ∑ i, w i • p i = ∑ i ∈ P, (α i / S) • p i := by
        dsimp only [w]
        simp_rw [ite_smul, zero_smul]
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [h3']
      simp_rw [div_eq_inv_mul, mul_smul]
      rw [← Finset.smul_sum, h2', ← hSk, inv_smul_smul₀ (ne_of_gt hSpos)]
    exact not_convex_comb_of_shatters4 hC hxy k hw_nn hwk hw_sum heq
  -- Therefore P.card = 2 and N.card = 2!
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  have hcard_le : P.card + N.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr hP_nonempty
  have hN_pos : 1 ≤ N.card := Finset.card_pos.mpr hN_nonempty
  have hP2 : P.card = 2 := by omega
  have hN2 : N.card = 2 := by omega
  obtain ⟨a0, a2, ha02, hPeq⟩ := Finset.card_eq_two.mp hP2
  obtain ⟨b1, b3, hb13, hNeq⟩ := Finset.card_eq_two.mp hN2
  -- Build permutation σ : Equiv.Perm (Fin 4) sending 0↦a0, 1↦b1, 2↦a2, 3↦b3!
  have hdisj_elem : ∀ x ∈ P, ∀ z ∈ N, x ≠ z := fun x hx z hz h => by
    subst h; exact Finset.disjoint_left.mp hdisj hx hz
  have h01 : a0 ≠ b1 := hdisj_elem a0 (by rw [hPeq]; simp) b1 (by rw [hNeq]; simp)
  have h03 : a0 ≠ b3 := hdisj_elem a0 (by rw [hPeq]; simp) b3 (by rw [hNeq]; simp)
  have h21 : a2 ≠ b1 := hdisj_elem a2 (by rw [hPeq]; simp) b1 (by rw [hNeq]; simp)
  have h23 : a2 ≠ b3 := hdisj_elem a2 (by rw [hPeq]; simp) b3 (by rw [hNeq]; simp)
  let f : Fin 4 → Fin 4 := ![a0, b1, a2, b3]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact absurd hij ha02 | exact absurd hij.symm ha02
                    | exact absurd hij hb13 | exact absurd hij.symm hb13
                    | exact absurd hij h01  | exact absurd hij.symm h01
                    | exact absurd hij h03  | exact absurd hij.symm h03
                    | exact absurd hij h21  | exact absurd hij.symm h21
                    | exact absurd hij h23  | exact absurd hij.symm h23
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hxy' : ∀ i s, y (σ '' s) + p (σ i) ∈ C ↔ i ∈ s := fun i s =>
    (hxy (σ i) (σ '' s)).trans σ.injective.mem_set_image
  have ha0_pos : 0 < α a0 := (Finset.mem_filter.mp (show a0 ∈ P by rw [hPeq]; simp)).2
  have ha2_pos : 0 < α a2 := (Finset.mem_filter.mp (show a2 ∈ P by rw [hPeq]; simp)).2
  have hb1_neg : α b1 < 0 := (Finset.mem_filter.mp (show b1 ∈ N by rw [hNeq]; simp)).2
  have hb3_neg : α b3 < 0 := (Finset.mem_filter.mp (show b3 ∈ N by rw [hNeq]; simp)).2
  have hSP : S = α a0 + α a2 := by dsimp only [S]; rw [hPeq, Finset.sum_pair ha02]
  have hSN : S = (-α b1) + (-α b3) := by dsimp only [S]; rw [hS_eq, hNeq, Finset.sum_pair hb13]
  have hdiag_raw : α a0 • p a0 + α a2 • p a2 = (-α b1) • p b1 + (-α b3) • p b3 := by
    have hunion : P ∪ N = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_union_of_disjoint hdisj, hP2, hN2]; simp)
    have htot := hlin0
    rw [← hunion, Finset.sum_union hdisj, hPeq, hNeq, Finset.sum_pair ha02, Finset.sum_pair hb13] at htot
    rw [neg_smul, neg_smul, ← neg_add]
    exact eq_neg_of_add_eq_zero_left htot
  have hdiag : (α a0 / S) • p (σ 0) + (α a2 / S) • p (σ 2) =
      ((-α b1) / S) • p (σ 1) + ((-α b3) / S) • p (σ 3) := by
    have h0 : σ 0 = a0 := rfl
    have h1 : σ 1 = b1 := rfl
    have h2 : σ 2 = a2 := rfl
    have h3 : σ 3 = b3 := rfl
    rw [h0, h1, h2, h3]
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [← smul_add, ← smul_add, hdiag_raw]
  exact contradiction_quad_r2 hC hxy'
    (div_pos ha0_pos hSpos) (div_pos (by linarith) hSpos)
    (div_pos ha2_pos hSpos) (div_pos (by linarith) hSpos)
    (by rw [← add_div, ← hSP, div_self (ne_of_gt hSpos)])
    (by rw [← add_div, ← hSN, div_self (ne_of_gt hSpos)])
    hdiag

/-! #### `n`-Grid Shattering, Strict Convex Position, and Subspace Dimension Bounds -/

/-- A `3^n` Minkowski sum grid `∑ k, x k (p k)` is shattered by translates of `C`. -/
def ShattersGridN {E : Type*} [AddCommGroup E] (C : Set E) (n : ℕ)
    (x : Fin n → Fin 3 → E) : Prop :=
  ∃ y : Set (Fin n → Fin 3) → E, ∀ p S, y S + ∑ k, x k (p k) ∈ C ↔ p ∈ S

lemma shattersGridN_of_not_hasAddVCNDimAtMost {E : Type*} [AddCommGroup E] {C : Set E} {n : ℕ}
    (h : ¬ HasAddVCNDimAtMost C n 2) :
    ∃ x : Fin n → Fin 3 → E, ShattersGridN C n x := by
  unfold HasAddVCNDimAtMost at h
  push Not at h
  rcases h with ⟨x, y, hxy⟩
  exact ⟨x, y, hxy⟩

lemma ShattersGridN.of_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {C : Set E} {n : ℕ} {x : Fin n → Fin 3 → E}
    (L : E ≃ₗ[ℝ] F) (h : ShattersGridN C n x) :
    ShattersGridN (L '' C) n (fun k j => L (x k j)) := by
  rcases h with ⟨y, hy⟩
  refine ⟨fun S => L (y S), fun p S => ?_⟩
  have hmap : L (y S) + ∑ k, L (x k (p k)) = L (y S + ∑ k, x k (p k)) := by
    rw [← map_sum, ← map_add]
  rw [hmap, L.injective.mem_set_image]
  exact hy p S

/-- Strict convex position: no grid point `P p` is a convex combination of `{P q : q ≠ p}`. -/
lemma not_convex_comb_of_shattersGridN {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {n : ℕ} {x : Fin n → Fin 3 → E}
    (hsh : ShattersGridN C n x) (p : Fin n → Fin 3)
    {s : Finset (Fin n → Fin 3)} {w : (Fin n → Fin 3) → ℝ}
    (hp_not_mem : p ∉ s) (hw : ∀ q ∈ s, 0 ≤ w q) (hwsum : ∑ q ∈ s, w q = 1)
    (heq : ∑ q ∈ s, w q • (∑ k, x k (q k)) = ∑ k, x k (p k)) : False := by
  rcases hsh with ⟨y, hy⟩
  let S : Set (Fin n → Fin 3) := {q | q ≠ p}
  have hcomb : ∑ q ∈ s, w q • (y S + ∑ k, x k (q k)) ∈ C := by
    refine hC.sum_mem hw hwsum fun q hq => ?_
    exact (hy q S).mpr (fun hqp => hp_not_mem (hqp ▸ hq))
  have hcalc : ∑ q ∈ s, w q • (y S + ∑ k, x k (q k)) = y S + ∑ k, x k (p k) := by
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hwsum, one_smul, heq]
  rw [hcalc] at hcomb
  exact ((hy p S).mp hcomb) rfl

/-- Each 3-point factor `x k` is non-collinear: its difference subspace `U k` has `finrank = 2`. -/
lemma finrank_factor_eq_two {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) {n : ℕ} {x : Fin n → Fin 3 → E}
    (hsh : ShattersGridN C n x) (k0 : Fin n) :
    Module.finrank ℝ (Submodule.span ℝ ({x k0 1 - x k0 0, x k0 2 - x k0 0} : Set E)) = 2 := by
  let U := Submodule.span ℝ ({x k0 1 - x k0 0, x k0 2 - x k0 0} : Set E)
  have hle : Module.finrank ℝ U ≤ 2 := by
    have h1 := finrank_span_le_card (R := ℝ) ({x k0 1 - x k0 0, x k0 2 - x k0 0} : Set E)
    refine h1.trans ?_
    have hcard : ({x k0 1 - x k0 0, x k0 2 - x k0 0} : Set E).toFinset.card ≤ 2 := by
      simpa using Finset.card_le_two (a := x k0 1 - x k0 0) (b := x k0 2 - x k0 0)
    simpa [Fintype.card_coe] using hcard
  by_contra hne
  change Module.finrank ℝ U ≠ 2 at hne
  have hlt : Module.finrank ℝ U ≤ 1 := by omega
  let v1 : U := ⟨x k0 1 - x k0 0, Submodule.subset_span (by simp)⟩
  let v2 : U := ⟨x k0 2 - x k0 0, Submodule.subset_span (by simp)⟩
  let L : (Fin 2 → ℝ) →ₗ[ℝ] U :=
    { toFun := fun c => c 0 • v1 + c 1 • v2
      map_add' := fun a b => by simp [add_smul]; abel
      map_smul' := fun r a => by simp [smul_add, smul_smul] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have h2 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp at h2; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hc0 : c 0 • (x k0 1 - x k0 0) + c 1 • (x k0 2 - x k0 0) = 0 := by
    have := congrArg Subtype.val (LinearMap.mem_ker.mp hc_mem)
    simpa [L, v1, v2] using this
  let α : Fin 3 → ℝ := ![-(c 0 + c 1), c 0, c 1]
  have hα_sum : ∑ j, α j = 0 := by rw [Fin.sum_univ_three]; simp [α]
  have hα_lin : ∑ j, α j • x k0 j = 0 := by
    rw [Fin.sum_univ_three]
    have h0 : α 0 = -(c 0 + c 1) := rfl
    have h1 : α 1 = c 0 := rfl
    have h2 : α 2 = c 1 := rfl
    rw [h0, h1, h2]
    have : -(c 0 + c 1) • x k0 0 + c 0 • x k0 1 + c 1 • x k0 2 =
        c 0 • (x k0 1 - x k0 0) + c 1 • (x k0 2 - x k0 0) := by
      rw [smul_sub, smul_sub, neg_add, add_smul, neg_smul, neg_smul]; abel
    rw [this, hc0]
  have hα_ne : ∃ j : Fin 3, α j ≠ 0 := by
    by_contra h; push Not at h
    apply hc_ne; ext i; fin_cases i
    · simpa [α] using h 1
    · simpa [α] using h 2
  have hex : ∃ (m : Fin 3) (β : Fin 3 → ℝ),
      β m < 0 ∧ (∀ j ≠ m, 0 ≤ β j) ∧ (∑ j, β j = 0) ∧ (∑ j, β j • x k0 j = 0) := by
    have hcase : ∀ γ : Fin 3 → ℝ, (∃ j, γ j ≠ 0) → (∑ j, γ j = 0) →
        (∃ m, γ m < 0 ∧ ∀ j ≠ m, 0 ≤ γ j) ∨ (∃ m, 0 < γ m ∧ ∀ j ≠ m, γ j ≤ 0) := by
      intro γ hne' hsum'
      rw [Fin.sum_univ_three] at hsum'
      by_cases h0 : 0 ≤ γ 0 <;> by_cases h1 : 0 ≤ γ 1 <;> by_cases h2 : 0 ≤ γ 2
      · exfalso
        rcases hne' with ⟨j, hj⟩
        fin_cases j
        · exact hj (show γ 0 = 0 by linarith)
        · exact hj (show γ 1 = 0 by linarith)
        · exact hj (show γ 2 = 0 by linarith)
      · left; exact ⟨2, by linarith, fun j hj => by fin_cases j <;> simp_all⟩
      · left; exact ⟨1, by linarith, fun j hj => by fin_cases j <;> simp_all⟩
      · right; exact ⟨0, by linarith, fun j hj => by fin_cases j <;> simp_all <;> linarith⟩
      · left; exact ⟨0, by linarith, fun j hj => by fin_cases j <;> simp_all⟩
      · right; exact ⟨1, by linarith, fun j hj => by fin_cases j <;> simp_all <;> linarith⟩
      · right; exact ⟨2, by linarith, fun j hj => by fin_cases j <;> simp_all <;> linarith⟩
      · exfalso; linarith
    rcases hcase α hα_ne hα_sum with ⟨m, hm, ho⟩ | ⟨m, hm, ho⟩
    · exact ⟨m, α, hm, ho, hα_sum, hα_lin⟩
    · refine ⟨m, fun j => -α j, by linarith, fun j hj => by linarith [ho j hj], ?_, ?_⟩
      · rw [Finset.sum_neg_distrib, hα_sum, neg_zero]
      · simp_rw [neg_smul]; rw [Finset.sum_neg_distrib, hα_lin, neg_zero]
  rcases hex with ⟨m, β, hm_neg, hβ_nn, hβ_sum, hβ_lin⟩
  let base : Fin n → Fin 3 := fun _ => 0
  let p_of : Fin 3 → (Fin n → Fin 3) := fun j => Function.update base k0 j
  have hp_inj : Function.Injective p_of := by
    intro a b hab
    have := congrFun hab k0
    simpa [p_of] using this
  let S : ℝ := -β m
  have hS : 0 < S := by linarith
  let s : Finset (Fin n → Fin 3) := (Finset.univ.erase m).image p_of
  have hpm_not : p_of m ∉ s := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    exact (Finset.ne_of_mem_erase hj) (hp_inj hjeq)
  let w : (Fin n → Fin 3) → ℝ := fun q => β (q k0) / S
  have hw_nn : ∀ q ∈ s, 0 ≤ w q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
    dsimp only [w, p_of]; simp only [Function.update_self]
    exact div_nonneg (hβ_nn j (Finset.ne_of_mem_erase hj)) (le_of_lt hS)
  have hw_sum : ∑ q ∈ s, w q = 1 := by
    rw [Finset.sum_image (fun a _ b _ h => hp_inj h)]
    have : ∀ j ∈ Finset.univ.erase m, w (p_of j) = β j / S := by
      intro j _; dsimp only [w, p_of]; simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_div]
    have hsum_er : ∑ j ∈ Finset.univ.erase m, β j = S := by
      have := Finset.add_sum_erase Finset.univ β (Finset.mem_univ m)
      dsimp only [S]; linarith
    rw [hsum_er, div_self (ne_of_gt hS)]
  have heq : ∑ q ∈ s, w q • (∑ k, x k (q k)) = ∑ k, x k (p_of m k) := by
    rw [Finset.sum_image (fun a _ b _ h => hp_inj h)]
    have hterm : ∀ j ∈ Finset.univ.erase m,
        w (p_of j) • (∑ k, x k (p_of j k)) =
          (β j / S) • (x k0 j + ∑ k ∈ Finset.univ.erase k0, x k 0) := by
      intro j _
      have hwj : w (p_of j) = β j / S := by dsimp only [w, p_of]; simp
      rw [hwj]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      dsimp only [p_of, base]; simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [Finset.sum_congr rfl hterm]
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
    have hsum_er : ∑ j ∈ Finset.univ.erase m, β j / S = 1 := by
      rw [← Finset.sum_div]
      have := Finset.add_sum_erase Finset.univ β (Finset.mem_univ m)
      have : ∑ j ∈ Finset.univ.erase m, β j = S := by dsimp only [S]; linarith
      rw [this, div_self (ne_of_gt hS)]
    rw [hsum_er, one_smul]
    have hxk0 : ∑ j ∈ Finset.univ.erase m, (β j / S) • x k0 j = x k0 m := by
      simp_rw [div_eq_inv_mul, mul_smul]
      rw [← Finset.smul_sum]
      have hlin_er : ∑ j ∈ Finset.univ.erase m, β j • x k0 j = S • x k0 m := by
        have := Finset.add_sum_erase Finset.univ (fun j => β j • x k0 j) (Finset.mem_univ m)
        rw [hβ_lin] at this
        have hneg := eq_neg_of_add_eq_zero_right this
        rw [hneg]; dsimp only [S]; rw [neg_smul]
      rw [hlin_er, inv_smul_smul₀ (ne_of_gt hS)]
    rw [hxk0, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    dsimp only [p_of, base]; simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  exact not_convex_comb_of_shattersGridN hC hsh (p_of m) hpm_not hw_nn hw_sum heq

/-- Median of three reals `a, b, c`. -/
def med3 (a b c : ℝ) : ℝ :=
  max (min a b) (min (max a b) c)

lemma med3_eq_mid {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : med3 a b c = b := by
  unfold med3
  rw [min_eq_left hab, max_eq_right hab, min_eq_left hbc, max_eq_right hab]

lemma med3_symm_ab (a b c : ℝ) : med3 a b c = med3 b a c := by
  unfold med3; rw [min_comm a b, max_comm a b]

lemma med3_symm_bc (a b c : ℝ) : med3 a b c = med3 a c b := by
  unfold med3
  rcases le_total a b with hab | hba <;>
  rcases le_total b c with hbc | hcb <;>
  rcases le_total a c with hac | hca <;>
  simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] <;> linarith

lemma med3_neg (a b c : ℝ) : med3 (-a) (-b) (-c) = -med3 a b c := by
  unfold med3
  rcases le_total a b with hab | hba <;>
  rcases le_total b c with hbc | hcb <;>
  rcases le_total a c with hac | hca <;>
  simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, neg_le_neg_iff, *] <;> linarith

lemma med3_smul_nonneg {t : ℝ} (ht : 0 ≤ t) (a b c : ℝ) :
    med3 (t * a) (t * b) (t * c) = t * med3 a b c := by
  unfold med3
  rw [← mul_min_of_nonneg _ _ ht, ← mul_max_of_nonneg _ _ ht,
      ← mul_min_of_nonneg _ _ ht, ← mul_max_of_nonneg _ _ ht]

/-- If `α 0 + α 1 + α 2 = 0` and `0 ≤ med3 (α 0) (α 1) (α 2)`, then either `α = 0`
or there is a unique `m : Fin 3` with `α m < 0` and `∀ j ≠ m, 0 ≤ α j`. -/
lemma zero_sum_med3_nonneg {α : Fin 3 → ℝ} (hsum : ∑ j, α j = 0)
    (hmed : 0 ≤ med3 (α 0) (α 1) (α 2)) :
    (∀ j, α j = 0) ∨ ∃ m : Fin 3, α m < 0 ∧ ∀ j ≠ m, 0 ≤ α j := by
  rw [Fin.sum_univ_three] at hsum
  unfold med3 at hmed
  by_cases h0 : 0 ≤ α 0 <;> by_cases h1 : 0 ≤ α 1 <;> by_cases h2 : 0 ≤ α 2
  · left; intro j; fin_cases j <;> dsimp <;> linarith
  · right; exact ⟨2, by linarith, fun j hj => by fin_cases j <;> simp_all⟩
  · right; exact ⟨1, by linarith, fun j hj => by fin_cases j <;> simp_all⟩
  · exfalso
    have : max (min (α 0) (α 1)) (min (max (α 0) (α 1)) (α 2)) < 0 :=
      max_lt (lt_of_le_of_lt (min_le_right _ _) (not_le.mp h1))
             (lt_of_le_of_lt (min_le_right _ _) (not_le.mp h2))
    linarith
  · right; exact ⟨0, by linarith, fun j hj => by fin_cases j <;> simp_all⟩
  · exfalso
    have : max (min (α 0) (α 1)) (min (max (α 0) (α 1)) (α 2)) < 0 :=
      max_lt (lt_of_le_of_lt (min_le_left _ _) (not_le.mp h0))
             (lt_of_le_of_lt (min_le_right _ _) (not_le.mp h2))
    linarith
  · exfalso
    have : max (min (α 0) (α 1)) (min (max (α 0) (α 1)) (α 2)) < 0 :=
      max_lt (lt_of_le_of_lt (min_le_left _ _) (not_le.mp h0))
             (lt_of_le_of_lt (min_le_left _ _) (max_lt (not_le.mp h0) (not_le.mp h1)))
    linarith
  · exfalso; linarith

/-- **No-All-Positive-Cone Lemma**: For any shattered `3^n` grid, there is NO nonzero zero-sum
barycentric kernel vector `α` (`∑ k, ∑ j, α k j • x k j = 0`) with `∀ k, 0 ≤ med3 (α k 0) (α k 1) (α k 2)`. -/
lemma no_all_nonneg_median {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {n : ℕ} {x : Fin n → Fin 3 → E}
    (hsh : ShattersGridN C n x)
    {α : Fin n → Fin 3 → ℝ}
    (hsum0 : ∀ k, ∑ j, α k j = 0)
    (hker : ∑ k, ∑ j, α k j • x k j = 0)
    (hmed : ∀ k, 0 ≤ med3 (α k 0) (α k 1) (α k 2))
    (hne : ∃ k j, α k j ≠ 0) : False := by
  have hchoice : ∀ k, ∃ m : Fin 3, α k m ≤ 0 ∧ ∀ j ≠ m, 0 ≤ α k j := by
    intro k
    rcases zero_sum_med3_nonneg (hsum0 k) (hmed k) with h0 | ⟨m, hm, ho⟩
    · exact ⟨0, by rw [h0 0], fun j _ => by rw [h0 j]⟩
    · exact ⟨m, le_of_lt hm, ho⟩
  choose mid hmid_le hmid_other using hchoice
  let S : ℝ := ∑ k, (-α k (mid k))
  have hS_pos : 0 < S := by
    rcases hne with ⟨k0, j0, hk0j0⟩
    have hneg_k0 : α k0 (mid k0) < 0 := by
      rcases zero_sum_med3_nonneg (hsum0 k0) (hmed k0) with h0 | ⟨m', hm', ho'⟩
      · exact absurd (h0 j0) hk0j0
      · by_cases hmeq : mid k0 = m'
        · rwa [hmeq]
        · have hle0 := hmid_le k0
          have hge0 := ho' (mid k0) hmeq
          have hzero : α k0 (mid k0) = 0 := le_antisymm hle0 hge0
          -- Wait: if mid k0 ≠ m', then α k0 m' < 0 contradicts hmid_other k0 m'!
          exact absurd (hmid_other k0 m' (Ne.symm hmeq)) (not_le.mpr hm')
    have hle := Finset.single_le_sum (f := fun k => -α k (mid k))
      (fun k _ => by linarith [hmid_le k]) (Finset.mem_univ k0)
    dsimp only [S]; linarith
  let idx : Finset (Fin n × Fin 3) := Finset.univ.filter (fun kj => kj.2 ≠ mid kj.1)
  let nb : (Fin n × Fin 3) → (Fin n → Fin 3) := fun kj => Function.update mid kj.1 kj.2
  have hnb_inj : Set.InjOn nb idx := by
    intro ⟨k1, j1⟩ h1 ⟨k2, j2⟩ h2 heq
    have hj1 : j1 ≠ mid k1 := (Finset.mem_filter.mp h1).2
    by_cases hk : k1 = k2
    · subst hk
      have := congrFun heq k1
      simp [nb] at this
      exact Prod.ext rfl this
    · have := congrFun heq k1
      simp [nb, Function.update_of_ne hk] at this
      exact absurd this hj1
  have hmid_not_in : mid ∉ idx.image nb := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨k, j⟩, hkj, heq⟩
    have hj : j ≠ mid k := (Finset.mem_filter.mp hkj).2
    have := congrFun heq k
    simp [nb] at this
    exact hj this
  let w_pair : (Fin n × Fin 3) → ℝ := fun kj => α kj.1 kj.2 / S
  have hsum_pair : ∑ kj ∈ idx, w_pair kj = 1 := by
    have hsplit : ∑ kj ∈ idx, α kj.1 kj.2 = S := by
      dsimp only [idx]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      dsimp only [S]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j : Fin 3 => j ≠ mid k) = Finset.univ.erase (mid k) := by
        ext j; simp
      rw [hfilt]
      have h := Finset.add_sum_erase Finset.univ (α k) (Finset.mem_univ (mid k))
      linarith [hsum0 k]
    dsimp only [w_pair]
    rw [← Finset.sum_div, hsplit, div_self (ne_of_gt hS_pos)]
  have hvec_pair : ∑ kj ∈ idx, w_pair kj • ((∑ k, x k (nb kj k)) - ∑ k, x k (mid k)) = 0 := by
    have hdiff : ∀ kj ∈ idx, (∑ k, x k (nb kj k)) - ∑ k, x k (mid k) = x kj.1 kj.2 - x kj.1 (mid kj.1) := by
      intro ⟨k0, j0⟩ _
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      dsimp only [nb]; simp only [Function.update_self]
      have hrest : ∑ k ∈ Finset.univ.erase k0, (x k (Function.update mid k0 j0 k) - x k (mid k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), sub_self]
      rw [hrest, add_zero]
    rw [Finset.sum_congr rfl fun kj hkj => by rw [hdiff kj hkj]]
    simp_rw [w_pair, div_eq_inv_mul, mul_smul]
    rw [← Finset.smul_sum]
    have htot : ∑ kj ∈ idx, α kj.1 kj.2 • (x kj.1 kj.2 - x kj.1 (mid kj.1)) = 0 := by
      dsimp only [idx]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      trans (∑ k : Fin n, ∑ j : Fin 3, α k j • x k j)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun j : Fin 3 => j ≠ mid k) = Finset.univ.erase (mid k) := by
          ext j; simp
        rw [hfilt]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have hsum_er : ∑ j ∈ Finset.univ.erase (mid k), α k j = -α k (mid k) := by
          have := Finset.add_sum_erase Finset.univ (α k) (Finset.mem_univ (mid k))
          linarith [hsum0 k]
        rw [hsum_er, neg_smul, sub_neg_eq_add, add_comm]
        exact Finset.add_sum_erase Finset.univ (fun j => α k j • x k j) (Finset.mem_univ (mid k))
      · exact hker
    rw [htot, smul_zero]
  let s : Finset (Fin n → Fin 3) := idx.image nb
  let w : (Fin n → Fin 3) → ℝ := fun q =>
    if h : ∃ kj ∈ idx, nb kj = q then w_pair (Classical.choose h) else 0
  have hw_nb : ∀ kj ∈ idx, w (nb kj) = w_pair kj := by
    intro kj hkj
    have hex : ∃ kj' ∈ idx, nb kj' = nb kj := ⟨kj, hkj, rfl⟩
    dsimp only [w]; rw [dif_pos hex]
    have hch := Classical.choose_spec hex
    rw [hnb_inj hch.1 hkj hch.2]
  have hw_nn : ∀ q ∈ s, 0 ≤ w q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨kj, hkj, rfl⟩
    rw [hw_nb kj hkj]
    exact div_nonneg (hmid_other kj.1 kj.2 (Finset.mem_filter.mp hkj).2) (le_of_lt hS_pos)
  have hw_sum : ∑ q ∈ s, w q = 1 := by
    rw [Finset.sum_image hnb_inj, Finset.sum_congr rfl hw_nb, hsum_pair]
  have heq : ∑ q ∈ s, w q • (∑ k, x k (q k)) = ∑ k, x k (mid k) := by
    rw [Finset.sum_image hnb_inj]
    rw [Finset.sum_congr rfl fun kj hkj => by rw [hw_nb kj hkj]]
    have hsub : (∑ kj ∈ idx, w_pair kj • ∑ k, x k (nb kj k)) - ∑ k, x k (mid k) = 0 := by
      have : ∑ k, x k (mid k) = (∑ kj ∈ idx, w_pair kj) • ∑ k, x k (mid k) := by
        rw [hsum_pair, one_smul]
      conv_lhs => rhs; rw [this]
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
      exact hvec_pair
    exact sub_eq_zero.mp hsub
  exact not_convex_comb_of_shattersGridN hC hsh mid hmid_not_in hw_nn hw_sum heq

/-! ### Section 2: Hyperplane Avoidance, Codimension-2 Segments, and Involution Parity -/

/-- A finite set with a fixed-point-free involution has even cardinality. -/
lemma even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ a ∈ s, f a ∈ s) (hinv : ∀ a ∈ s, f (f a) = a) (hne : ∀ a ∈ s, f a ≠ a) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
    · rw [Finset.card_empty] at hn; subst hn; exact ⟨0, rfl⟩
    · let b := f a
      have hb : b ∈ s := hmem a ha
      have hab : b ≠ a := hne a ha
      have hba : a ≠ b := hab.symm
      let s' : Finset α := (s.erase a).erase b
      have hb_er : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab, hb⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hb_er
        have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      have hs'_mem : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hx1 := (Finset.mem_erase.mp hx).2
        have hxa : x ≠ a := (Finset.mem_erase.mp hx1).1
        have hxs : x ∈ s := (Finset.mem_erase.mp hx1).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxs⟩⟩
        · intro hfx
          have : x = a := by calc x = f (f x) := (hinv x hxs).symm
            _ = f b := by rw [hfx]
            _ = a := hinv a ha
          exact hxa this
        · intro hfx
          have : x = b := by calc x = f (f x) := (hinv x hxs).symm
            _ = f a := by rw [hfx]
          exact hxb this
      have hs'_sub : s' ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have heven' : Even s'.card :=
        ih s'.card (by omega) s' hs'_mem (fun x hx => hinv x (hs'_sub hx))
          (fun x hx => hne x (hs'_sub hx)) rfl
      rcases heven' with ⟨m, hm⟩
      refine ⟨m + 1, ?_⟩
      omega

/-- Any finite collection of nonzero linear forms on a real vector space admits a vector
not in any of their kernels. -/
lemma exists_forall_linearForm_ne_zero {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (φ : ι → (E →ₗ[ℝ] ℝ)) (hφ : ∀ i ∈ s, φ i ≠ 0) :
    ∃ v : E, ∀ i ∈ s, φ i v ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s' ha ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi))
    by_cases hav : φ a v ≠ 0
    · refine ⟨v, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hav
      · exact hv i hi'
    · push Not at hav
      have ha_ne : φ a ≠ 0 := hφ a (Finset.mem_insert_self a s')
      have hex_w : ∃ w : E, φ a w ≠ 0 := by
        by_contra h; push Not at h
        exact ha_ne (LinearMap.ext fun x => h x)
      obtain ⟨w, hw⟩ := hex_w
      let bad : Finset ℝ := insert 0 (s'.image (fun i => -(φ i v) / φ i w))
      have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
      obtain ⟨t, _, ht⟩ := hinf.exists_notMem_finset bad
      refine ⟨v + t • w, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · rw [map_add, map_smul, hav, zero_add, smul_eq_mul]
        have ht0 : t ≠ 0 := fun h => ht (by rw [h]; exact Finset.mem_insert_self 0 _)
        exact mul_ne_zero ht0 hw
      · rw [map_add, map_smul, smul_eq_mul]
        intro h0
        have hvi : φ i v ≠ 0 := hv i hi'
        by_cases hwi : φ i w = 0
        · rw [hwi, mul_zero, add_zero] at h0; exact hvi h0
        · have ht_eq : t = -(φ i v) / φ i w := by
            have : t * φ i w = -(φ i v) := by linarith
            exact eq_div_of_mul_eq hwi this
          apply ht
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi', ht_eq.symm⟩)

/-- Every finite collection of affine hyperplanes in `Fin d → ℝ` misses a point in any open box
around `x₀` of radius `r > 0`. -/
lemma exists_box_not_mem_hyperplanes {d : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → ((Fin d → ℝ) →ₗ[ℝ] ℝ)) (c : ι → ℝ) (hφ : ∀ i ∈ s, φ i ≠ 0)
    (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ y : Fin d → ℝ, (∀ j, |y j - x₀ j| < r) ∧ ∀ i ∈ s, φ i y ≠ c i := by
  obtain ⟨v, hv⟩ := exists_forall_linearForm_ne_zero s φ hφ
  let M : ℝ := 1 + ∑ j : Fin d, |v j|
  have hM : 0 < M := by
    have : 0 ≤ ∑ j : Fin d, |v j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp only [M]; linarith
  let δ : ℝ := r / M
  have hδ : 0 < δ := div_pos hr hM
  -- The sequence `t_k = δ / (k + 2)` takes infinitely many distinct values in `(0, δ)`!
  let bad : Finset ℝ := s.image (fun i => (c i - φ i x₀) / φ i v)
  let seq : ℕ → ℝ := fun k => δ / ((k : ℝ) + 2)
  have hseq_inj : Function.Injective seq := by
    intro a b hab
    have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    have hmul : δ * ((b : ℝ) + 2) = δ * ((a : ℝ) + 2) := by
      have := (div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)).mp hab
      linarith
    have hab' : (a : ℝ) = (b : ℝ) := by
      have := mul_left_cancel₀ (ne_of_gt hδ) hmul
      linarith
    exact Nat.cast_injective hab'
  have hinf_range : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
  obtain ⟨t, ⟨k, rfl⟩, ht_not⟩ := hinf_range.exists_notMem_finset bad
  refine ⟨x₀ + seq k • v, ?_, ?_⟩
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul]
    have hseq_pos : 0 < seq k := div_pos hδ (by positivity)
    have hseq_lt : seq k < δ := by
      dsimp only [seq]
      have h1 : (1 : ℝ) < (k : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
      calc δ / ((k : ℝ) + 2) < δ / 1 := div_lt_div_of_pos_left hδ zero_lt_one h1
        _ = δ := div_one δ
    rw [abs_of_pos hseq_pos]
    have hvj_lt : |v j| < M := by
      have hle := Finset.single_le_sum (f := fun i : Fin d => |v i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      dsimp only [M]; linarith
    calc seq k * |v j| ≤ δ * |v j| := mul_le_mul_of_nonneg_right (le_of_lt hseq_lt) (abs_nonneg _)
      _ < δ * M := mul_lt_mul_of_pos_left hvj_lt hδ
      _ = r := div_mul_cancel₀ r (ne_of_gt hM)
  · intro i hi hEq
    rw [map_add, map_smul, smul_eq_mul] at hEq
    have hseq_eq : seq k = (c i - φ i x₀) / φ i v := by
      have : seq k * φ i v = c i - φ i x₀ := by linarith
      exact eq_div_of_mul_eq (hv i hi) this
    exact ht_not (Finset.mem_image.mpr ⟨i, hi, hseq_eq.symm⟩)

/-- Every proper submodule of `Fin d → ℝ` is contained in the kernel of a nonzero linear form. -/
lemma exists_functional_vanishing_on_proper {d : ℕ} (S : Submodule ℝ (Fin d → ℝ))
    (hS : Module.finrank ℝ S < d) :
    ∃ φ : (Fin d → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ x ∈ S, φ x = 0 := by
  obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
  have hT_ne : T ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcompl
    have hStop : S = ⊤ := by simpa using hcompl.sup_eq_top
    have hrank := finrank_top ℝ (Fin d → ℝ)
    rw [← hStop] at hrank
    have hd : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
    omega
  obtain ⟨t0, ht0_mem, ht0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
  have hex_j : ∃ j : Fin d, t0 j ≠ 0 := by
    by_contra h; push Not at h; exact ht0_ne (funext h)
  obtain ⟨j0, hj0⟩ := hex_j
  let projT : (Fin d → ℝ) →ₗ[ℝ] T := Submodule.projectionOnto T S hcompl.symm
  let eval_j0 : T →ₗ[ℝ] ℝ := (LinearMap.proj j0).comp T.subtype
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := eval_j0.comp projT
  refine ⟨φ, ?_, ?_⟩
  · intro h0
    have hval : φ t0 = 0 := by rw [h0]; rfl
    have hpt : projT t0 = ⟨t0, ht0_mem⟩ :=
      Submodule.projectionOnto_apply_left hcompl.symm ⟨t0, ht0_mem⟩
    have hcalc : φ t0 = t0 j0 := by
      dsimp only [φ, eval_j0]
      simp [hpt]
    rw [hcalc] at hval
    exact hj0 hval
  · intro x hx
    have hpx : projT x = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨x, hx⟩
    dsimp only [φ]; simp [hpx]

/-- Any finite collection of proper affine subspaces `{y | y - p i ∈ S i}` misses a point in any
open box around `x₀` of radius `r > 0`. -/
lemma exists_box_not_mem_proper_affine {d : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → (Fin d → ℝ)) (S : ι → Submodule ℝ (Fin d → ℝ))
    (hS : ∀ i ∈ s, Module.finrank ℝ (S i) < d)
    (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ y : Fin d → ℝ, (∀ j, |y j - x₀ j| < r) ∧ ∀ i ∈ s, y - p i ∉ S i := by
  have hch : ∀ i : ι, ∃ φ : (Fin d → ℝ) →ₗ[ℝ] ℝ, (i ∈ s → φ ≠ 0 ∧ ∀ x ∈ S i, φ x = 0) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨φ, hne, hvan⟩ := exists_functional_vanishing_on_proper (S i) (hS i hi)
      exact ⟨φ, fun _ => ⟨hne, hvan⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose φ hφ using hch
  obtain ⟨y, hbox, hy⟩ := exists_box_not_mem_hyperplanes s φ (fun i => φ i (p i))
    (fun i hi => (hφ i hi).1) x₀ hr
  refine ⟨y, hbox, fun i hi hmem => ?_⟩
  have h0 : φ i (y - p i) = 0 := (hφ i hi).2 (y - p i) hmem
  rw [map_sub, sub_eq_zero] at h0
  exact hy i hi h0

/-- Given `y₀, y₁` avoiding finitely many codimension-2 affine subspaces `bad2`, there exists `z`
avoiding finitely many proper affine subspaces `bad1` such that `z ≠ y₀`, `z ≠ y₁`, and the
entire affine lines through `(y₀, z)` and `(z, y₁)` avoid every subspace in `bad2`. -/
lemma exists_generic_midpoint {d : ℕ} (hd : 2 ≤ d)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (p₁ : ι₁ → (Fin d → ℝ)) (S₁ : ι₁ → Submodule ℝ (Fin d → ℝ))
    (hS₁ : ∀ i ∈ s₁, Module.finrank ℝ (S₁ i) < d)
    (s₂ : Finset ι₂) (p₂ : ι₂ → (Fin d → ℝ)) (S₂ : ι₂ → Submodule ℝ (Fin d → ℝ))
    (hS₂ : ∀ j ∈ s₂, Module.finrank ℝ (S₂ j) + 2 ≤ d)
    {y₀ y₁ : Fin d → ℝ}
    (hy₀ : ∀ j ∈ s₂, y₀ - p₂ j ∉ S₂ j) (hy₁ : ∀ j ∈ s₂, y₁ - p₂ j ∉ S₂ j) :
    ∃ z : Fin d → ℝ, z ≠ y₀ ∧ z ≠ y₁ ∧
      (∀ i ∈ s₁, z - p₁ i ∉ S₁ i) ∧
      (∀ j ∈ s₂, ∀ t : ℝ, ((1 - t) • y₀ + t • z) - p₂ j ∉ S₂ j) ∧
      (∀ j ∈ s₂, ∀ t : ℝ, ((1 - t) • z + t • y₁) - p₂ j ∉ S₂ j) := by
  -- Build combined finite index type: ι₁ ⊕ ι₂ ⊕ ι₂ ⊕ Bool
  let idx : Finset (ι₁ ⊕ ι₂ ⊕ ι₂ ⊕ Bool) :=
    (s₁.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    (s₂.map ⟨fun j => Sum.inr (Sum.inl j), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩) ∪
    (s₂.map ⟨fun j => Sum.inr (Sum.inr (Sum.inl j)),
      fun _ _ h => Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))⟩) ∪
    ({Sum.inr (Sum.inr (Sum.inr false)), Sum.inr (Sum.inr (Sum.inr true))} : Finset _)
  let P : (ι₁ ⊕ ι₂ ⊕ ι₂ ⊕ Bool) → (Fin d → ℝ) := fun x =>
    match x with
    | Sum.inl i => p₁ i
    | Sum.inr (Sum.inl j) => p₂ j
    | Sum.inr (Sum.inr (Sum.inl j)) => p₂ j
    | Sum.inr (Sum.inr (Sum.inr false)) => y₀
    | Sum.inr (Sum.inr (Sum.inr true)) => y₁
  let Q : (ι₁ ⊕ ι₂ ⊕ ι₂ ⊕ Bool) → Submodule ℝ (Fin d → ℝ) := fun x =>
    match x with
    | Sum.inl i => S₁ i
    | Sum.inr (Sum.inl j) => S₂ j ⊔ Submodule.span ℝ {y₀ - p₂ j}
    | Sum.inr (Sum.inr (Sum.inl j)) => S₂ j ⊔ Submodule.span ℝ {y₁ - p₂ j}
    | Sum.inr (Sum.inr (Sum.inr _)) => ⊥
  have hQ_dim : ∀ x ∈ idx, Module.finrank ℝ (Q x) < d := by
    intro x hx
    simp only [idx, Finset.mem_union, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
      Function.Embedding.coeFn_mk] at hx
    rcases hx with (((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | (rfl | rfl))
    · exact hS₁ i hi
    · change Module.finrank ℝ ↥(S₂ j ⊔ Submodule.span ℝ {y₀ - p₂ j}) < d
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S₂ j) (Submodule.span ℝ {y₀ - p₂ j})
      have h2 : Module.finrank ℝ ↥(Submodule.span ℝ ({y₀ - p₂ j} : Set (Fin d → ℝ))) ≤ 1 :=
        (finrank_span_le_card (R := ℝ) ({y₀ - p₂ j} : Set (Fin d → ℝ))).trans (by simp)
      have h3 := hS₂ j hj
      omega
    · change Module.finrank ℝ ↥(S₂ j ⊔ Submodule.span ℝ {y₁ - p₂ j}) < d
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S₂ j) (Submodule.span ℝ {y₁ - p₂ j})
      have h2 : Module.finrank ℝ ↥(Submodule.span ℝ ({y₁ - p₂ j} : Set (Fin d → ℝ))) ≤ 1 :=
        (finrank_span_le_card (R := ℝ) ({y₁ - p₂ j} : Set (Fin d → ℝ))).trans (by simp)
      have h3 := hS₂ j hj
      omega
    · dsimp only [Q]; simp; omega
    · dsimp only [Q]; simp; omega
  obtain ⟨z, _, hz⟩ := exists_box_not_mem_proper_affine idx P Q hQ_dim 0 zero_lt_one
  have hz_y0 : z ≠ y₀ := by
    intro h
    have hmem : Sum.inr (Sum.inr (Sum.inr false)) ∈ idx := by simp [idx]
    exact hz _ hmem (by simp [P, Q, h])
  have hz_y1 : z ≠ y₁ := by
    intro h
    have hmem : Sum.inr (Sum.inr (Sum.inr true)) ∈ idx := by simp [idx]
    exact hz _ hmem (by simp [P, Q, h])
  refine ⟨z, hz_y0, hz_y1, ?_, ?_, ?_⟩
  · intro i hi
    have hmem : Sum.inl i ∈ idx := by
      simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      left; left; left; exact ⟨i, hi, rfl⟩
    exact hz _ hmem
  · intro j hj t hhit
    by_cases ht : t = 0
    · rw [ht, sub_zero, one_smul, zero_smul, add_zero] at hhit
      exact hy₀ j hj hhit
    · have hmem : Sum.inr (Sum.inl j) ∈ idx := by
        simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        left; left; right; exact ⟨j, hj, rfl⟩
      apply hz _ hmem
      dsimp only [P, Q]
      have hEq : z - p₂ j = t⁻¹ • ((((1 - t) • y₀ + t • z) - p₂ j) - (1 - t) • (y₀ - p₂ j)) := by
        have h1 : (((1 - t) • y₀ + t • z) - p₂ j) - (1 - t) • (y₀ - p₂ j) = t • (z - p₂ j) := by
          module
        rw [h1, inv_smul_smul₀ ht]
      rw [hEq]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact Submodule.mem_sup_left hhit
      · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · intro j hj t hhit
    by_cases ht : t = 1
    · rw [ht, sub_self, zero_smul, one_smul, zero_add] at hhit
      exact hy₁ j hj hhit
    · have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      have hmem : Sum.inr (Sum.inr (Sum.inl j)) ∈ idx := by
        simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        left; right; exact ⟨j, hj, rfl⟩
      apply hz _ hmem
      dsimp only [P, Q]
      have hEq : z - p₂ j = (1 - t)⁻¹ • ((((1 - t) • z + t • y₁) - p₂ j) - t • (y₁ - p₂ j)) := by
        have h1 : (((1 - t) • z + t • y₁) - p₂ j) - t • (y₁ - p₂ j) = (1 - t) • (z - p₂ j) := by
          module
        rw [h1, inv_smul_smul₀ h1t]
      rw [hEq]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact Submodule.mem_sup_left hhit
      · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

/-! ### Section 3: Purely Linear-Algebraic Mod-2 Degree Engine (`PAMap`) -/

/-- A continuous coercive piecewise-affine map `F : (Fin d → ℝ) → (Fin d → ℝ)` on a finite
arrangement of `N` pairwise-distinct affine hyperplanes `{x | a i x + c i = 0}`. -/
structure PAMap (d N : ℕ) where
  a : Fin N → ((Fin d → ℝ) →ₗ[ℝ] ℝ)
  c : Fin N → ℝ
  a_ne : ∀ i, a i ≠ 0
  hyp_distinct : ∀ i j, i ≠ j → {x : Fin d → ℝ | a i x + c i = 0} ≠ {x | a j x + c j = 0}
  toFun : (Fin d → ℝ) → (Fin d → ℝ)
  continuous_toFun : Continuous toFun
  coercive : ∃ C > 0, ∃ K : ℝ, ∀ x, C * ‖x‖ - K ≤ ‖toFun x‖
  lin : (Fin N → Bool) → ((Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
  const : (Fin N → Bool) → (Fin d → ℝ)
  eq_on_region : ∀ σ x, (∀ i, if σ i then 0 ≤ a i x + c i else a i x + c i ≤ 0) →
    toFun x = lin σ x + const σ

namespace PAMap

variable {d N : ℕ}

/-- Signed affine functional defining the `i`-th hyperplane. -/
def evalH (F : PAMap d N) (i : Fin N) (x : Fin d → ℝ) : ℝ := F.a i x + F.c i

/-- Closed sign-chamber for `σ : Fin N → Bool`. -/
def closedReg (F : PAMap d N) (σ : Fin N → Bool) : Set (Fin d → ℝ) :=
  {x | ∀ i, if σ i then 0 ≤ F.evalH i x else F.evalH i x ≤ 0}

/-- Open sign-chamber for `σ : Fin N → Bool`. -/
def openReg (F : PAMap d N) (σ : Fin N → Bool) : Set (Fin d → ℝ) :=
  {x | ∀ i, if σ i then 0 < F.evalH i x else F.evalH i x < 0}

lemma openReg_subset_closedReg (F : PAMap d N) (σ : Fin N → Bool) :
    F.openReg σ ⊆ F.closedReg σ := by
  intro x hx i
  have hi := hx i
  cases h : σ i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> exact le_of_lt hi

lemma mem_closedReg_sign (F : PAMap d N) (x : Fin d → ℝ) :
    x ∈ F.closedReg (fun i => decide (0 ≤ F.evalH i x)) := by
  intro i
  by_cases h : 0 ≤ F.evalH i x
  · simp [h]
  · simp [h]; linarith

lemma mem_openReg_unique (F : PAMap d N) {x : Fin d → ℝ} {σ τ : Fin N → Bool}
    (hσ : x ∈ F.openReg σ) (hτ : x ∈ F.closedReg τ) : σ = τ := by
  ext i
  have h1 := hσ i
  have h2 := hτ i
  cases hs : σ i <;> cases ht : τ i <;>
    simp only [hs, ht, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> linarith

/-- Every hyperplane `{x | evalH i x = 0}` is nonempty (since `a i ≠ 0`). -/
lemma exists_mem_hyp (F : PAMap d N) (i : Fin N) : ∃ x : Fin d → ℝ, F.evalH i x = 0 := by
  have hex : ∃ v : Fin d → ℝ, F.a i v ≠ 0 := by
    by_contra h; push Not at h; exact F.a_ne i (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hex
  refine ⟨(-(F.c i) / F.a i v) • v, ?_⟩
  simp only [evalH, map_smul, smul_eq_mul]
  rw [div_mul_cancel₀ _ hv]; ring

/-- Kernel of `F.a i` has dimension `d - 1`. -/
lemma finrank_ker_a (F : PAMap d N) (i : Fin N) :
    Module.finrank ℝ (LinearMap.ker (F.a i)) + 1 = d := by
  have hrange : Module.finrank ℝ (LinearMap.range (F.a i)) = 1 := by
    have hle : Module.finrank ℝ (LinearMap.range (F.a i)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (F.a i))
    have hne : LinearMap.range (F.a i) ≠ ⊥ := by
      intro hbot
      apply F.a_ne i
      apply LinearMap.ext; intro x
      have : F.a i x ∈ LinearMap.range (F.a i) := ⟨x, rfl⟩
      rw [hbot] at this
      exact this
    have hpos : 0 < Module.finrank ℝ (LinearMap.range (F.a i)) := by
      obtain ⟨b, hb_mem, hb_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨b, hb_mem⟩, fun h => hb_ne (congrArg Subtype.val h)⟩
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker (F.a i)
  have hd : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  omega

/-- For distinct hyperplanes `i ≠ j` that intersect, `ker (a i) ⊓ ker (a j)` has finrank `≤ d - 2`. -/
lemma finrank_ker_a_inf_le (F : PAMap d N) {i j : Fin N} (hij : i ≠ j)
    {x₀ : Fin d → ℝ} (hi : F.evalH i x₀ = 0) (hj : F.evalH j x₀ = 0) :
    Module.finrank ℝ ↥(LinearMap.ker (F.a i) ⊓ LinearMap.ker (F.a j)) + 2 ≤ d := by
  have hki := F.finrank_ker_a i
  have hkj := F.finrank_ker_a j
  have hne : LinearMap.ker (F.a i) ≠ LinearMap.ker (F.a j) := by
    intro hEq
    apply F.hyp_distinct i j hij
    ext x
    simp only [Set.mem_ofPred_eq]
    have h1 : F.a i x + F.c i = 0 ↔ x - x₀ ∈ LinearMap.ker (F.a i) := by
      simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]
      have hi' : F.a i x₀ = -F.c i := by dsimp only [evalH] at hi; linarith
      rw [hi']; constructor <;> intro h <;> linarith
    have h2 : F.a j x + F.c j = 0 ↔ x - x₀ ∈ LinearMap.ker (F.a j) := by
      simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]
      have hj' : F.a j x₀ = -F.c j := by dsimp only [evalH] at hj; linarith
      rw [hj']; constructor <;> intro h <;> linarith
    rw [h1, h2, hEq]
  have hsup_gt : Module.finrank ℝ (LinearMap.ker (F.a i)) <
      Module.finrank ℝ ↥(LinearMap.ker (F.a i) ⊔ LinearMap.ker (F.a j)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne le_sup_left ?_
    intro hEq
    have hle : LinearMap.ker (F.a j) ≤ LinearMap.ker (F.a i) :=
      le_sup_right.trans (le_of_eq hEq.symm)
    have heq' : LinearMap.ker (F.a j) = LinearMap.ker (F.a i) :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    exact hne heq'.symm
  have hsup_le : Module.finrank ℝ ↥(LinearMap.ker (F.a i) ⊔ LinearMap.ker (F.a j)) ≤ d := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.ker (F.a i) ⊔ LinearMap.ker (F.a j))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (F.a i)) (LinearMap.ker (F.a j))
  omega

/-- A target `y : Fin d → ℝ` is a regular value of `F` if it misses all degenerate affine images
and all affine images of hyperplanes. -/
def IsRegular (F : PAMap d N) (y : Fin d → ℝ) : Prop :=
  (∀ σ, ¬ Function.Bijective (F.lin σ) → ∀ x, F.lin σ x + F.const σ ≠ y) ∧
  (∀ σ i x, F.evalH i x = 0 → F.lin σ x + F.const σ ≠ y)

/-- Mod-2 preimage count of `F` at a regular value `y`: number of chambers containing a preimage. -/
noncomputable def countChambers (F : PAMap d N) (y : Fin d → ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin N → Bool)).filter (fun σ => ∃ x ∈ F.openReg σ, F.toFun x = y)).card

/-- At a regular value `y`, `F.toFun ⁻¹' {y}` is in bijection with the active chambers. -/
lemma card_preimage_eq_countChambers (F : PAMap d N) {y : Fin d → ℝ} (hy : F.IsRegular y) :
    ∃ (S : Finset (Fin d → ℝ)), (∀ x, x ∈ S ↔ F.toFun x = y) ∧ S.card = F.countChambers y := by
  let act : Finset (Fin N → Bool) :=
    Finset.univ.filter (fun σ => ∃ x ∈ F.openReg σ, F.toFun x = y)
  have hex : ∀ σ, ∃ x : Fin d → ℝ, σ ∈ act → x ∈ F.openReg σ ∧ F.toFun x = y := by
    intro σ
    by_cases h : σ ∈ act
    · obtain ⟨x, hx1, hx2⟩ := (Finset.mem_filter.mp h).2
      exact ⟨x, fun _ => ⟨hx1, hx2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose sol hsol using hex
  have hsol_inj : Set.InjOn sol act := by
    intro σ₁ h₁ σ₂ h₂ hEq
    have hs1 := (hsol σ₁ h₁).1
    have hs2 := (hsol σ₂ h₂).1
    rw [hEq] at hs1
    exact F.mem_openReg_unique hs1 (F.openReg_subset_closedReg σ₂ hs2)
  refine ⟨act.image sol, ?_, Finset.card_image_of_injOn hsol_inj⟩
  intro x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨σ, hσ, rfl⟩
    exact (hsol σ hσ).2
  · intro hFx
    let σ : Fin N → Bool := fun i => decide (0 ≤ F.evalH i x)
    have hcl : x ∈ F.closedReg σ := F.mem_closedReg_sign x
    have hlin : F.lin σ x + F.const σ = y := by
      rw [← F.eq_on_region σ x hcl]; exact hFx
    have hopen : x ∈ F.openReg σ := by
      intro i
      have hne : F.evalH i x ≠ 0 := fun h0 => hy.2 σ i x h0 hlin
      have hi := hcl i
      cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      · exact lt_of_le_of_ne hi hne
      · exact lt_of_le_of_ne hi (Ne.symm hne)
    have hσ_act : σ ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ⟨x, hopen, hFx⟩⟩
    have hbij : Function.Bijective (F.lin σ) := by
      by_contra hnb
      exact hy.1 σ hnb x hlin
    have hsol_eq : sol σ = x := by
      have hs := hsol σ hσ_act
      have hlin2 : F.lin σ (sol σ) + F.const σ = y := by
        rw [← F.eq_on_region σ (sol σ) (F.openReg_subset_closedReg σ hs.1)]; exact hs.2
      have hsub : F.lin σ (sol σ) = F.lin σ x := by
        have := hlin2.trans hlin.symm
        exact add_right_cancel this
      exact hbij.1 hsub
    exact Finset.mem_image.mpr ⟨σ, hσ_act, hsol_eq⟩

/-- Regular values are dense: every open box contains a regular value of `F` (when `1 ≤ d`). -/
lemma exists_regular_in_box (F : PAMap d N) (_hd : 1 ≤ d) (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ y : Fin d → ℝ, (∀ j, |y j - x₀ j| < r) ∧ F.IsRegular y := by
  -- Build finite list of proper affine subspaces covering all non-regular values!
  have hxh : ∀ i : Fin N, ∃ x : Fin d → ℝ, F.evalH i x = 0 := F.exists_mem_hyp
  choose xh hxh_spec using hxh
  let s1 : Finset (Fin N → Bool) := Finset.univ.filter (fun σ => ¬ Function.Bijective (F.lin σ))
  let s2 : Finset ((Fin N → Bool) × Fin N) := Finset.univ
  let idx : Finset ((Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)) :=
    (s1.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ (s2.map ⟨Sum.inr, Sum.inr_injective⟩)
  let P : ((Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)) → (Fin d → ℝ) := fun u =>
    match u with
    | Sum.inl σ => F.const σ
    | Sum.inr (σ, i) => F.lin σ (xh i) + F.const σ
  let S : ((Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)) → Submodule ℝ (Fin d → ℝ) := fun u =>
    match u with
    | Sum.inl σ => LinearMap.range (F.lin σ)
    | Sum.inr (σ, i) => (LinearMap.ker (F.a i)).map (F.lin σ)
  have hS_dim : ∀ u ∈ idx, Module.finrank ℝ (S u) < d := by
    intro u hu
    simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hu
    rcases hu with ⟨σ, hσ, rfl⟩ | ⟨⟨σ, i⟩, _, rfl⟩
    · change Module.finrank ℝ (LinearMap.range (F.lin σ)) < d
      have hnb : ¬ Function.Bijective (F.lin σ) := (Finset.mem_filter.mp hσ).2
      have hnsurj : ¬ Function.Surjective (F.lin σ) := fun hsurj =>
        hnb ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
      have hne_top : LinearMap.range (F.lin σ) ≠ ⊤ := fun htop =>
        hnsurj (LinearMap.range_eq_top.mp htop)
      have hlt : Module.finrank ℝ (LinearMap.range (F.lin σ)) < Module.finrank ℝ (Fin d → ℝ) := by
        have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
        rwa [finrank_top] at this
      rwa [Module.finrank_fin_fun] at hlt
    · change Module.finrank ℝ ((LinearMap.ker (F.a i)).map (F.lin σ)) < d
      have hle := Submodule.finrank_map_le (F.lin σ) (LinearMap.ker (F.a i))
      have hk := F.finrank_ker_a i
      omega
  obtain ⟨y, hbox, hy⟩ := exists_box_not_mem_proper_affine idx P S hS_dim x₀ hr
  refine ⟨y, hbox, ?_, ?_⟩
  · intro σ hnb x hEq
    have hmem : Sum.inl σ ∈ idx := by
      simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      left; exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hnb⟩, rfl⟩
    apply hy _ hmem
    change y - F.const σ ∈ LinearMap.range (F.lin σ)
    exact ⟨x, by rw [← hEq]; abel⟩
  · intro σ i x hx0 hEq
    have hmem : Sum.inr (σ, i) ∈ idx := by
      simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      right; exact ⟨(σ, i), Finset.mem_univ _, rfl⟩
    apply hy _ hmem
    change y - (F.lin σ (xh i) + F.const σ) ∈ (LinearMap.ker (F.a i)).map (F.lin σ)
    refine Submodule.mem_map.mpr ⟨x - xh i, ?_, ?_⟩
    · simp only [LinearMap.mem_ker, map_sub]
      dsimp only [evalH] at hx0
      have hspec := hxh_spec i; dsimp only [evalH] at hspec
      linarith
    · rw [map_sub, ← hEq]; abel

/-- 1D closed bounded interval endpoint parity helper:
If `S ⊆ ℝ` is compact, convex, nonempty, and bounded by linear inequalities where every
boundary point is strict on the interior and `S` is not a singleton, then the set of
"boundary" points of `S` is exactly `{s_min, s_max}` (cardinality 2). -/
lemma compact_convex_endpoints {S : Set ℝ} {P : ℝ → Prop}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_bdd : ∃ R : ℝ, ∀ s ∈ S, |s| ≤ R)
    (h_not_single : ∀ s ∈ S, ∃ s' ∈ S, s' ≠ s)
    (h_int : ∀ s1 s2 s, s1 ∈ S → s2 ∈ S → s1 < s → s < s2 → ¬ P s)
    (h_end_min : ∀ s1 ∈ S, (∀ s ∈ S, s1 ≤ s) → P s1)
    (h_end_max : ∀ s2 ∈ S, (∀ s ∈ S, s ≤ s2) → P s2) :
    ∃ s1 s2 : ℝ, s1 < s2 ∧ {s ∈ S | P s} = {s1, s2} := by
  rcases hS_bdd with ⟨R, hR⟩
  have hsub : S ⊆ Set.Icc (-R) R := fun s hs => abs_le.mp (hR s hs)
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hsub
  obtain ⟨s1, hs1S, hs1Min⟩ := hcomp.exists_isMinOn hS_ne continuousOn_id
  obtain ⟨s2, hs2S, hs2Max⟩ := hcomp.exists_isMaxOn hS_ne continuousOn_id
  have h12_le : s1 ≤ s2 := hs1Min hs2S
  have h12_lt : s1 < s2 := by
    refine lt_of_le_of_ne h12_le ?_
    intro hEq
    obtain ⟨s', hs'S, hs'ne⟩ := h_not_single s1 hs1S
    have h1 : s1 ≤ s' := hs1Min hs'S
    have h2 : s' ≤ s2 := hs2Max hs'S
    exact hs'ne (by linarith)
  refine ⟨s1, s2, h12_lt, ?_⟩
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsS, hPs⟩
    have h1 : s1 ≤ s := hs1Min hsS
    have h2 : s ≤ s2 := hs2Max hsS
    by_cases hsa : s = s1
    · exact Or.inl hsa
    · by_cases hsb : s = s2
      · exact Or.inr hsb
      · exfalso
        exact h_int s1 s2 s hs1S hs2S (lt_of_le_of_ne h1 (Ne.symm hsa)) (lt_of_le_of_ne h2 hsb) hPs
  · rintro (h | h)
    · rw [h]; exact ⟨hs1S, h_end_min s1 hs1S (fun s hs => hs1Min hs)⟩
    · rw [h]; exact ⟨hs2S, h_end_max s2 hs2S (fun s hs => hs2Max hs)⟩

/-- **Generic-Segment Parity Theorem**: Along any segment `[y₀, y₁]` (`y₀ ≠ y₁`) between two
regular values of `F` (`d ≥ 2`) that avoids all codimension-2 bad images of `F`,
the mod-2 chamber counts at `y₀` and `y₁` have the same parity. -/
lemma countChambers_parity_along_segment (F : PAMap d N) (_hd : 2 ≤ d)
    {y₀ y₁ : Fin d → ℝ} (hy_ne : y₀ ≠ y₁) (hy₀ : F.IsRegular y₀) (hy₁ : F.IsRegular y₁)
    (h_no_ij : ∀ (σ : Fin N → Bool) (i j : Fin N), i ≠ j →
      ∀ (x : Fin d → ℝ) (t : ℝ), F.evalH i x = 0 → F.evalH j x = 0 →
        F.lin σ x + F.const σ ≠ (1 - t) • y₀ + t • y₁)
    (h_no_low_rank : ∀ (σ : Fin N → Bool), Module.finrank ℝ (LinearMap.range (F.lin σ)) + 2 ≤ d →
      ∀ (x : Fin d → ℝ) (t : ℝ), F.lin σ x + F.const σ ≠ (1 - t) • y₀ + t • y₁)
    (h_no_low_hyp : ∀ (σ : Fin N → Bool) (i : Fin N),
      Module.finrank ℝ ((LinearMap.ker (F.a i)).map (F.lin σ)) + 2 ≤ d →
      ∀ (x : Fin d → ℝ) (t : ℝ), F.evalH i x = 0 →
        F.lin σ x + F.const σ ≠ (1 - t) • y₀ + t • y₁) :
    F.countChambers y₀ % 2 = F.countChambers y₁ % 2 := by
  let seg : Set (Fin d → ℝ) := {y | ∃ t ∈ Set.Icc (0 : ℝ) 1, y = (1 - t) • y₀ + t • y₁}
  let I : (Fin N → Bool) → Set (Fin d → ℝ) := fun σ => {x ∈ F.closedReg σ | F.toFun x ∈ seg}
  let IsEnd : (Fin N → Bool) → (Fin d → ℝ) → Prop := fun σ x =>
    x ∈ I σ ∧ (F.toFun x = y₀ ∨ F.toFun x = y₁ ∨ ∃ i : Fin N, F.evalH i x = 0)
  -- Helper: any affine form `g(s) = α * s + β` nonneg on `[a, b]` with `g(s₀) = 0` at `a < s₀ < b` has `α = 0`!
  have hlin_zero_of_int : ∀ (α β a b s : ℝ), a < s → s < b →
      0 ≤ α * a + β → 0 ≤ α * b + β → α * s + β = 0 → α = 0 := by
    intro α β a b s has hsb ha hb hs
    have h1 : α * (a - s) ≥ 0 := by linarith
    have h2 : α * (b - s) ≥ 0 := by linarith
    have hneg : a - s < 0 := by linarith
    have hpos : 0 < b - s := by linarith
    have hα_le : α ≤ 0 := by nlinarith
    have hα_ge : 0 ≤ α := by nlinarith
    linarith
  -- Step 1: For every chamber σ, the set `{x | IsEnd σ x}` is either empty or has exactly 2 elements!
  have hchamber_02 : ∀ σ : Fin N → Bool,
      ({x | IsEnd σ x} = ∅) ∨ ∃ p q : Fin d → ℝ, p ≠ q ∧ {x | IsEnd σ x} = {p, q} := by
    intro σ
    by_cases hne : (I σ).Nonempty
    · right
      by_cases hbij : Function.Bijective (F.lin σ)
      · -- Case 1: `F.lin σ` is bijective! Parameterize the segment by `t ∈ [0, 1]`.
        let eL : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofBijective (F.lin σ) hbij
        let p₀ : Fin d → ℝ := eL.symm (y₀ - F.const σ)
        let v : Fin d → ℝ := eL.symm (y₁ - y₀)
        have hv_ne : v ≠ 0 := by
          intro hv0
          have : y₁ - y₀ = 0 := by
            have := congrArg eL hv0
            simpa [v] using this
          exact hy_ne (sub_eq_zero.mp this).symm
        have hline_eval : ∀ t : ℝ, F.lin σ (p₀ + t • v) + F.const σ = (1 - t) • y₀ + t • y₁ := by
          intro t
          change eL (p₀ + t • v) + F.const σ = _
          rw [map_add, map_smul, eL.apply_symm_apply, eL.apply_symm_apply]
          module
        have hline_inj : Function.Injective (fun t : ℝ => p₀ + t • v) := by
          intro t1 t2 hEq
          have hsub : (t1 - t2) • v = 0 := by
            have : t1 • v = t2 • v := add_left_cancel hEq
            rw [sub_smul, this, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
        have hI_char : ∀ x, x ∈ I σ ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1,
            p₀ + t • v ∈ F.closedReg σ ∧ x = p₀ + t • v := by
          intro x
          constructor
          · rintro ⟨hcl, t, ht, hFx⟩
            have hlin_x : F.lin σ x + F.const σ = (1 - t) • y₀ + t • y₁ := by
              rw [← F.eq_on_region σ x hcl]; exact hFx
            have hx_eq : x = p₀ + t • v := by
              apply hbij.1
              have h1 := hline_eval t
              exact add_right_cancel (hlin_x.trans h1.symm)
            exact ⟨t, ht, hx_eq ▸ hcl, hx_eq⟩
          · rintro ⟨t, ht, hcl, rfl⟩
            refine ⟨hcl, t, ht, ?_⟩
            rw [F.eq_on_region σ _ hcl, hline_eval t]
        let S : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ p₀ + t • v ∈ F.closedReg σ}
        have hS_ne : S.Nonempty := by
          rcases hne with ⟨x, hx⟩
          rcases (hI_char x).mp hx with ⟨t, ht, hcl, _⟩
          exact ⟨t, ht, hcl⟩
        have hS_closed : IsClosed S := by
          have h1 : IsClosed (Set.Icc (0 : ℝ) 1) := isClosed_Icc
          have h2 : IsClosed {t : ℝ | p₀ + t • v ∈ F.closedReg σ} := by
            have : {t : ℝ | p₀ + t • v ∈ F.closedReg σ} =
                ⋂ i : Fin N, {t : ℝ | if σ i then 0 ≤ F.evalH i (p₀ + t • v) else F.evalH i (p₀ + t • v) ≤ 0} := by
              ext t; simp [closedReg]
            rw [this]
            refine isClosed_iInter fun i => ?_
            have hcont : Continuous (fun t : ℝ => F.evalH i (p₀ + t • v)) := by
              simp only [evalH, map_add, map_smul, smul_eq_mul]
              fun_prop
            cases hs : σ i <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact isClosed_le hcont continuous_const
            · exact isClosed_le continuous_const hcont
          exact h1.inter h2
        have hS_bdd : ∃ R : ℝ, ∀ t ∈ S, |t| ≤ R :=
          ⟨1, fun t ht => abs_le.mpr ⟨by linarith [ht.1.1], ht.1.2⟩⟩
        -- Key transversality: `F.a i v ≠ 0` whenever `F.evalH i (p₀ + t • v) = 0`!
        have htrans : ∀ (i : Fin N) (t : ℝ), F.evalH i (p₀ + t • v) = 0 → F.a i v ≠ 0 := by
          intro i t h0 hav0
          have hp0_zero : F.evalH i p₀ = 0 := by
            simp only [evalH, map_add, map_smul, smul_eq_mul, hav0, mul_zero, add_zero] at h0
            exact h0
          have hlin0 : F.lin σ p₀ + F.const σ = y₀ := by
            simpa using hline_eval 0
          exact hy₀.2 σ i p₀ hp0_zero hlin0
        -- Open neighborhood around a point with `∀ j ∈ s, evalH j ≠ 0`:
        have hnot_single : ∀ t ∈ S, ∃ t' ∈ S, t' ≠ t := by
          intro t ht
          by_cases hopen : p₀ + t • v ∈ F.openReg σ
          · -- Strictly inside openReg σ: can move either right (if t < 1) or left (if t > 0)!
            let dir : ℝ := if t < 1 then 1 else -1
            have hdir_in : ∃ δ > 0, t + δ * dir ∈ Set.Icc (0 : ℝ) 1 := by
              by_cases ht1 : t < 1
              · exact ⟨(1 - t) / 2, by linarith, by dsimp only [dir]; rw [if_pos ht1]; constructor <;> linarith [ht.1.1]⟩
              · push Not at ht1
                exact ⟨1 / 2, by norm_num, by dsimp only [dir]; rw [if_neg (not_lt.mpr ht1)]; constructor <;> linarith [ht.1.2]⟩
            obtain ⟨δ0, hδ0, hδ0_in⟩ := hdir_in
            -- Pick ε ∈ (0, δ0] small enough that all `evalH i (p₀ + (t + ε*dir) • v)` keep strict sign!
            have hex_eps : ∀ i : Fin N, ∃ ε > 0, ∀ s, |s| < ε →
                (if σ i then 0 < F.evalH i (p₀ + (t + s) • v) else F.evalH i (p₀ + (t + s) • v) < 0) := by
              intro i
              have hi := hopen i
              let val := F.evalH i (p₀ + t • v)
              let slope := F.a i v
              have hval_ne : val ≠ 0 := by
                cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi <;> linarith
              refine ⟨|val| / (|slope| + 1), div_pos (abs_pos.mpr hval_ne) (by positivity), fun s hs_lt => ?_⟩
              have hdiff : F.evalH i (p₀ + (t + s) • v) = val + s * slope := by
                simp only [val, slope, evalH, add_smul, map_add, map_smul, smul_eq_mul]; ring
              rw [hdiff]
              have hsm : |s * slope| < |val| := by
                rw [abs_mul]
                have h1 : |s| * |slope| ≤ |s| * (|slope| + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
                have h2 : |s| * (|slope| + 1) < |val| :=
                  (lt_div_iff₀ (by positivity)).mp hs_lt
                linarith
              cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
              · have := (abs_lt.mp hsm).2; rw [abs_of_neg hi] at this; linarith
              · have := (abs_lt.mp hsm).1; rw [abs_of_pos hi] at this; linarith
            choose eps heps_pos heps_ok using hex_eps
            let s_eps : Finset ℝ := insert δ0 (Finset.univ.image eps)
            let ε : ℝ := s_eps.min' (Finset.insert_nonempty δ0 _) / 2
            have hε_pos : 0 < ε := by
              refine half_pos ((Finset.lt_min'_iff _ _).mpr fun r hr => ?_)
              rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact hδ0
              · rcases Finset.mem_image.mp hr' with ⟨i, _, rfl⟩; exact heps_pos i
            have hε_le_δ0 : ε ≤ δ0 := by
              have h1 := Finset.min'_le s_eps δ0 (Finset.mem_insert_self δ0 (Finset.univ.image eps))
              dsimp only [ε] at h1 ⊢; linarith
            refine ⟨t + ε * dir, ⟨?_, ?_⟩, ?_⟩
            · dsimp only [dir] at hδ0_in ⊢
              split_ifs at hδ0_in ⊢ <;> constructor <;> linarith [ht.1.1, ht.1.2, hδ0_in.1, hδ0_in.2]
            · intro i
              have hε_lt_i : |ε * dir| < eps i := by
                have hdir_abs : |dir| = 1 := by dsimp only [dir]; split_ifs <;> norm_num
                rw [abs_mul, hdir_abs, mul_one, abs_of_pos hε_pos]
                have hinf_le := Finset.min'_le s_eps (eps i)
                  (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
                dsimp only [ε]; linarith [heps_pos i]
              have hok := heps_ok i (ε * dir) hε_lt_i
              cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> exact le_of_lt hok
            · intro hEq
              have : ε * dir = 0 := by linarith
              have hdir_ne : dir ≠ 0 := by dsimp only [dir]; split_ifs <;> norm_num
              exact mul_ne_zero (ne_of_gt hε_pos) hdir_ne this
          · -- Not in openReg σ: so ∃ i, evalH i (p₀ + t•v) = 0 (unique i, and t ∈ (0, 1)!)
            have hex_i : ∃ i : Fin N, F.evalH i (p₀ + t • v) = 0 := by
              by_contra h; push Not at h
              apply hopen; intro i
              have hi := ht.2 i
              cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
              · exact lt_of_le_of_ne hi (h i)
              · exact lt_of_le_of_ne hi (Ne.symm (h i))
            obtain ⟨i0, hi0⟩ := hex_i
            have ht0 : 0 < t := by
              refine lt_of_le_of_ne ht.1.1 ?_
              intro hEq; subst hEq
              exact hy₀.2 σ i0 (p₀ + (0 : ℝ) • v) hi0 (by simpa using hline_eval 0)
            have ht1 : t < 1 := by
              refine lt_of_le_of_ne ht.1.2 ?_
              intro hEq; subst hEq
              exact hy₁.2 σ i0 (p₀ + (1 : ℝ) • v) hi0 (by simpa using hline_eval 1)
            have hj_ne : ∀ j : Fin N, j ≠ i0 → F.evalH j (p₀ + t • v) ≠ 0 := fun j hji h0 =>
              h_no_ij σ j i0 hji (p₀ + t • v) t h0 hi0 (hline_eval t)
            have ha_ne : F.a i0 v ≠ 0 := htrans i0 t hi0
            -- Choose direction dir ∈ {1, -1} so that `dir * F.a i0 v` has sign matching `σ i0`!
            let dir : ℝ := if (σ i0 ↔ 0 < F.a i0 v) then 1 else -1
            have hdir_abs : |dir| = 1 := by dsimp only [dir]; split_ifs <;> norm_num
            have hdir_ne : dir ≠ 0 := by dsimp only [dir]; split_ifs <;> norm_num
            -- For every j ≠ i0, `evalH j` stays strictly the right sign for |s| < eps j:
            have hex_eps : ∀ j : Fin N, ∃ ε > 0, j ≠ i0 → ∀ s, |s| < ε →
                (if σ j then 0 < F.evalH j (p₀ + (t + s) • v) else F.evalH j (p₀ + (t + s) • v) < 0) := by
              intro j
              by_cases hji : j = i0
              · exact ⟨1, zero_lt_one, fun h => absurd hji h⟩
              · let val := F.evalH j (p₀ + t • v)
                let slope := F.a j v
                have hval_ne : val ≠ 0 := hj_ne j hji
                have hjcl := ht.2 j
                refine ⟨|val| / (|slope| + 1), div_pos (abs_pos.mpr hval_ne) (by positivity), fun _ s hs_lt => ?_⟩
                have hdiff : F.evalH j (p₀ + (t + s) • v) = val + s * slope := by
                  simp only [val, slope, evalH, add_smul, map_add, map_smul, smul_eq_mul]; ring
                rw [hdiff]
                have hsm : |s * slope| < |val| := by
                  rw [abs_mul]
                  have h1 : |s| * |slope| ≤ |s| * (|slope| + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
                  have h2 : |s| * (|slope| + 1) < |val| := (lt_div_iff₀ (by positivity)).mp hs_lt
                  linarith
                cases hs : σ j <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hjcl ⊢
                · have hjlt : val < 0 := lt_of_le_of_ne hjcl hval_ne
                  have := (abs_lt.mp hsm).2; rw [abs_of_neg hjlt] at this; linarith
                · have hjgt : 0 < val := lt_of_le_of_ne hjcl (Ne.symm hval_ne)
                  have := (abs_lt.mp hsm).1; rw [abs_of_pos hjgt] at this; linarith
            choose eps heps_pos heps_ok using hex_eps
            let δ0 : ℝ := min t (1 - t) / 2
            have hδ0 : 0 < δ0 := half_pos (lt_min ht0 (by linarith))
            let s_eps : Finset ℝ := insert δ0 (Finset.univ.image eps)
            let ε : ℝ := s_eps.min' (Finset.insert_nonempty δ0 _) / 2
            have hε_pos : 0 < ε := by
              refine half_pos ((Finset.lt_min'_iff _ _).mpr fun r hr => ?_)
              rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact hδ0
              · rcases Finset.mem_image.mp hr' with ⟨j, _, rfl⟩; exact heps_pos j
            refine ⟨t + ε * dir, ⟨?_, ?_⟩, fun hEq => mul_ne_zero (ne_of_gt hε_pos) hdir_ne (by linarith)⟩
            · have hle_δ0 : ε ≤ δ0 := by
                have h1 := Finset.min'_le s_eps δ0 (Finset.mem_insert_self δ0 (Finset.univ.image eps))
                dsimp only [ε] at h1 ⊢; linarith
              dsimp only [dir, δ0] at hle_δ0 ⊢
              split_ifs <;> constructor <;> linarith [min_le_left t (1 - t), min_le_right t (1 - t)]
            · intro j
              by_cases hji : j = i0
              · subst hji
                have hdiff : F.evalH j (p₀ + (t + ε * dir) • v) = ε * dir * F.a j v := by
                  have : F.evalH j (p₀ + (t + ε * dir) • v) = F.evalH j (p₀ + t • v) + (ε * dir) * F.a j v := by
                    simp only [evalH, add_smul, map_add, map_smul, smul_eq_mul]; ring
                  rw [this, hi0, zero_add]
                rw [hdiff]
                cases hs : σ j <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, dir]
                · rcases lt_or_gt_of_ne ha_ne with hneg | hpos
                  · rw [if_pos (by simp [not_lt.mpr (le_of_lt hneg)])]; nlinarith
                  · rw [if_neg (by simp [hpos])]; nlinarith
                · rcases lt_or_gt_of_ne ha_ne with hneg | hpos
                  · rw [if_neg (by simp [not_lt.mpr (le_of_lt hneg)])]; nlinarith
                  · rw [if_pos (by simp [hpos])]; nlinarith
              · have hε_lt : |ε * dir| < eps j := by
                  rw [abs_mul, hdir_abs, mul_one, abs_of_pos hε_pos]
                  have h2 := Finset.min'_le s_eps (eps j)
                    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
                  dsimp only [ε]; linarith [heps_pos j]
                have hok := heps_ok j hji (ε * dir) hε_lt
                cases hs : σ j <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hok ⊢ <;> exact le_of_lt hok
        -- Now apply `compact_convex_endpoints` to `S` and `P t := IsEnd σ (p₀ + t • v)`!
        let P : ℝ → Prop := fun t => IsEnd σ (p₀ + t • v)
        have h_int : ∀ a b t, a ∈ S → b ∈ S → a < t → t < b → ¬ P t := by
          intro a b t haS hbS hat htb hPt
          rcases hPt.2 with h0 | h1 | ⟨i, hi0⟩
          · rw [F.eq_on_region σ _ hPt.1.1, hline_eval t] at h0
            have ht0 : t = 0 := by
              have : t • (y₁ - y₀) = 0 := by
                have : (1 - t) • y₀ + t • y₁ - y₀ = t • (y₁ - y₀) := by module
                rw [← this, h0, sub_self]
              exact (smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hy_ne.symm)
            linarith [haS.1.1]
          · rw [F.eq_on_region σ _ hPt.1.1, hline_eval t] at h1
            have ht1 : t = 1 := by
              have : (1 - t) • (y₀ - y₁) = 0 := by
                have : (1 - t) • y₀ + t • y₁ - y₁ = (1 - t) • (y₀ - y₁) := by module
                rw [← this, h1, sub_self]
              have h1t : 1 - t = 0 := (smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hy_ne)
              linarith
            linarith [hbS.1.2]
          · have hav_ne : F.a i v ≠ 0 := htrans i t hi0
            have hlin_eq : ∀ s, F.evalH i (p₀ + s • v) = F.a i v * s + F.evalH i p₀ := by
              intro s; simp only [evalH, map_add, map_smul, smul_eq_mul]; ring
            have ha_i := haS.2 i; have hb_i := hbS.2 i
            rw [hlin_eq a] at ha_i; rw [hlin_eq b] at hb_i; rw [hlin_eq t] at hi0
            cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at ha_i hb_i
            · have := hlin_zero_of_int (-F.a i v) (-F.evalH i p₀) a b t hat htb
                (by linarith) (by linarith) (by linarith)
              exact hav_ne (by linarith)
            · exact hav_ne (hlin_zero_of_int (F.a i v) (F.evalH i p₀) a b t hat htb ha_i hb_i hi0)
        have h_end_min : ∀ a ∈ S, (∀ t ∈ S, a ≤ t) → P a := by
          intro a haS hmin
          refine ⟨(hI_char (p₀ + a • v)).mpr ⟨a, haS.1, haS.2, rfl⟩, ?_⟩
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hne0, hne1, hneH⟩
          have ha_pos : 0 < a := by
            refine lt_of_le_of_ne haS.1.1 ?_
            intro hEq; apply hne0
            rw [F.eq_on_region σ _ haS.2, hline_eval a, ← hEq]; simp
          have hex_eps : ∀ i : Fin N, ∃ ε > 0, ∀ s, |s| < ε →
              (if σ i then 0 ≤ F.evalH i (p₀ + (a + s) • v) else F.evalH i (p₀ + (a + s) • v) ≤ 0) := by
            intro i
            let val := F.evalH i (p₀ + a • v)
            let slope := F.a i v
            have hval_ne : val ≠ 0 := hneH i
            have hi := haS.2 i
            refine ⟨|val| / (|slope| + 1), div_pos (abs_pos.mpr hval_ne) (by positivity), fun s hs_lt => ?_⟩
            have hdiff : F.evalH i (p₀ + (a + s) • v) = val + s * slope := by
              simp only [val, slope, evalH, add_smul, map_add, map_smul, smul_eq_mul]; ring
            rw [hdiff]
            have hsm : |s * slope| < |val| := by
              rw [abs_mul]
              have h1 : |s| * |slope| ≤ |s| * (|slope| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
              have h2 : |s| * (|slope| + 1) < |val| := (lt_div_iff₀ (by positivity)).mp hs_lt
              linarith
            cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
            · have := (abs_lt.mp hsm).2; rw [abs_of_neg (lt_of_le_of_ne hi hval_ne)] at this; linarith
            · have := (abs_lt.mp hsm).1; rw [abs_of_pos (lt_of_le_of_ne hi (Ne.symm hval_ne))] at this; linarith
          choose eps heps_pos heps_ok using hex_eps
          let s_eps : Finset ℝ := insert a (Finset.univ.image eps)
          let ε : ℝ := s_eps.min' (Finset.insert_nonempty a _) / 2
          have hε_pos : 0 < ε := by
            refine half_pos ((Finset.lt_min'_iff _ _).mpr fun r hr => ?_)
            rcases Finset.mem_insert.mp hr with rfl | hr'
            · exact ha_pos
            · rcases Finset.mem_image.mp hr' with ⟨i, _, rfl⟩; exact heps_pos i
          have hmem : a - ε ∈ S := by
            have hε_le_a : ε ≤ a / 2 := by
              have h1 := Finset.min'_le s_eps a (Finset.mem_insert_self a (Finset.univ.image eps))
              dsimp only [ε] at h1 ⊢; linarith
            refine ⟨⟨by linarith, by linarith [haS.1.2]⟩, fun i => ?_⟩
            have : a - ε = a + (-ε) := by ring
            rw [this]
            apply heps_ok i (-ε)
            rw [abs_neg, abs_of_pos hε_pos]
            have h2 := Finset.min'_le s_eps (eps i)
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
            dsimp only [ε]; linarith [heps_pos i]
          linarith [hmin (a - ε) hmem]
        have h_end_max : ∀ b ∈ S, (∀ t ∈ S, t ≤ b) → P b := by
          intro b hbS hmax
          refine ⟨(hI_char (p₀ + b • v)).mpr ⟨b, hbS.1, hbS.2, rfl⟩, ?_⟩
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hne0, hne1, hneH⟩
          have hb_lt : b < 1 := by
            refine lt_of_le_of_ne hbS.1.2 ?_
            intro hEq; apply hne1
            rw [F.eq_on_region σ _ hbS.2, hline_eval b, hEq]; simp
          have hex_eps : ∀ i : Fin N, ∃ ε > 0, ∀ s, |s| < ε →
              (if σ i then 0 ≤ F.evalH i (p₀ + (b + s) • v) else F.evalH i (p₀ + (b + s) • v) ≤ 0) := by
            intro i
            let val := F.evalH i (p₀ + b • v)
            let slope := F.a i v
            have hval_ne : val ≠ 0 := hneH i
            have hi := hbS.2 i
            refine ⟨|val| / (|slope| + 1), div_pos (abs_pos.mpr hval_ne) (by positivity), fun s hs_lt => ?_⟩
            have hdiff : F.evalH i (p₀ + (b + s) • v) = val + s * slope := by
              simp only [val, slope, evalH, add_smul, map_add, map_smul, smul_eq_mul]; ring
            rw [hdiff]
            have hsm : |s * slope| < |val| := by
              rw [abs_mul]
              have h1 : |s| * |slope| ≤ |s| * (|slope| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
              have h2 : |s| * (|slope| + 1) < |val| := (lt_div_iff₀ (by positivity)).mp hs_lt
              linarith
            cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
            · have := (abs_lt.mp hsm).2; rw [abs_of_neg (lt_of_le_of_ne hi hval_ne)] at this; linarith
            · have := (abs_lt.mp hsm).1; rw [abs_of_pos (lt_of_le_of_ne hi (Ne.symm hval_ne))] at this; linarith
          choose eps heps_pos heps_ok using hex_eps
          let s_eps : Finset ℝ := insert (1 - b) (Finset.univ.image eps)
          let ε : ℝ := s_eps.min' (Finset.insert_nonempty (1 - b) _) / 2
          have hε_pos : 0 < ε := by
            refine half_pos ((Finset.lt_min'_iff _ _).mpr fun r hr => ?_)
            rcases Finset.mem_insert.mp hr with rfl | hr'
            · linarith
            · rcases Finset.mem_image.mp hr' with ⟨i, _, rfl⟩; exact heps_pos i
          have hmem : b + ε ∈ S := by
            have hε_le : ε ≤ (1 - b) / 2 := by
              have h1 := Finset.min'_le s_eps (1 - b) (Finset.mem_insert_self (1 - b) (Finset.univ.image eps))
              dsimp only [ε] at h1 ⊢; linarith
            refine ⟨⟨by linarith [hbS.1.1], by linarith⟩, fun i => ?_⟩
            apply heps_ok i ε
            rw [abs_of_pos hε_pos]
            have h2 := Finset.min'_le s_eps (eps i)
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
            dsimp only [ε]; linarith [heps_pos i]
          linarith [hmax (b + ε) hmem]
        obtain ⟨a, b, hab, hset⟩ := compact_convex_endpoints hS_ne hS_closed hS_bdd
          hnot_single h_int h_end_min h_end_max
        refine ⟨p₀ + a • v, p₀ + b • v, fun hEq => ne_of_lt hab (hline_inj hEq), ?_⟩
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hx
          rcases (hI_char x).mp hx.1 with ⟨t, ht, hcl, rfl⟩
          have htP : t ∈ {s ∈ S | P s} := ⟨⟨ht, hcl⟩, hx⟩
          rw [hset] at htP
          rcases htP with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · have haP : a ∈ {s ∈ S | P s} := by rw [hset]; simp
            exact haP.2
          · have hbP : b ∈ {s ∈ S | P s} := by rw [hset]; simp
            exact hbP.2
      · -- Case 2: `¬ Function.Bijective (F.lin σ)`! Then `rank = d - 1` and `dim ker = 1`!
        rcases hne with ⟨x₀, hx₀_cl, t₀, ht₀, hx₀_eq⟩
        have hx₀_lin : F.lin σ x₀ + F.const σ = (1 - t₀) • y₀ + t₀ • y₁ := by
          rw [← F.eq_on_region σ x₀ hx₀_cl]; exact hx₀_eq
        have hrank_lt : Module.finrank ℝ (LinearMap.range (F.lin σ)) < d := by
          have hnsurj : ¬ Function.Surjective (F.lin σ) := fun hsurj =>
            hbij ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
          have hne_top : LinearMap.range (F.lin σ) ≠ ⊤ := fun htop =>
            hnsurj (LinearMap.range_eq_top.mp htop)
          have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
          rw [finrank_top, Module.finrank_fin_fun] at hlt
          exact hlt
        have hrank_ge : d ≤ Module.finrank ℝ (LinearMap.range (F.lin σ)) + 1 := by
          by_contra hle; push Not at hle
          exact h_no_low_rank σ (by omega) x₀ t₀ hx₀_lin
        have hker_dim : Module.finrank ℝ (LinearMap.ker (F.lin σ)) = 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (F.lin σ)
          rw [Module.finrank_fin_fun] at hrn
          omega
        have hker_ne : LinearMap.ker (F.lin σ) ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hker_dim; omega
        obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hv_lin : F.lin σ v = 0 := LinearMap.mem_ker.mp hv_ker
        have hker_span : ∀ u ∈ LinearMap.ker (F.lin σ), ∃ s : ℝ, u = s • v := by
          intro u hu
          have hle_sp : Submodule.span ℝ ({v} : Set (Fin d → ℝ)) ≤ LinearMap.ker (F.lin σ) :=
            Submodule.span_le.mpr (by simp [hv_ker])
          have hdim_sp : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Fin d → ℝ))) = 1 :=
            finrank_span_singleton hv_ne
          have hEq_sp : Submodule.span ℝ ({v} : Set (Fin d → ℝ)) = LinearMap.ker (F.lin σ) :=
            Submodule.eq_of_le_of_finrank_eq hle_sp (by omega)
          rw [← hEq_sp] at hu
          obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hu
          exact ⟨s, hs.symm⟩
        have hline_inj : Function.Injective (fun s : ℝ => x₀ + s • v) := by
          intro s1 s2 hEq
          have hsub : (s1 - s2) • v = 0 := by
            have : s1 • v = s2 • v := add_left_cancel hEq
            rw [sub_smul, this, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
        -- Every `x ∈ I σ` has the exact same `t = t₀`, so `x = x₀ + s • v`!
        have hI_char : ∀ x, x ∈ I σ ↔ ∃ s : ℝ, x₀ + s • v ∈ F.closedReg σ ∧ x = x₀ + s • v := by
          intro x
          constructor
          · rintro ⟨hcl, t, ht, hFx⟩
            have hx_lin : F.lin σ x + F.const σ = (1 - t) • y₀ + t • y₁ := by
              rw [← F.eq_on_region σ x hcl]; exact hFx
            have ht_eq : t = t₀ := by
              by_contra hne_t
              have hsub_t : t - t₀ ≠ 0 := sub_ne_zero.mpr hne_t
              have hdiff_range : (t - t₀) • (y₁ - y₀) = F.lin σ (x - x₀) := by
                rw [map_sub]
                have h1 : (F.lin σ x + F.const σ) - (F.lin σ x₀ + F.const σ) = F.lin σ x - F.lin σ x₀ := by abel
                rw [← h1, hx_lin, hx₀_lin]; module
              have hy10 : y₁ - y₀ = F.lin σ ((t - t₀)⁻¹ • (x - x₀)) := by
                rw [map_smul, ← hdiff_range, inv_smul_smul₀ hsub_t]
              have hy0_hit : F.lin σ (x₀ - t₀ • ((t - t₀)⁻¹ • (x - x₀))) + F.const σ = y₀ := by
                rw [map_sub, map_smul, ← hy10]
                have h1 : (F.lin σ x₀ + F.const σ) - t₀ • (y₁ - y₀) = y₀ := by
                  rw [hx₀_lin]; module
                calc F.lin σ x₀ - t₀ • (y₁ - y₀) + F.const σ = (F.lin σ x₀ + F.const σ) - t₀ • (y₁ - y₀) := by abel
                  _ = y₀ := h1
              exact hy₀.1 σ hbij _ hy0_hit
            subst ht_eq
            have hker_diff : x - x₀ ∈ LinearMap.ker (F.lin σ) := by
              rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
              exact add_right_cancel (hx_lin.trans hx₀_lin.symm)
            obtain ⟨s, hs⟩ := hker_span (x - x₀) hker_diff
            have hx_eq : x = x₀ + s • v := by rw [← hs]; abel
            exact ⟨s, hx_eq ▸ hcl, hx_eq⟩
          · rintro ⟨s, hcl, rfl⟩
            refine ⟨hcl, t₀, ht₀, ?_⟩
            rw [F.eq_on_region σ _ hcl, map_add, map_smul, hv_lin, smul_zero, add_zero, hx₀_lin]
        -- Key transversality: `F.a i v ≠ 0` whenever `F.evalH i (x₀ + s • v) = 0`!
        have htrans : ∀ i (s : ℝ), F.evalH i (x₀ + s • v) = 0 → F.a i v ≠ 0 := by
          intro i s h0 hav0
          -- If `F.a i v = 0`, then `ker (F.lin σ) ≤ ker (F.a i)`, so `finrank ((ker (a i)).map (lin σ)) = d - 2`!
          have hker_le : LinearMap.ker (F.lin σ) ≤ LinearMap.ker (F.a i) := by
            intro u hu
            obtain ⟨r, rfl⟩ := hker_span u hu
            simp [hav0]
          let res : LinearMap.ker (F.a i) →ₗ[ℝ] (Fin d → ℝ) := (F.lin σ).comp (LinearMap.ker (F.a i)).subtype
          have hrange_eq : LinearMap.range res = (LinearMap.ker (F.a i)).map (F.lin σ) := by
            ext y; simp [res, Submodule.mem_map]
          have hker_res_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker res) := by
            have hmem : (⟨v, hker_le hv_ker⟩ : LinearMap.ker (F.a i)) ∈ LinearMap.ker res := by
              simp [res, hv_lin]
            have hne_z : (⟨v, hker_le hv_ker⟩ : LinearMap.ker (F.a i)) ≠ 0 := by
              intro h; exact hv_ne (congrArg Subtype.val h)
            have hpos : 0 < Module.finrank ℝ (LinearMap.ker res) :=
              Module.finrank_pos_iff_exists_ne_zero.mpr
                ⟨(⟨⟨v, hker_le hv_ker⟩, hmem⟩ : LinearMap.ker res), fun h => hne_z (congrArg Subtype.val h)⟩
            omega
          have hrn := LinearMap.finrank_range_add_finrank_ker res
          have hki := F.finrank_ker_a i
          rw [hrange_eq] at hrn
          have hlow : Module.finrank ℝ ((LinearMap.ker (F.a i)).map (F.lin σ)) + 2 ≤ d := by omega
          have hval : F.lin σ (x₀ + s • v) + F.const σ = (1 - t₀) • y₀ + t₀ • y₁ := by
            rw [map_add, map_smul, hv_lin, smul_zero, add_zero, hx₀_lin]
          exact h_no_low_hyp σ i hlow (x₀ + s • v) t₀ h0 hval
        let S : Set ℝ := {s | x₀ + s • v ∈ F.closedReg σ}
        have hS_ne : S.Nonempty := ⟨0, by simp [S, hx₀_cl]⟩
        have hS_closed : IsClosed S := by
          have : S = ⋂ i : Fin N, {s : ℝ | if σ i then 0 ≤ F.evalH i (x₀ + s • v) else F.evalH i (x₀ + s • v) ≤ 0} := by
            ext s; simp [S, closedReg]
          rw [this]
          refine isClosed_iInter fun i => ?_
          have hcont : Continuous (fun s : ℝ => F.evalH i (x₀ + s • v)) := by
            simp only [evalH, map_add, map_smul, smul_eq_mul]; fun_prop
          cases σ i <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact isClosed_le hcont continuous_const
          · exact isClosed_le continuous_const hcont
        have hS_bdd : ∃ R : ℝ, ∀ s ∈ S, |s| ≤ R := by
          rcases F.coercive with ⟨C, hCpos, K, hcoerc⟩
          have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
          let B : ℝ := (‖(1 - t₀) • y₀ + t₀ • y₁‖ + K) / C + ‖x₀‖
          refine ⟨B / ‖v‖, fun s hs => ?_⟩
          have hFx : F.toFun (x₀ + s • v) = (1 - t₀) • y₀ + t₀ • y₁ := by
            rw [F.eq_on_region σ _ hs, map_add, map_smul, hv_lin, smul_zero, add_zero, hx₀_lin]
          have h1 := hcoerc (x₀ + s • v)
          rw [hFx] at h1
          have hnorm_le : ‖x₀ + s • v‖ ≤ (‖(1 - t₀) • y₀ + t₀ • y₁‖ + K) / C :=
            (le_div_iff₀' hCpos).mpr (by linarith)
          have htri : |s| * ‖v‖ - ‖x₀‖ ≤ ‖x₀ + s • v‖ := by
            have h2 : ‖s • v‖ = ‖(x₀ + s • v) - x₀‖ := by congr 1; abel
            have h3 := norm_sub_le (x₀ + s • v) x₀
            rw [← h2, norm_smul, Real.norm_eq_abs] at h3
            linarith
          exact (le_div_iff₀ hv_norm).mpr (by dsimp only [B]; linarith)
        have hnot_single : ∀ s ∈ S, ∃ s' ∈ S, s' ≠ s := by
          intro s hs
          by_cases hopen : x₀ + s • v ∈ F.openReg σ
          · have hex_eps : ∀ i : Fin N, ∃ ε > 0, ∀ r, |r| < ε →
                (if σ i then 0 ≤ F.evalH i (x₀ + (s + r) • v) else F.evalH i (x₀ + (s + r) • v) ≤ 0) := by
              intro i
              have hi := hopen i
              let val := F.evalH i (x₀ + s • v); let slope := F.a i v
              have hval_ne : val ≠ 0 := by
                cases hs' : σ i <;> simp only [hs', Bool.false_eq_true, ↓reduceIte] at hi <;> linarith
              refine ⟨|val| / (|slope| + 1), div_pos (abs_pos.mpr hval_ne) (by positivity), fun r hr => ?_⟩
              have hdiff : F.evalH i (x₀ + (s + r) • v) = val + r * slope := by
                simp only [val, slope, evalH, add_smul, map_add, map_smul, smul_eq_mul]; ring
              rw [hdiff]
              have hsm : |r * slope| < |val| := by
                rw [abs_mul]
                have h1 : |r| * |slope| ≤ |r| * (|slope| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg r)
                have h2 : |r| * (|slope| + 1) < |val| := (lt_div_iff₀ (by positivity)).mp hr
                linarith
              cases hs' : σ i <;> simp only [hs', Bool.false_eq_true, ↓reduceIte] at hi ⊢
              · have := (abs_lt.mp hsm).2; rw [abs_of_neg hi] at this; linarith
              · have := (abs_lt.mp hsm).1; rw [abs_of_pos hi] at this; linarith
            choose eps heps_pos heps_ok using hex_eps
            by_cases hN0 : N = 0
            · refine ⟨s + 1, fun i => Fin.elim0 (hN0 ▸ i), by linarith⟩
            · have hneN : (Finset.univ : Finset (Fin N)).Nonempty :=
                Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
              let ε : ℝ := (Finset.univ.image eps).min' (hneN.image eps) / 2
              have hε_pos : 0 < ε := half_pos ((Finset.lt_min'_iff _ _).mpr fun r hr => by
                rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩; exact heps_pos i)
              refine ⟨s + ε, fun i => heps_ok i ε ?_, by linarith⟩
              rw [abs_of_pos hε_pos]
              have h2 := Finset.min'_le (Finset.univ.image eps) (eps i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
              dsimp only [ε]; linarith [heps_pos i]
          · have hex_i : ∃ i : Fin N, F.evalH i (x₀ + s • v) = 0 := by
              by_contra h; push Not at h
              apply hopen; intro i
              have hi := hs i
              cases hs' : σ i <;> simp only [hs', Bool.false_eq_true, ↓reduceIte] at hi ⊢
              · exact lt_of_le_of_ne hi (h i)
              · exact lt_of_le_of_ne hi (Ne.symm (h i))
            obtain ⟨i0, hi0⟩ := hex_i
            have hj_ne : ∀ j : Fin N, j ≠ i0 → F.evalH j (x₀ + s • v) ≠ 0 := fun j hji h0 =>
              h_no_ij σ j i0 hji (x₀ + s • v) t₀ h0 hi0 (by
                rw [map_add, map_smul, hv_lin, smul_zero, add_zero, hx₀_lin])
            have ha_ne : F.a i0 v ≠ 0 := htrans i0 s hi0
            let dir : ℝ := if (σ i0 ↔ 0 < F.a i0 v) then 1 else -1
            have hdir_abs : |dir| = 1 := by dsimp only [dir]; split_ifs <;> norm_num
            have hdir_ne : dir ≠ 0 := by dsimp only [dir]; split_ifs <;> norm_num
            have hex_eps : ∀ j : Fin N, ∃ ε > 0, j ≠ i0 → ∀ r, |r| < ε →
                (if σ j then 0 ≤ F.evalH j (x₀ + (s + r) • v) else F.evalH j (x₀ + (s + r) • v) ≤ 0) := by
              intro j
              by_cases hji : j = i0
              · exact ⟨1, zero_lt_one, fun h => absurd hji h⟩
              · let val := F.evalH j (x₀ + s • v); let slope := F.a j v
                have hval_ne : val ≠ 0 := hj_ne j hji
                have hjcl := hs j
                refine ⟨|val| / (|slope| + 1), div_pos (abs_pos.mpr hval_ne) (by positivity), fun _ r hr => ?_⟩
                have hdiff : F.evalH j (x₀ + (s + r) • v) = val + r * slope := by
                  simp only [val, slope, evalH, add_smul, map_add, map_smul, smul_eq_mul]; ring
                rw [hdiff]
                have hsm : |r * slope| < |val| := by
                  rw [abs_mul]
                  have h1 : |r| * |slope| ≤ |r| * (|slope| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg r)
                  have h2 : |r| * (|slope| + 1) < |val| := (lt_div_iff₀ (by positivity)).mp hr
                  linarith
                cases hs' : σ j <;> simp only [hs', Bool.false_eq_true, ↓reduceIte] at hjcl ⊢
                · have := (abs_lt.mp hsm).2; rw [abs_of_neg (lt_of_le_of_ne hjcl hval_ne)] at this; linarith
                · have := (abs_lt.mp hsm).1; rw [abs_of_pos (lt_of_le_of_ne hjcl (Ne.symm hval_ne))] at this; linarith
            choose eps heps_pos heps_ok using hex_eps
            let ε : ℝ := (Finset.univ.image eps).min' (Finset.Nonempty.image ⟨i0, Finset.mem_univ i0⟩ eps) / 2
            have hε_pos : 0 < ε := half_pos ((Finset.lt_min'_iff _ _).mpr fun r hr => by
              rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩; exact heps_pos j)
            refine ⟨s + ε * dir, fun j => ?_, fun hEq => mul_ne_zero (ne_of_gt hε_pos) hdir_ne (by linarith)⟩
            by_cases hji : j = i0
            · subst hji
              have hdiff : F.evalH j (x₀ + (s + ε * dir) • v) = ε * dir * F.a j v := by
                have : F.evalH j (x₀ + (s + ε * dir) • v) = F.evalH j (x₀ + s • v) + (ε * dir) * F.a j v := by
                  simp only [evalH, add_smul, map_add, map_smul, smul_eq_mul]; ring
                rw [this, hi0, zero_add]
              rw [hdiff]
              cases hs' : σ j <;> simp only [hs', Bool.false_eq_true, ↓reduceIte, dir]
              · rcases lt_or_gt_of_ne ha_ne with hneg | hpos
                · rw [if_pos (by simp [not_lt.mpr (le_of_lt hneg)])]; nlinarith
                · rw [if_neg (by simp [hpos])]; nlinarith
              · rcases lt_or_gt_of_ne ha_ne with hneg | hpos
                · rw [if_neg (by simp [not_lt.mpr (le_of_lt hneg)])]; nlinarith
                · rw [if_pos (by simp [hpos])]; nlinarith
            · apply heps_ok j hji (ε * dir)
              rw [abs_mul, hdir_abs, mul_one, abs_of_pos hε_pos]
              have h2 := Finset.min'_le (Finset.univ.image eps) (eps j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
              dsimp only [ε]; linarith [heps_pos j]
        let P : ℝ → Prop := fun s => IsEnd σ (x₀ + s • v)
        have h_int : ∀ a b s, a ∈ S → b ∈ S → a < s → s < b → ¬ P s := by
          intro a b s haS hbS has hsb hPs
          have hcl : x₀ + s • v ∈ F.closedReg σ := hPs.1.1
          have hFx : F.toFun (x₀ + s • v) = F.lin σ (x₀ + s • v) + F.const σ := F.eq_on_region σ _ hcl
          rcases hPs.2 with h0 | h1 | ⟨i, hi0⟩
          · exact hy₀.1 σ hbij (x₀ + s • v) (hFx.symm.trans h0)
          · exact hy₁.1 σ hbij (x₀ + s • v) (hFx.symm.trans h1)
          · have hav_ne : F.a i v ≠ 0 := htrans i s hi0
            have hlin_eq : ∀ r, F.evalH i (x₀ + r • v) = F.a i v * r + F.evalH i x₀ := by
              intro r; simp only [evalH, map_add, map_smul, smul_eq_mul]; ring
            have ha_i := haS i; have hb_i := hbS i
            rw [hlin_eq a] at ha_i; rw [hlin_eq b] at hb_i; rw [hlin_eq s] at hi0
            cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at ha_i hb_i
            · have hz := hlin_zero_of_int (-F.a i v) (-F.evalH i x₀) a b s has hsb
                (by linarith) (by linarith) (by linarith)
              exact hav_ne (by linarith)
            · exact hav_ne (hlin_zero_of_int (F.a i v) (F.evalH i x₀) a b s has hsb ha_i hb_i hi0)
        have h_end_side : ∀ (c : ℝ) (dir : ℝ), dir ≠ 0 → c ∈ S → (∀ s ∈ S, 0 ≤ dir * (s - c)) → P c := by
          intro c dir hdir_ne hcS hside
          refine ⟨(hI_char (x₀ + c • v)).mpr ⟨c, hcS, rfl⟩, ?_⟩
          by_contra hnot; push Not at hnot
          rcases hnot with ⟨_, _, hneH⟩
          have hex_eps : ∀ i : Fin N, ∃ ε > 0, ∀ r, |r| < ε →
              (if σ i then 0 ≤ F.evalH i (x₀ + (c + r) • v) else F.evalH i (x₀ + (c + r) • v) ≤ 0) := by
            intro i
            let val := F.evalH i (x₀ + c • v); let slope := F.a i v
            have hval_ne : val ≠ 0 := hneH i
            have hi := hcS i
            refine ⟨|val| / (|slope| + 1), div_pos (abs_pos.mpr hval_ne) (by positivity), fun r hr => ?_⟩
            have hdiff : F.evalH i (x₀ + (c + r) • v) = val + r * slope := by
              simp only [val, slope, evalH, add_smul, map_add, map_smul, smul_eq_mul]; ring
            rw [hdiff]
            have hsm : |r * slope| < |val| := by
              rw [abs_mul]
              have h1 : |r| * |slope| ≤ |r| * (|slope| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg r)
              have h2 : |r| * (|slope| + 1) < |val| := (lt_div_iff₀ (by positivity)).mp hr
              linarith
            cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
            · have := (abs_lt.mp hsm).2; rw [abs_of_neg (lt_of_le_of_ne hi hval_ne)] at this; linarith
            · have := (abs_lt.mp hsm).1; rw [abs_of_pos (lt_of_le_of_ne hi (Ne.symm hval_ne))] at this; linarith
          choose eps heps_pos heps_ok using hex_eps
          by_cases hN0 : N = 0
          · have hmem : c - dir ∈ S := fun i => Fin.elim0 (hN0 ▸ i)
            have hle := hside (c - dir) hmem
            have : dir * (c - dir - c) = -(dir * dir) := by ring
            rw [this] at hle
            have : 0 < dir * dir := mul_self_pos.mpr hdir_ne
            linarith
          · have hneN : (Finset.univ : Finset (Fin N)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
            let ε : ℝ := (Finset.univ.image eps).min' (hneN.image eps) / (2 * |dir|)
            have hε_pos : 0 < ε := div_pos ((Finset.lt_min'_iff _ _).mpr fun r hr => by
              rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩; exact heps_pos i) (by positivity)
            have hmem : c + (-ε * dir) ∈ S := fun i => heps_ok i (-ε * dir) (by
              rw [abs_mul, abs_neg, abs_of_pos hε_pos]
              have h2 := Finset.min'_le (Finset.univ.image eps) (eps i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
              dsimp only [ε]
              have hcalc : (Finset.univ.image eps).min' (hneN.image eps) / (2 * |dir|) * |dir| =
                  (Finset.univ.image eps).min' (hneN.image eps) / 2 := by
                field_simp [abs_ne_zero.mpr hdir_ne]
              rw [hcalc]; linarith [heps_pos i])
            have hle := hside (c + (-ε * dir)) hmem
            have : dir * (c + -ε * dir - c) = -(ε * (dir * dir)) := by ring
            rw [this] at hle
            have : 0 < ε * (dir * dir) := mul_pos hε_pos (mul_self_pos.mpr hdir_ne)
            linarith
        obtain ⟨a, b, hab, hset⟩ := compact_convex_endpoints hS_ne hS_closed hS_bdd
          hnot_single h_int
          (fun a ha hmin => h_end_side a 1 one_ne_zero ha (fun s hs => by linarith [hmin s hs]))
          (fun b hb hmax => h_end_side b (-1) (by norm_num) hb (fun s hs => by linarith [hmax s hs]))
        refine ⟨x₀ + a • v, x₀ + b • v, fun hEq => ne_of_lt hab (hline_inj hEq), ?_⟩
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hx
          rcases (hI_char x).mp hx.1 with ⟨s, hcl, rfl⟩
          have hsP : s ∈ {r ∈ S | P r} := ⟨hcl, hx⟩
          rw [hset] at hsP
          rcases hsP with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · have haP : a ∈ {r ∈ S | P r} := by rw [hset]; simp
            exact haP.2
          · have hbP : b ∈ {r ∈ S | P r} := by rw [hset]; simp
            exact hbP.2
    · left
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx; exact hne ⟨x, hx.1⟩
  -- Step 2: Build the finite set `E` of all endpoint pairs `(σ, x)` (with `Even E.card`)!
  have hfin_ch : ∀ σ, ∃ s : Finset (Fin d → ℝ), (∀ x, x ∈ s ↔ IsEnd σ x) ∧ Even s.card := by
    intro σ
    rcases hchamber_02 σ with h0 | ⟨p, q, hpq, h2⟩
    · refine ⟨∅, fun x => ?_, ⟨0, rfl⟩⟩
      have : x ∉ ({z | IsEnd σ z} : Set (Fin d → ℝ)) := by rw [h0]; simp
      simpa using this
    · refine ⟨{p, q}, fun x => ?_, ⟨1, ?_⟩⟩
      · have hmem : x ∈ ({p, q} : Set (Fin d → ℝ)) ↔ IsEnd σ x := by rw [← h2]; rfl
        simpa using hmem
      · rw [Finset.card_pair hpq]
  choose endSet hendSet_mem hendSet_even using hfin_ch
  let E : Finset ((Fin N → Bool) × (Fin d → ℝ)) :=
    Finset.univ.sigma endSet |>.map ⟨fun p => (p.1, p.2), fun a b h => by
      cases a; cases b; cases h; rfl⟩
  have hE_mem : ∀ p : (Fin N → Bool) × (Fin d → ℝ), p ∈ E ↔ IsEnd p.1 p.2 := by
    intro ⟨σ, x⟩
    simp only [E, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨σ', x'⟩, hx', hEq⟩
      cases hEq
      exact (hendSet_mem σ' x').mp hx'
    · intro h
      exact ⟨⟨σ, x⟩, (hendSet_mem σ x).mpr h, rfl⟩
  have hE_even : Even E.card := by
    rw [Finset.card_map, Finset.card_sigma]
    have : ∀ (s : Finset (Fin N → Bool)), (∀ σ ∈ s, Even (endSet σ).card) →
        Even (∑ σ ∈ s, (endSet σ).card) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨0, rfl⟩
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s')).add (ih fun σ hσ => hs σ (Finset.mem_insert_of_mem hσ))
    exact this Finset.univ (fun σ _ => hendSet_even σ)
  -- Step 3: Partition `E` disjointly into `E0` (`F x = y₀`), `E1` (`F x = y₁`), `EH` (`∃ i, evalH i x = 0`)!
  let E0 := E.filter (fun p => F.toFun p.2 = y₀)
  let E1 := E.filter (fun p => F.toFun p.2 = y₁)
  let EH := E.filter (fun p => ∃ i : Fin N, F.evalH i p.2 = 0)
  have hE_union : E = E0 ∪ E1 ∪ EH := by
    ext p
    simp only [E0, E1, EH, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases ((hE_mem p).mp hp).2 with h0 | h1 | hH
      · exact Or.inl (Or.inl ⟨hp, h0⟩)
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, hH⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdisj01 : Disjoint E0 E1 := Finset.disjoint_filter.mpr fun p _ h0 h1 => hy_ne (h0.symm.trans h1)
  have hdisj01H : Disjoint (E0 ∪ E1) EH := by
    rw [Finset.disjoint_left]
    intro p hp01 hpH
    rcases Finset.mem_filter.mp hpH with ⟨hpE, i, hi0⟩
    have hcl : p.2 ∈ F.closedReg p.1 := ((hE_mem p).mp hpE).1.1
    have hlin : F.lin p.1 p.2 + F.const p.1 = F.toFun p.2 := (F.eq_on_region p.1 p.2 hcl).symm
    rcases Finset.mem_union.mp hp01 with hp0 | hp1
    · exact hy₀.2 p.1 i p.2 hi0 (hlin.trans (Finset.mem_filter.mp hp0).2)
    · exact hy₁.2 p.1 i p.2 hi0 (hlin.trans (Finset.mem_filter.mp hp1).2)
  have hcard_sum : E.card = E0.card + E1.card + EH.card := by
    rw [hE_union, Finset.card_union_of_disjoint hdisj01H, Finset.card_union_of_disjoint hdisj01]
  -- Step 4: `EH.card` is EVEN via the fixed-point-free facet-flipping involution!
  have hEH_even : Even EH.card := by
    have huniq_i : ∀ p ∈ EH, ∃ i : Fin N, F.evalH i p.2 = 0 ∧ ∀ j, F.evalH j p.2 = 0 → j = i := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, i, hi0⟩
      refine ⟨i, hi0, fun j hj0 => ?_⟩
      by_contra hji
      rcases ((hE_mem p).mp hpE).1.2 with ⟨t, _, hFx⟩
      have hlin : F.lin p.1 p.2 + F.const p.1 = (1 - t) • y₀ + t • y₁ := by
        rw [← F.eq_on_region p.1 p.2 ((hE_mem p).mp hpE).1.1]; exact hFx
      exact h_no_ij p.1 j i hji p.2 t hj0 hi0 hlin
    let flip : ((Fin N → Bool) × (Fin d → ℝ)) → ((Fin N → Bool) × (Fin d → ℝ)) := fun p =>
      if h : ∃ i : Fin N, F.evalH i p.2 = 0 then
        (Function.update p.1 (Classical.choose h) (!(p.1 (Classical.choose h))), p.2)
      else p
    apply even_card_of_involution EH flip
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hex⟩
      dsimp only [flip]; rw [dif_pos hex]
      let i := Classical.choose hex
      have hi0 : F.evalH i p.2 = 0 := Classical.choose_spec hex
      have hcl' : p.2 ∈ F.closedReg (Function.update p.1 i (!(p.1 i))) := by
        intro j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; cases (p.1 i) <;> simp [hi0]
        · rw [Function.update_of_ne hji]; exact ((hE_mem p).mp hpE).1.1 j
      have hEnd' : IsEnd (Function.update p.1 i (!(p.1 i))) p.2 :=
        ⟨⟨hcl', ((hE_mem p).mp hpE).1.2⟩, Or.inr (Or.inr ⟨i, hi0⟩)⟩
      exact Finset.mem_filter.mpr ⟨(hE_mem _).mpr hEnd', ⟨i, hi0⟩⟩
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hex⟩
      dsimp only [flip]; rw [dif_pos hex, dif_pos hex]
      ext1
      · funext j
        by_cases hj : j = Classical.choose hex
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · rfl
    · intro p hp hEq
      rcases Finset.mem_filter.mp hp with ⟨_, hex⟩
      dsimp only [flip] at hEq; rw [dif_pos hex] at hEq
      have h1 := congrFun (Prod.mk.inj hEq).1 (Classical.choose hex)
      simp at h1
  -- Step 5: `E0.card = F.countChambers y₀` and `E1.card = F.countChambers y₁`!
  have hE_eq_count : ∀ {y : Fin d → ℝ} (hy : F.IsRegular y) (hy_seg : y ∈ seg) (hy_or : y = y₀ ∨ y = y₁),
      (E.filter (fun p => F.toFun p.2 = y)).card = F.countChambers y := by
    intro y hy hy_seg hy_or
    let act := (Finset.univ : Finset (Fin N → Bool)).filter (fun σ => ∃ x ∈ F.openReg σ, F.toFun x = y)
    have hbij_card : (E.filter (fun p => F.toFun p.2 = y)).card = act.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpE, hFy⟩
        have hcl := ((hE_mem p).mp hpE).1.1
        have hlin : F.lin p.1 p.2 + F.const p.1 = y := by rw [← F.eq_on_region p.1 p.2 hcl]; exact hFy
        have hopen : p.2 ∈ F.openReg p.1 := by
          intro i
          have hne : F.evalH i p.2 ≠ 0 := fun h0 => hy.2 p.1 i p.2 h0 hlin
          have hi := hcl i
          cases hs : p.1 i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          · exact lt_of_le_of_ne hi hne
          · exact lt_of_le_of_ne hi (Ne.symm hne)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, ⟨p.2, hopen, hFy⟩⟩
      · intro p1 hp1 p2 hp2 hσ
        rcases Finset.mem_filter.mp hp1 with ⟨hp1E, hF1⟩
        rcases Finset.mem_filter.mp hp2 with ⟨hp2E, hF2⟩
        have hcl1 := ((hE_mem p1).mp hp1E).1.1
        have hcl2 := ((hE_mem p2).mp hp2E).1.1
        rw [← hσ] at hcl2
        have hlin1 : F.lin p1.1 p1.2 + F.const p1.1 = y := by rw [← F.eq_on_region p1.1 p1.2 hcl1]; exact hF1
        have hlin2 : F.lin p1.1 p2.2 + F.const p1.1 = y := by rw [← F.eq_on_region p1.1 p2.2 hcl2]; exact hF2
        have hbij : Function.Bijective (F.lin p1.1) := by
          by_contra hnb; exact hy.1 p1.1 hnb p1.2 hlin1
        have hx : p1.2 = p2.2 := hbij.1 (add_right_cancel (hlin1.trans hlin2.symm))
        exact Prod.ext hσ hx
      · intro σ hσ
        rcases (Finset.mem_filter.mp hσ).2 with ⟨x, hopen, hFx⟩
        have hcl := F.openReg_subset_closedReg σ hopen
        have hEnd : IsEnd σ x :=
          ⟨⟨hcl, hFx ▸ hy_seg⟩, hy_or.elim (fun h => Or.inl (hFx.trans h)) (fun h => Or.inr (Or.inl (hFx.trans h)))⟩
        exact ⟨(σ, x), Finset.mem_filter.mpr ⟨(hE_mem _).mpr hEnd, hFx⟩, rfl⟩
    exact hbij_card
  have hE0 : E0.card = F.countChambers y₀ :=
    hE_eq_count hy₀ ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩ (Or.inl rfl)
  have hE1 : E1.card = F.countChambers y₁ :=
    hE_eq_count hy₁ ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp⟩ (Or.inr rfl)
  rcases hE_even with ⟨kE, hkE⟩
  rcases hEH_even with ⟨kH, hkH⟩
  omega

/-- **Theorem A (Mod-2 Degree Invariance)**: For any coercive piecewise-affine map `F : PAMap d N`
with `d ≥ 2` and any two regular values `y₀, y₁`, `F.countChambers y₀ % 2 = F.countChambers y₁ % 2`. -/
theorem countChambers_parity_invariant (F : PAMap d N) (hd : 2 ≤ d)
    {y₀ y₁ : Fin d → ℝ} (hy₀ : F.IsRegular y₀) (hy₁ : F.IsRegular y₁) :
    F.countChambers y₀ % 2 = F.countChambers y₁ % 2 := by
  -- Build finite lists `bad1` (proper subspaces covering non-regular values) and `bad2` (codim-2)!
  have hxh : ∀ i : Fin N, ∃ x : Fin d → ℝ, F.evalH i x = 0 := F.exists_mem_hyp
  choose xh hxh_spec using hxh
  -- bad1: index type `(Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)`
  let s1a : Finset (Fin N → Bool) := Finset.univ.filter (fun σ => ¬ Function.Bijective (F.lin σ))
  let idx1 : Finset ((Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)) :=
    (s1a.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)
  let p1 : ((Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)) → (Fin d → ℝ) := fun u =>
    match u with
    | Sum.inl σ => F.const σ
    | Sum.inr (σ, i) => F.lin σ (xh i) + F.const σ
  let S1 : ((Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)) → Submodule ℝ (Fin d → ℝ) := fun u =>
    match u with
    | Sum.inl σ => LinearMap.range (F.lin σ)
    | Sum.inr (σ, i) => (LinearMap.ker (F.a i)).map (F.lin σ)
  have hS1_dim : ∀ u ∈ idx1, Module.finrank ℝ (S1 u) < d := by
    intro u hu
    simp only [idx1, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hu
    rcases hu with ⟨σ, hσ, rfl⟩ | ⟨⟨σ, i⟩, _, rfl⟩
    · change Module.finrank ℝ (LinearMap.range (F.lin σ)) < d
      have hnb : ¬ Function.Bijective (F.lin σ) := (Finset.mem_filter.mp hσ).2
      have hnsurj : ¬ Function.Surjective (F.lin σ) := fun hsurj =>
        hnb ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
      have hne_top : LinearMap.range (F.lin σ) ≠ ⊤ := fun htop =>
        hnsurj (LinearMap.range_eq_top.mp htop)
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
      rw [finrank_top, Module.finrank_fin_fun] at hlt
      exact hlt
    · change Module.finrank ℝ ((LinearMap.ker (F.a i)).map (F.lin σ)) < d
      have hle := Submodule.finrank_map_le (F.lin σ) (LinearMap.ker (F.a i))
      have hk := F.finrank_ker_a i
      omega
  -- bad2: three families of codim-2 subspaces
  -- (A) pairs `(σ, i, j)` with `i ≠ j` and `∃ x, evalH i x = 0 ∧ evalH j x = 0`
  let s2a : Finset ((Fin N → Bool) × Fin N × Fin N) :=
    Finset.univ.filter (fun q => q.2.1 ≠ q.2.2 ∧ ∃ x, F.evalH q.2.1 x = 0 ∧ F.evalH q.2.2 x = 0)
  have hch_ij : ∀ q : (Fin N → Bool) × Fin N × Fin N,
      ∃ x : Fin d → ℝ, q ∈ s2a → F.evalH q.2.1 x = 0 ∧ F.evalH q.2.2 x = 0 := by
    intro q
    by_cases hq : q ∈ s2a
    · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hq).2.2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose xij hxij_spec using hch_ij
  -- (B) `σ` with `finrank (range (F.lin σ)) + 2 ≤ d`
  let s2b : Finset (Fin N → Bool) :=
    Finset.univ.filter (fun σ => Module.finrank ℝ (LinearMap.range (F.lin σ)) + 2 ≤ d)
  -- (C) `(σ, i)` with `finrank ((ker (a i)).map (lin σ)) + 2 ≤ d`
  let s2c : Finset ((Fin N → Bool) × Fin N) :=
    Finset.univ.filter (fun q => Module.finrank ℝ ((LinearMap.ker (F.a q.2)).map (F.lin q.1)) + 2 ≤ d)
  let idx2 : Finset (((Fin N → Bool) × Fin N × Fin N) ⊕ (Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)) :=
    (s2a.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    (s2b.map ⟨fun σ => Sum.inr (Sum.inl σ), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩) ∪
    (s2c.map ⟨fun q => Sum.inr (Sum.inr q), fun _ _ h => Sum.inr_injective (Sum.inr_injective h)⟩)
  let p2 : (((Fin N → Bool) × Fin N × Fin N) ⊕ (Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)) → (Fin d → ℝ) :=
    fun u => match u with
    | Sum.inl q => F.lin q.1 (xij q) + F.const q.1
    | Sum.inr (Sum.inl σ) => F.const σ
    | Sum.inr (Sum.inr q) => F.lin q.1 (xh q.2) + F.const q.1
  let S2 : (((Fin N → Bool) × Fin N × Fin N) ⊕ (Fin N → Bool) ⊕ ((Fin N → Bool) × Fin N)) →
      Submodule ℝ (Fin d → ℝ) := fun u => match u with
    | Sum.inl q => (LinearMap.ker (F.a q.2.1) ⊓ LinearMap.ker (F.a q.2.2)).map (F.lin q.1)
    | Sum.inr (Sum.inl σ) => LinearMap.range (F.lin σ)
    | Sum.inr (Sum.inr q) => (LinearMap.ker (F.a q.2)).map (F.lin q.1)
  have hS2_dim : ∀ u ∈ idx2, Module.finrank ℝ (S2 u) + 2 ≤ d := by
    intro u hu
    simp only [idx2, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hu
    rcases hu with ((⟨q, hq, rfl⟩ | ⟨σ, hσ, rfl⟩) | ⟨q, hq, rfl⟩)
    · change Module.finrank ℝ ((LinearMap.ker (F.a q.2.1) ⊓ LinearMap.ker (F.a q.2.2)).map (F.lin q.1)) + 2 ≤ d
      have hle := Submodule.finrank_map_le (F.lin q.1) (LinearMap.ker (F.a q.2.1) ⊓ LinearMap.ker (F.a q.2.2))
      have hij : q.2.1 ≠ q.2.2 := (Finset.mem_filter.mp hq).2.1
      have hsp := hxij_spec q hq
      have hk := F.finrank_ker_a_inf_le hij hsp.1 hsp.2
      omega
    · exact (Finset.mem_filter.mp hσ).2
    · exact (Finset.mem_filter.mp hq).2
  -- Any regular value `y` avoids all `idx2`!
  have hreg_avoids2 : ∀ {y : Fin d → ℝ}, F.IsRegular y → ∀ u ∈ idx2, y - p2 u ∉ S2 u := by
    intro y hy u hu hmem
    simp only [idx2, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hu
    rcases hu with ((⟨q, hq, rfl⟩ | ⟨σ, hσ, rfl⟩) | ⟨q, hq, rfl⟩)
    · change y - (F.lin q.1 (xij q) + F.const q.1) ∈
        (LinearMap.ker (F.a q.2.1) ⊓ LinearMap.ker (F.a q.2.2)).map (F.lin q.1) at hmem
      rcases Submodule.mem_map.mp hmem with ⟨w, hw, hEq⟩
      have hhi : F.evalH q.2.1 (xij q + w) = 0 := by
        have hsp := (hxij_spec q hq).1
        have hw1 : F.a q.2.1 w = 0 := LinearMap.mem_ker.mp hw.1
        simp only [evalH, map_add, hw1, add_zero]; exact hsp
      have hval : F.lin q.1 (xij q + w) + F.const q.1 = y := by
        rw [map_add, hEq]; abel
      exact hy.2 q.1 q.2.1 (xij q + w) hhi hval
    · change y - F.const σ ∈ LinearMap.range (F.lin σ) at hmem
      rcases hmem with ⟨x, hx⟩
      have hlow : Module.finrank ℝ (LinearMap.range (F.lin σ)) + 2 ≤ d := (Finset.mem_filter.mp hσ).2
      have hnb : ¬ Function.Bijective (F.lin σ) := by
        intro hbij
        have htop : LinearMap.range (F.lin σ) = ⊤ := LinearMap.range_eq_top.mpr hbij.2
        rw [htop, finrank_top, Module.finrank_fin_fun] at hlow
        omega
      exact hy.1 σ hnb x (by rw [hx]; abel)
    · change y - (F.lin q.1 (xh q.2) + F.const q.1) ∈ (LinearMap.ker (F.a q.2)).map (F.lin q.1) at hmem
      rcases Submodule.mem_map.mp hmem with ⟨w, hw, hEq⟩
      have hhi : F.evalH q.2 (xh q.2 + w) = 0 := by
        have hsp := hxh_spec q.2
        have hw1 : F.a q.2 w = 0 := LinearMap.mem_ker.mp hw
        simp only [evalH, map_add, hw1, add_zero]; exact hsp
      have hval : F.lin q.1 (xh q.2 + w) + F.const q.1 = y := by
        rw [map_add, hEq]; abel
      exact hy.2 q.1 q.2 (xh q.2 + w) hhi hval
  obtain ⟨z, hz_y0, hz_y1, hz_reg1, hseg0, hseg1⟩ :=
    exists_generic_midpoint hd idx1 p1 S1 hS1_dim idx2 p2 S2 hS2_dim
      (hreg_avoids2 hy₀) (hreg_avoids2 hy₁)
  -- `z` is regular!
  have hz_reg : F.IsRegular z := by
    refine ⟨?_, ?_⟩
    · intro σ hnb x hEq
      have hmem : Sum.inl σ ∈ idx1 := by
        simp only [idx1, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        left; exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hnb⟩, rfl⟩
      apply hz_reg1 _ hmem
      change z - F.const σ ∈ LinearMap.range (F.lin σ)
      exact ⟨x, by rw [← hEq]; abel⟩
    · intro σ i x hx0 hEq
      have hmem : Sum.inr (σ, i) ∈ idx1 := by
        simp only [idx1, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        right; exact ⟨(σ, i), Finset.mem_univ _, rfl⟩
      apply hz_reg1 _ hmem
      change z - (F.lin σ (xh i) + F.const σ) ∈ (LinearMap.ker (F.a i)).map (F.lin σ)
      refine Submodule.mem_map.mpr ⟨x - xh i, ?_, ?_⟩
      · simp only [LinearMap.mem_ker, map_sub]
        dsimp only [evalH] at hx0
        have hsp := hxh_spec i; dsimp only [evalH] at hsp
        linarith
      · rw [map_sub, ← hEq]; abel
  -- Helper to deduce the 3 avoidance hypotheses from `hseg`!
  have hseg_to_hyps : ∀ {u v : Fin d → ℝ},
      (∀ w ∈ idx2, ∀ t : ℝ, ((1 - t) • u + t • v) - p2 w ∉ S2 w) →
      (∀ (σ : Fin N → Bool) (i j : Fin N), i ≠ j →
        ∀ (x : Fin d → ℝ) (t : ℝ), F.evalH i x = 0 → F.evalH j x = 0 → F.lin σ x + F.const σ ≠ (1 - t) • u + t • v) ∧
      (∀ σ, Module.finrank ℝ (LinearMap.range (F.lin σ)) + 2 ≤ d →
        ∀ (x : Fin d → ℝ) (t : ℝ), F.lin σ x + F.const σ ≠ (1 - t) • u + t • v) ∧
      (∀ σ i, Module.finrank ℝ ((LinearMap.ker (F.a i)).map (F.lin σ)) + 2 ≤ d →
        ∀ (x : Fin d → ℝ) (t : ℝ), F.evalH i x = 0 → F.lin σ x + F.const σ ≠ (1 - t) • u + t • v) := by
    intro u v hseg
    refine ⟨?_, ?_, ?_⟩
    · intro σ i j hij x t hi hj hEq
      have hq : (σ, i, j) ∈ s2a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, ⟨x, hi, hj⟩⟩
      have hmem : Sum.inl (σ, i, j) ∈ idx2 := by
        simp only [idx2, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        left; left; exact ⟨(σ, i, j), hq, rfl⟩
      apply hseg _ hmem t
      change ((1 - t) • u + t • v) - (F.lin σ (xij (σ, i, j)) + F.const σ) ∈
        (LinearMap.ker (F.a i) ⊓ LinearMap.ker (F.a j)).map (F.lin σ)
      refine Submodule.mem_map.mpr ⟨x - xij (σ, i, j), Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, map_sub]
        have hsp := (hxij_spec (σ, i, j) hq).1; dsimp only [evalH] at hi hsp; linarith
      · rw [LinearMap.mem_ker, map_sub]
        have hsp := (hxij_spec (σ, i, j) hq).2; dsimp only [evalH] at hj hsp; linarith
      · rw [map_sub, ← hEq]; abel
    · intro σ hlow x t hEq
      have hmem : Sum.inr (Sum.inl σ) ∈ idx2 := by
        simp only [idx2, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        left; right; exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hlow⟩, rfl⟩
      apply hseg _ hmem t
      change ((1 - t) • u + t • v) - F.const σ ∈ LinearMap.range (F.lin σ)
      exact ⟨x, by rw [← hEq]; abel⟩
    · intro σ i hlow x t hi hEq
      have hmem : Sum.inr (Sum.inr (σ, i)) ∈ idx2 := by
        simp only [idx2, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        right; exact ⟨(σ, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow⟩, rfl⟩
      apply hseg _ hmem t
      change ((1 - t) • u + t • v) - (F.lin σ (xh i) + F.const σ) ∈ (LinearMap.ker (F.a i)).map (F.lin σ)
      refine Submodule.mem_map.mpr ⟨x - xh i, ?_, ?_⟩
      · simp only [LinearMap.mem_ker, map_sub]
        have hsp := hxh_spec i; dsimp only [evalH] at hi hsp; linarith
      · rw [map_sub, ← hEq]; abel
  have h0 := hseg_to_hyps hseg0
  have h1 := hseg_to_hyps hseg1
  have hp0 := F.countChambers_parity_along_segment hd hz_y0.symm hy₀ hz_reg h0.1 h0.2.1 h0.2.2
  have hp1 := F.countChambers_parity_along_segment hd hz_y1 hz_reg hy₁ h1.1 h1.2.1 h1.2.2
  exact hp0.trans hp1

/-- **Corollary A1 (Surjectivity / Zero Existence for Odd Mod-2 Degree)**:
If `d ≥ 2` and `F.countChambers y₀ % 2 = 1` at some regular value `y₀`, then `F` attains every
target `y* : Fin d → ℝ` (in particular, `∃ x, F.toFun x = 0`). -/
lemma surjective_of_odd_countChambers (F : PAMap d N) (hd : 2 ≤ d)
    {y₀ : Fin d → ℝ} (hy₀ : F.IsRegular y₀) (hodd : F.countChambers y₀ % 2 = 1)
    (y_target : Fin d → ℝ) : ∃ x : Fin d → ℝ, F.toFun x = y_target := by
  -- For every k : ℕ, find regular value `yk` in the box of radius `1 / (k + 1)` around `y_target`!
  have hseq : ∀ k : ℕ, ∃ yk : Fin d → ℝ,
      (∀ j, |yk j - y_target j| < 1 / ((k : ℝ) + 1)) ∧ F.IsRegular yk := by
    intro k
    exact F.exists_regular_in_box (by omega) y_target (by positivity)
  choose yk hyk_dist hyk_reg using hseq
  -- For every k, `countChambers yk` is odd (hence ≥ 1), so `∃ xk, F.toFun xk = yk k`!
  have hex_x : ∀ k : ℕ, ∃ xk : Fin d → ℝ, F.toFun xk = yk k := by
    intro k
    have hpar := F.countChambers_parity_invariant hd hy₀ (hyk_reg k)
    have hpos : 0 < F.countChambers (yk k) := by omega
    unfold countChambers at hpos
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
    obtain ⟨x, _, hFx⟩ := (Finset.mem_filter.mp hσ).2
    exact ⟨x, hFx⟩
  choose xk hxk using hex_x
  -- Sequence `(xk)` is bounded by coercivity, hence lies in a compact closedBall!
  rcases F.coercive with ⟨C, hCpos, K, hcoerc⟩
  let R : ℝ := (‖y_target‖ + 1 + K) / C
  have hxk_ball : ∀ k : ℕ, xk k ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hcoerc (xk k)
    rw [hxk k] at h1
    have hdiff_le : ‖yk k - y_target‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      rw [Real.norm_eq_abs]
      have hlt := hyk_dist k j
      have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact le_of_lt (lt_of_lt_of_le hlt hle1)
    have hyk_norm : ‖yk k‖ ≤ ‖y_target‖ + 1 := by
      have := norm_add_le (yk k - y_target) y_target
      rw [sub_add_cancel] at this; linarith
    exact (le_div_iff₀' hCpos).mpr (by linarith)
  have hcomp : IsCompact (Metric.closedBall (0 : Fin d → ℝ) R) := isCompact_closedBall 0 R
  obtain ⟨x_lim, _, φ, hφ_mono, hx_tendsto⟩ := hcomp.tendsto_subseq hxk_ball
  -- Meanwhile `yk (φ k) → y_target`!
  have hy_tendsto : Filter.Tendsto (fun k => yk (φ k)) Filter.atTop (nhds y_target) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hlt : ‖yk (φ k) - y_target‖ < 1 / ((φ k : ℝ) + 1) := by
      rw [pi_norm_lt_iff (by positivity)]
      intro j
      simpa [Real.norm_eq_abs] using hyk_dist (φ k) j
    have hM_le : M ≤ φ k := le_trans hk (hφ_mono.id_le k)
    have hdiv_le : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hM_le 1)
    linarith
  have hF_tendsto : Filter.Tendsto (fun k => F.toFun (xk (φ k))) Filter.atTop (nhds (F.toFun x_lim)) :=
    (F.continuous_toFun.tendsto x_lim).comp hx_tendsto
  have hF_eq_y : (fun k => F.toFun (xk (φ k))) = (fun k => yk (φ k)) := funext fun k => hxk (φ k)
  rw [hF_eq_y] at hF_tendsto
  exact ⟨x_lim, tendsto_nhds_unique hF_tendsto hy_tendsto⟩

/-- **Universal Local Stability Lemma**:
If every actual preimage `x` of `y*` under `F : PAMap d N` avoids all hyperplanes
(`∀ i, F.evalH i x ≠ 0`) and lies in a chamber with bijective linear part `F.lin σ`,
then the preimages of `y*` form a finite set `S` and for all sufficiently close regular values `y`,
`F.countChambers y = S.card`. -/
lemma countChambers_eq_of_close (F : PAMap d N) (y_star : Fin d → ℝ)
    (hpre_open : ∀ x, F.toFun x = y_star → ∀ i : Fin N, F.evalH i x ≠ 0)
    (hpre_bij : ∀ x, F.toFun x = y_star →
      Function.Bijective (F.lin (fun i => decide (0 < F.evalH i x)))) :
    ∃ (S : Finset (Fin d → ℝ)), (∀ x, x ∈ S ↔ F.toFun x = y_star) ∧
      ∃ δ > 0, ∀ y, F.IsRegular y → ‖y - y_star‖ < δ → F.countChambers y = S.card := by
  let signOf : (Fin d → ℝ) → (Fin N → Bool) := fun x i => decide (0 < F.evalH i x)
  have hmem_open : ∀ x, F.toFun x = y_star → x ∈ F.openReg (signOf x) := by
    intro x hx i
    have hne := hpre_open x hx i
    by_cases hpos : 0 < F.evalH i x
    · simp [signOf, hpos]
    · simp only [signOf, hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne (not_lt.mp hpos) hne
  -- Build finite set of active chambers for y_star:
  let act : Finset (Fin N → Bool) :=
    Finset.univ.filter (fun σ => ∃ x ∈ F.openReg σ, F.toFun x = y_star)
  have hex_sol : ∀ σ, ∃ x : Fin d → ℝ, σ ∈ act → x ∈ F.openReg σ ∧ F.toFun x = y_star := by
    intro σ
    by_cases h : σ ∈ act
    · obtain ⟨x, hx1, hx2⟩ := (Finset.mem_filter.mp h).2
      exact ⟨x, fun _ => ⟨hx1, hx2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose sol hsol using hex_sol
  have hsol_inj : Set.InjOn sol act := by
    intro σ₁ h₁ σ₂ h₂ hEq
    have hs1 := (hsol σ₁ h₁).1
    have hs2 := (hsol σ₂ h₂).1
    rw [hEq] at hs1
    exact F.mem_openReg_unique hs1 (F.openReg_subset_closedReg σ₂ hs2)
  let S : Finset (Fin d → ℝ) := act.image sol
  have hS_mem : ∀ x, x ∈ S ↔ F.toFun x = y_star := by
    intro x
    constructor
    · intro hx; rcases Finset.mem_image.mp hx with ⟨σ, hσ, rfl⟩; exact (hsol σ hσ).2
    · intro hFx
      have hopen := hmem_open x hFx
      have hσ_act : signOf x ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hopen, hFx⟩⟩
      have hbij := hpre_bij x hFx
      have hsol_eq : sol (signOf x) = x := by
        have hs := hsol (signOf x) hσ_act
        have h1 : F.lin (signOf x) (sol (signOf x)) + F.const (signOf x) = y_star := by
          rw [← F.eq_on_region _ _ (F.openReg_subset_closedReg _ hs.1)]; exact hs.2
        have h2 : F.lin (signOf x) x + F.const (signOf x) = y_star := by
          rw [← F.eq_on_region _ _ (F.openReg_subset_closedReg _ hopen)]; exact hFx
        exact hbij.1 (add_right_cancel (h1.trans h2.symm))
      exact Finset.mem_image.mpr ⟨signOf x, hσ_act, hsol_eq⟩
  have hS_card : S.card = act.card := Finset.card_image_of_injOn hsol_inj
  -- Openness of every openReg σ:
  have hopen_isOpen : ∀ σ, IsOpen (F.openReg σ) := by
    intro σ
    have : F.openReg σ = ⋂ i : Fin N, {x | if σ i then 0 < F.evalH i x else F.evalH i x < 0} := by
      ext x; simp [openReg]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    have hcont : Continuous (fun x => F.evalH i x) :=
      (F.a i).continuous_of_finiteDimensional.add continuous_const
    cases hs : σ i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact isOpen_lt hcont continuous_const
    · exact isOpen_lt continuous_const hcont
  -- Part 1: For each σ ∈ act, ∃ δ_σ > 0 so that for ‖y - y_star‖ < δ_σ, ∃ x ∈ openReg σ, F x = y!
  have hδ_in : ∀ σ : Fin N → Bool, ∃ δ > 0, σ ∈ act → ∀ y, ‖y - y_star‖ < δ →
      ∃ x ∈ F.openReg σ, F.toFun x = y := by
    intro σ
    by_cases hσ : σ ∈ act
    · have hs := hsol σ hσ
      have hsign : signOf (sol σ) = σ :=
        F.mem_openReg_unique (hmem_open (sol σ) hs.2) (F.openReg_subset_closedReg σ hs.1)
      have hbij : Function.Bijective (F.lin σ) := hsign ▸ hpre_bij (sol σ) hs.2
      let eL : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofBijective (F.lin σ) hbij
      let g : (Fin d → ℝ) → (Fin d → ℝ) := fun y => eL.symm (y - F.const σ)
      have hg_cont : Continuous g :=
        eL.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
      have hg_star : g y_star = sol σ := by
        apply hbij.1
        have h1 : F.lin σ (g y_star) + F.const σ = y_star := by
          change eL (eL.symm (y_star - F.const σ)) + F.const σ = y_star
          rw [eL.apply_symm_apply]; abel
        have h2 : F.lin σ (sol σ) + F.const σ = y_star := by
          rw [← F.eq_on_region σ _ (F.openReg_subset_closedReg σ hs.1)]; exact hs.2
        exact add_right_cancel (h1.trans h2.symm)
      have hnhds : F.openReg σ ∈ nhds (g y_star) := (hopen_isOpen σ).mem_nhds (hg_star ▸ hs.1)
      have hpre_nhds : g ⁻¹' F.openReg σ ∈ nhds y_star := hg_cont.continuousAt hnhds
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hpre_nhds
      refine ⟨δ, hδ_pos, fun _ y hy => ⟨g y, ?_, ?_⟩⟩
      · exact hδ_ball (by rwa [Metric.mem_ball, dist_eq_norm])
      · have hopen_y : g y ∈ F.openReg σ := hδ_ball (by rwa [Metric.mem_ball, dist_eq_norm])
        rw [F.eq_on_region σ _ (F.openReg_subset_closedReg σ hopen_y)]
        change eL (eL.symm (y - F.const σ)) + F.const σ = y
        rw [eL.apply_symm_apply]; abel
    · exact ⟨1, zero_lt_one, fun h => absurd h hσ⟩
  choose δin hδin_pos hδin_ok using hδ_in
  -- Part 2: ∃ δ_out > 0 so that for ‖y - y_star‖ < δ_out, every x with F x = y lies in ⋃_{σ ∈ act} openReg σ!
  have hδ_out : ∃ δ > 0, ∀ y, ‖y - y_star‖ < δ → ∀ x, F.toFun x = y → ∃ σ ∈ act, x ∈ F.openReg σ := by
    by_contra hno
    push Not at hno
    have hseq : ∀ k : ℕ, ∃ y x, ‖y - y_star‖ < 1 / ((k : ℝ) + 1) ∧ F.toFun x = y ∧
        ∀ σ ∈ act, x ∉ F.openReg σ := by
      intro k
      obtain ⟨y, hy_lt, x, hFx, hout⟩ := hno (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨y, x, hy_lt, hFx, hout⟩
    choose yk xk hyk_lt hxk_eq hxk_out using hseq
    rcases F.coercive with ⟨C, hCpos, K, hcoerc⟩
    let R : ℝ := (‖y_star‖ + 1 + K) / C
    have hball : ∀ k : ℕ, xk k ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := hcoerc (xk k); rw [hxk_eq k] at h1
      have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hy_norm : ‖yk k‖ ≤ ‖y_star‖ + 1 := by
        have := norm_add_le (yk k - y_star) y_star
        rw [sub_add_cancel] at this; linarith [hyk_lt k]
      exact (le_div_iff₀' hCpos).mpr (by linarith)
    obtain ⟨x_lim, _, φ, hφ_mono, hx_tendsto⟩ := (isCompact_closedBall (0 : Fin d → ℝ) R).tendsto_subseq hball
    have hy_tendsto : Filter.Tendsto (fun k => yk (φ k)) Filter.atTop (nhds y_star) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨M, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hM_le : M ≤ φ k := le_trans hk (hφ_mono.id_le k)
      have hdiv_le : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hM_le 1)
      linarith [hyk_lt (φ k)]
    have hF_tendsto : Filter.Tendsto (fun k => F.toFun (xk (φ k))) Filter.atTop (nhds (F.toFun x_lim)) :=
      (F.continuous_toFun.tendsto x_lim).comp hx_tendsto
    have hF_eq : (fun k => F.toFun (xk (φ k))) = (fun k => yk (φ k)) := funext fun k => hxk_eq (φ k)
    rw [hF_eq] at hF_tendsto
    have hlim_eq : F.toFun x_lim = y_star := tendsto_nhds_unique hF_tendsto hy_tendsto
    let σ₀ := signOf x_lim
    have hσ₀_open : x_lim ∈ F.openReg σ₀ := hmem_open x_lim hlim_eq
    have hσ₀_act : σ₀ ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x_lim, hσ₀_open, hlim_eq⟩⟩
    have hev : ∀ᶠ k in Filter.atTop, xk (φ k) ∈ F.openReg σ₀ :=
      hx_tendsto ((hopen_isOpen σ₀).mem_nhds hσ₀_open)
    obtain ⟨k0, hk0⟩ := hev.exists
    exact hxk_out (φ k0) σ₀ hσ₀_act hk0
  obtain ⟨δout, hδout_pos, hδout_ok⟩ := hδ_out
  let s_δ : Finset ℝ := insert δout (Finset.univ.image δin)
  let δ : ℝ := s_δ.min' (Finset.insert_nonempty δout _)
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_min'_iff _ _).mpr fun r hr => ?_
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hδout_pos
    · rcases Finset.mem_image.mp hr' with ⟨σ, _, rfl⟩; exact hδin_pos σ
  refine ⟨S, hS_mem, δ, hδ_pos, fun y _ hy_lt => ?_⟩
  rw [hS_card]
  unfold countChambers
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, act]
  constructor
  · rintro ⟨x, hx_open, hFx⟩
    have hle_out : δ ≤ δout := Finset.min'_le s_δ δout (Finset.mem_insert_self δout _)
    obtain ⟨σ', hσ'_act, hx_open'⟩ := hδout_ok y (lt_of_lt_of_le hy_lt hle_out) x hFx
    have hEq : σ = σ' := F.mem_openReg_unique hx_open (F.openReg_subset_closedReg σ' hx_open')
    rw [hEq]
    exact (Finset.mem_filter.mp hσ'_act).2
  · intro hσ_ex
    have hσ_act : σ ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ_ex⟩
    have hle_in : δ ≤ δin σ :=
      Finset.min'_le s_δ (δin σ) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩))
    exact hδin_ok σ hσ_act y (lt_of_lt_of_le hy_lt hle_in)

end PAMap

/-- Continuous positively-homogeneous maps on `Fin d → ℝ` vanishing only at `0` are coercive. -/
lemma coercive_of_homog_zero_only {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    (hcont : Continuous f) (hhomog : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t • f x)
    (hzero : ∀ x, f x = 0 → x = 0) :
    ∃ C > 0, ∀ x, C * ‖x‖ ≤ ‖f x‖ := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun x => ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, norm_zero, mul_zero]; exact norm_nonneg _
  · let S : Set (Fin d → ℝ) := {x | ‖x‖ = 1}
    have hS_ne : S.Nonempty := by
      let e0 : Fin d → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1
      refine ⟨e0, ?_⟩
      simp [S, e0, Pi.norm_single]
    have hS_closed : IsClosed S := isClosed_eq continuous_norm continuous_const
    have hS_sub : S ⊆ Metric.closedBall (0 : Fin d → ℝ) 1 := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hx
    have hS_comp : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hS_closed hS_sub
    obtain ⟨x_min, hx_min_S, hx_min⟩ :=
      hS_comp.exists_isMinOn hS_ne (continuous_norm.comp hcont).continuousOn
    have hx_ne : x_min ≠ 0 := by
      intro h0; have : ‖x_min‖ = 1 := hx_min_S; rw [h0, norm_zero] at this; norm_num at this
    have hC_pos : 0 < ‖f x_min‖ := norm_pos_iff.mpr fun h0 => hx_ne (hzero x_min h0)
    refine ⟨‖f x_min‖, hC_pos, fun x => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : Fin d → ℝ := ‖x‖⁻¹ • x
      have hu_S : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ (ne_of_gt hxn_pos)]
      have hle : ‖f x_min‖ ≤ ‖f u‖ := hx_min hu_S
      have hfu : ‖f u‖ = ‖x‖⁻¹ * ‖f x‖ := by
        dsimp only [u]
        rw [hhomog ‖x‖⁻¹ (le_of_lt (inv_pos.mpr hxn_pos)) x, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hxn_pos)]
      rw [hfu] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hxn_pos)
      rw [mul_right_comm, inv_mul_cancel₀ (ne_of_gt hxn_pos), one_mul] at hmul
      exact hmul

/-- Deduplicate a finite family of affine functionals `(a₀ k, c₀ k)` into pairwise-distinct
nonzero hyperplanes `(a i, c i)` (`i : Fin N`) such that every nonzero `(a₀ k, c₀ k)` is a
nonzero scalar multiple of a unique `(a i, c i)`. -/
lemma dedup_affine_forms {d M : ℕ}
    (a₀ : Fin M → ((Fin d → ℝ) →ₗ[ℝ] ℝ)) (c₀ : Fin M → ℝ) :
    ∃ (N : ℕ) (a : Fin N → ((Fin d → ℝ) →ₗ[ℝ] ℝ)) (c : Fin N → ℝ),
      (∀ i, a i ≠ 0) ∧
      (∀ i j, i ≠ j → {x : Fin d → ℝ | a i x + c i = 0} ≠ {x | a j x + c j = 0}) ∧
      (∀ i, ∃ k : Fin M, a i = a₀ k ∧ c i = c₀ k) ∧
      (∀ k : Fin M, a₀ k ≠ 0 → ∃ (i : Fin N) (t : ℝ), t ≠ 0 ∧ a₀ k = t • a i ∧ c₀ k = t * c i) := by
  let nz : Finset (Fin M) := Finset.univ.filter (fun k => a₀ k ≠ 0)
  let H : Fin M → Set (Fin d → ℝ) := fun k => {x | a₀ k x + c₀ k = 0}
  let S : Finset (Set (Fin d → ℝ)) := nz.image H
  let N : ℕ := S.card
  let e : Fin N ≃ S := (Fintype.equivFinOfCardEq (by simp [N])).symm
  have hrep : ∀ i : Fin N, ∃ k ∈ nz, H k = (e i).1 := fun i => Finset.mem_image.mp (e i).2
  choose rep hrep_mem hrep_eq using hrep
  refine ⟨N, fun i => a₀ (rep i), fun i => c₀ (rep i), ?_, ?_, ?_, ?_⟩
  · intro i; exact (Finset.mem_filter.mp (hrep_mem i)).2
  · intro i j hij hEq
    apply hij
    apply e.injective
    apply Subtype.ext
    rw [← hrep_eq i, ← hrep_eq j]
    exact hEq
  · intro i; exact ⟨rep i, rfl, rfl⟩
  · intro k hk_ne
    have hk_nz : k ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩
    have hHk_S : H k ∈ S := Finset.mem_image.mpr ⟨k, hk_nz, rfl⟩
    let i : Fin N := e.symm ⟨H k, hHk_S⟩
    have hH_eq : H k = H (rep i) := by
      rw [hrep_eq i]; simp [i]
    have hai_ne : a₀ (rep i) ≠ 0 := (Finset.mem_filter.mp (hrep_mem i)).2
    -- Pick a vector `v` with `a₀ (rep i) v ≠ 0` and a point `x₀ ∈ H (rep i)`!
    have hex_v : ∃ v : Fin d → ℝ, a₀ (rep i) v ≠ 0 := by
      by_contra h; push Not at h; exact hai_ne (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hex_v
    let x₀ : Fin d → ℝ := (-(c₀ (rep i)) / a₀ (rep i) v) • v
    have hx₀_i : x₀ ∈ H (rep i) := by
      simp only [H, Set.mem_ofPred_eq, x₀, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ hv]; ring
    have hx₀_k : x₀ ∈ H k := hH_eq ▸ hx₀_i
    have hker_eq : ∀ u : Fin d → ℝ, a₀ (rep i) u = 0 → a₀ k u = 0 := by
      intro u hu
      have h1 : x₀ + u ∈ H (rep i) := by
        simp only [H, Set.mem_ofPred_eq, map_add, hu, add_zero]
        exact hx₀_i
      have h2 : x₀ + u ∈ H k := hH_eq ▸ h1
      simp only [H, Set.mem_ofPred_eq, map_add] at h2 hx₀_k
      linarith
    let t : ℝ := a₀ k v / a₀ (rep i) v
    have ht_ne : t ≠ 0 := by
      intro ht0
      have hak_v : a₀ k v = 0 := by
        have := (div_eq_zero_iff.mp ht0).resolve_right hv
        exact this
      -- Then `a₀ k = 0` everywhere, contradicting `hk_ne`!
      apply hk_ne
      apply LinearMap.ext; intro u
      let w : Fin d → ℝ := u - (a₀ (rep i) u / a₀ (rep i) v) • v
      have hw_ker : a₀ (rep i) w = 0 := by
        simp only [w, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
      have hkw : a₀ k w = 0 := hker_eq w hw_ker
      simp only [w, map_sub, map_smul, smul_eq_mul, hak_v, mul_zero, sub_zero] at hkw
      exact hkw
    refine ⟨i, t, ht_ne, ?_, ?_⟩
    · apply LinearMap.ext; intro u
      let w : Fin d → ℝ := u - (a₀ (rep i) u / a₀ (rep i) v) • v
      have hw_ker : a₀ (rep i) w = 0 := by
        simp only [w, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
      have hkw : a₀ k w = 0 := hker_eq w hw_ker
      simp only [w, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hkw
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [hkw]; dsimp only [t]; field_simp [hv]
    · simp only [H, Set.mem_ofPred_eq] at hx₀_i hx₀_k
      have h1 : a₀ k x₀ = t * a₀ (rep i) x₀ := by
        -- Use `a₀ k = t • a₀ (rep i)` proven via `w`!
        let w : Fin d → ℝ := x₀ - (a₀ (rep i) x₀ / a₀ (rep i) v) • v
        have hw_ker : a₀ (rep i) w = 0 := by
          simp only [w, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
        have hkw : a₀ k w = 0 := hker_eq w hw_ker
        simp only [w, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hkw
        rw [hkw]; dsimp only [t]; field_simp [hv]
      dsimp only; linear_combination hx₀_k - t * hx₀_i - h1

/-- An odd, positively-homogeneous piecewise-linear map `M : (Fin d → ℝ) → (Fin d → ℝ)`
vanishing only at `0`, packaged as a `PAMap` with central hyperplanes (`c = 0`, `const = 0`). -/
structure OddPL (d : ℕ) where
  N : ℕ
  pa : PAMap d N
  c_zero : ∀ i, pa.c i = 0
  const_zero : ∀ σ, pa.const σ = 0
  homog : ∀ (t : ℝ), 0 ≤ t → ∀ x, pa.toFun (t • x) = t • pa.toFun x
  odd : ∀ x, pa.toFun (-x) = -pa.toFun x
  zero_only : ∀ x, pa.toFun x = 0 → x = 0

namespace OddPL

/-- Post-composition of an `OddPL d` with a linear equivalence `P : ℝ^d ≃ₗ[ℝ] ℝ^d`. -/
def postComp {d : ℕ} (M : OddPL d) (P : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : OddPL d where
  N := M.N
  pa :=
    { a := M.pa.a
      c := M.pa.c
      a_ne := M.pa.a_ne
      hyp_distinct := M.pa.hyp_distinct
      toFun := fun x => P (M.pa.toFun x)
      continuous_toFun := P.toLinearMap.continuous_of_finiteDimensional.comp M.pa.continuous_toFun
      coercive := by
        obtain ⟨C, hC, hle⟩ := coercive_of_homog_zero_only (fun x => P (M.pa.toFun x))
          (P.toLinearMap.continuous_of_finiteDimensional.comp M.pa.continuous_toFun)
          (fun t ht x => by rw [M.homog t ht x, map_smul])
          (fun x hx => M.zero_only x (P.injective (by simpa using hx)))
        exact ⟨C, hC, 0, fun x => by linarith [hle x]⟩
      lin := fun σ => P.toLinearMap.comp (M.pa.lin σ)
      const := fun _ => 0
      eq_on_region := fun σ x hx => by
        have h1 := M.pa.eq_on_region σ x hx
        rw [M.const_zero σ, add_zero] at h1
        simp [h1] }
  c_zero := M.c_zero
  const_zero := fun _ => rfl
  homog := fun t ht x => by simp [M.homog t ht x]
  odd := fun x => by simp [M.odd x]
  zero_only := fun x hx => M.zero_only x (P.injective (by simpa using hx))

/-- Existence of a linear equivalence mapping any nonzero vector `u : Fin (d + 1) → ℝ`
to `e_last := Pi.single (Fin.last d) 1`. -/
lemma exists_linearEquiv_to_last {d : ℕ} {u : Fin (d + 1) → ℝ} (hu : u ≠ 0) :
    ∃ P : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ),
      P u = Pi.single (Fin.last d) 1 := by
  let L : Submodule ℝ (Fin (d + 1) → ℝ) := Submodule.span ℝ {u}
  obtain ⟨V, hcompl⟩ := Submodule.exists_isCompl L
  have hL_dim : Module.finrank ℝ L = 1 := finrank_span_singleton hu
  have hV_dim : Module.finrank ℝ V = d := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L V
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot,
        Module.finrank_fin_fun] at hsum
    omega
  let eV : V ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq V (Fin d → ℝ) (by rw [hV_dim, Module.finrank_fin_fun])
  let projL : (Fin (d + 1) → ℝ) →ₗ[ℝ] L := Submodule.projectionOnto L V hcompl
  let projV : (Fin (d + 1) → ℝ) →ₗ[ℝ] V := Submodule.projectionOnto V L hcompl.symm
  -- Coordinate along `u` on `L`: since `u ≠ 0`, pick coordinate `j0` with `u j0 ≠ 0`!
  have hex_j : ∃ j : Fin (d + 1), u j ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨j0, hj0⟩ := hex_j
  let coordL : L →ₗ[ℝ] ℝ := (u j0)⁻¹ • ((LinearMap.proj j0).comp L.subtype)
  have hcoordL_u : coordL ⟨u, Submodule.subset_span rfl⟩ = 1 := by
    simp [coordL, inv_mul_cancel₀ hj0]
  let f : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun x => Fin.snoc (eV (projV x)) (coordL (projL x))
      map_add' := fun x y => by
        ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      map_smul' := fun r x => by
        ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hfx : f x = 0 := LinearMap.mem_ker.mp hx
    have hV0 : projV x = 0 := by
      apply eV.injective
      ext i
      have := congrFun hfx (Fin.castSucc i)
      simpa [f, Fin.snoc_castSucc] using this
    have hL0 : projL x = 0 := by
      have hc0 : coordL (projL x) = 0 := by
        have := congrFun hfx (Fin.last d)
        simpa [f, Fin.snoc_last] using this
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (projL x).2
      have hEq : (projL x) = t • (⟨u, Submodule.subset_span rfl⟩ : L) := Subtype.ext ht.symm
      rw [hEq, map_smul, hcoordL_u, smul_eq_mul, mul_one] at hc0
      rw [hEq, hc0, zero_smul]
    have hx_split : x = (projL x : Fin (d + 1) → ℝ) + (projV x : Fin (d + 1) → ℝ) := by
      have hmem_sup : x ∈ L ⊔ V := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hmem_sup with ⟨l, hl, v, hv, rfl⟩
      have h1 : projL (l + v) = ⟨l, hl⟩ := by
        rw [map_add, Submodule.projectionOnto_apply_left hcompl ⟨l, hl⟩,
            Submodule.projectionOnto_apply_right hcompl ⟨v, hv⟩, add_zero]
      have h2 : projV (l + v) = ⟨v, hv⟩ := by
        rw [map_add, Submodule.projectionOnto_apply_right hcompl.symm ⟨l, hl⟩,
            Submodule.projectionOnto_apply_left hcompl.symm ⟨v, hv⟩, zero_add]
      rw [h1, h2]
    rw [hx_split, hL0, hV0]; simp
  have hf_bij : Function.Bijective f := ⟨hf_inj, LinearMap.injective_iff_surjective.mp hf_inj⟩
  refine ⟨LinearEquiv.ofBijective f hf_bij, ?_⟩
  change f u = Pi.single (Fin.last d) 1
  ext k
  have hpL : projL u = ⟨u, Submodule.subset_span rfl⟩ :=
    Submodule.projectionOnto_apply_left hcompl ⟨u, Submodule.subset_span rfl⟩
  have hpV : projV u = 0 :=
    Submodule.projectionOnto_apply_right hcompl.symm ⟨u, Submodule.subset_span rfl⟩
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [f, hpL, hcoordL_u, Fin.snoc_last]
  · simp [f, hpV, Fin.snoc_castSucc]

/-- **Theorem C (Inductive Piecewise-Linear Borsuk-Ulam Mod-2 Parity)**:
Every odd, positively-homogeneous piecewise-linear map `M : OddPL d` (`d ≥ 1`) vanishing only at `0`
has odd preimage count `M.pa.countChambers y % 2 = 1` at every regular value `y`. -/
theorem countChambers_odd : ∀ (d : ℕ), 1 ≤ d → ∀ (M : OddPL d) (y : Fin d → ℝ),
    M.pa.IsRegular y → M.pa.countChambers y % 2 = 1 := by
  intro d
  induction d with
  | zero => intro h0; omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · -- Base case `d + 1 = 1`!
      subst hd0
      intro _ M y hy
      let e0 : Fin 1 → ℝ := fun _ => 1
      have hlin_all : ∀ x : Fin 1 → ℝ, M.pa.toFun x = (x 0) • M.pa.toFun e0 := by
        intro x
        have hx_eq : x = (x 0) • e0 := by ext i; fin_cases i; simp [e0]
        by_cases h0 : 0 ≤ x 0
        · conv_lhs => rw [hx_eq]
          exact M.homog (x 0) h0 e0
        · push Not at h0
          have hneg : -x = (-x 0) • e0 := by ext i; fin_cases i; simp [e0]
          have h1 : M.pa.toFun (-x) = (-x 0) • M.pa.toFun e0 := by
            rw [hneg]; exact M.homog (-x 0) (by linarith) e0
          rw [M.odd x, neg_smul] at h1
          have := congrArg Neg.neg h1
          simpa using this
      let c : ℝ := M.pa.toFun e0 0
      have hc_ne : c ≠ 0 := by
        intro hc0
        have hf0 : M.pa.toFun e0 = 0 := by ext i; fin_cases i; exact hc0
        have he0 : e0 = 0 := M.zero_only e0 hf0
        have := congrFun he0 0
        simp [e0] at this
      obtain ⟨S, hS_mem, hS_card⟩ := M.pa.card_preimage_eq_countChambers hy
      have hS_sing : S = {fun _ => y 0 / c} := by
        ext x
        rw [hS_mem, Finset.mem_singleton]
        constructor
        · intro hFx
          rw [hlin_all x] at hFx
          have h0 := congrFun hFx 0
          simp only [Pi.smul_apply, smul_eq_mul] at h0
          ext i; fin_cases i
          exact eq_div_of_mul_eq hc_ne h0
        · rintro rfl
          rw [hlin_all]
          ext i; fin_cases i
          simp only [Pi.smul_apply, smul_eq_mul]
          exact div_mul_cancel₀ (y 0) hc_ne
      rw [← hS_card, hS_sing, Finset.card_singleton]
    · -- Inductive step `d + 1` with `1 ≤ d` (so `2 ≤ d + 1`)!
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hd2 : 2 ≤ d + 1 := by omega
      intro _ M y_orig hy_orig
      -- Step 1: Pick a nonzero regular value `u` of `M.pa` near `e_last`!
      let eLast : Fin (d + 1) → ℝ := Pi.single (Fin.last d) 1
      obtain ⟨u, hu_box, hu_reg⟩ := M.pa.exists_regular_in_box (by omega) eLast (by norm_num : (0 : ℝ) < 1 / 2)
      have hu_ne : u ≠ 0 := by
        intro hu0
        have h := hu_box (Fin.last d)
        rw [hu0] at h
        simp [eLast] at h
        norm_num at h
      -- By Theorem A, suffices to prove `M.pa.countChambers u % 2 = 1`!
      rw [M.pa.countChambers_parity_invariant hd2 hy_orig hu_reg]
      -- Step 2: Rotate `u` to `eLast` via linear equiv `P`, forming `M₁ := M.postComp P`!
      obtain ⟨P, hPu⟩ := exists_linearEquiv_to_last hu_ne
      let M₁ : OddPL (d + 1) := M.postComp P
      have hM₁_reg : M₁.pa.IsRegular eLast := by
        refine ⟨fun σ hnb x hEq => ?_, fun σ i x hx0 hEq => ?_⟩
        · have hnb' : ¬ Function.Bijective (M.pa.lin σ) := fun hb =>
            hnb (P.bijective.comp hb)
          apply hu_reg.1 σ hnb' x
          rw [M.const_zero σ, add_zero]
          apply P.injective
          rw [hPu]
          simpa [M₁, postComp] using hEq
        · apply hu_reg.2 σ i x hx0
          rw [M.const_zero σ, add_zero]
          apply P.injective
          rw [hPu]
          simpa [M₁, postComp] using hEq
      have hM₁_count : M₁.pa.countChambers eLast = M.pa.countChambers u := by
        obtain ⟨S1, hS1_mem, hS1_card⟩ := M₁.pa.card_preimage_eq_countChambers hM₁_reg
        obtain ⟨S0, hS0_mem, hS0_card⟩ := M.pa.card_preimage_eq_countChambers hu_reg
        have hEq : S1 = S0 := by
          ext x
          rw [hS1_mem, hS0_mem]
          change P (M.pa.toFun x) = eLast ↔ M.pa.toFun x = u
          dsimp only [eLast]; rw [← hPu]
          exact P.injective.eq_iff
        rw [← hS1_card, ← hS0_card, hEq]
      rw [← hM₁_count]
      -- Step 3: Pick a generic linear functional `ℓ(x) = ∑ j, w j * x j` avoiding `S_+` and all `a i`!
      obtain ⟨S_plus, hSp_mem, hSp_card⟩ := M₁.pa.card_preimage_eq_countChambers hM₁_reg
      -- Represent `a i` as a vector `aVec i : Fin (d + 1) → ℝ`!
      let aVec : Fin M₁.N → (Fin (d + 1) → ℝ) := fun i j => M₁.pa.a i (Pi.single j 1)
      let idxW : Finset ((Fin (d + 1) → ℝ) ⊕ Fin M₁.N ⊕ Unit) :=
        (S_plus.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        (Finset.univ.map ⟨fun i => Sum.inr (Sum.inl i), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩) ∪
        {Sum.inr (Sum.inr ())}
      let pW : ((Fin (d + 1) → ℝ) ⊕ Fin M₁.N ⊕ Unit) → (Fin (d + 1) → ℝ) := fun _ => 0
      let dotWith : (Fin (d + 1) → ℝ) → ((Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) := fun x =>
        { toFun := fun w => ∑ j : Fin (d + 1), w j * x j
          map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r a => by simp [mul_assoc, Finset.mul_sum] }
      let SW : ((Fin (d + 1) → ℝ) ⊕ Fin M₁.N ⊕ Unit) → Submodule ℝ (Fin (d + 1) → ℝ) := fun u =>
        match u with
        | Sum.inl x => LinearMap.ker (dotWith x)
        | Sum.inr (Sum.inl i) => Submodule.span ℝ {aVec i}
        | Sum.inr (Sum.inr ()) => ⊥
      have hSW_dim : ∀ u ∈ idxW, Module.finrank ℝ (SW u) < d + 1 := by
        intro u hu
        simp only [idxW, Finset.mem_union, Finset.mem_map, Finset.mem_singleton,
          Function.Embedding.coeFn_mk] at hu
        rcases hu with ((⟨x, hx, rfl⟩ | ⟨i, _, rfl⟩) | rfl)
        · have hx_ne : x ≠ 0 := by
            intro hx0
            have hFx : M₁.pa.toFun 0 = eLast := hx0 ▸ (hSp_mem x).mp hx
            have h0 : M₁.pa.toFun 0 = 0 := by
              have := M₁.homog 0 (le_refl 0) 0; simpa using this
            rw [h0] at hFx
            have := congrFun hFx (Fin.last d); simp [eLast] at this
          let φx := dotWith x
          have hφ_ne : φx ≠ 0 := by
            intro h0
            have hex_j : ∃ j, x j ≠ 0 := by by_contra h; push Not at h; exact hx_ne (funext h)
            obtain ⟨j, hj⟩ := hex_j
            have hv : φx (Pi.single j 1) = 0 := by rw [h0]; rfl
            simp [φx, dotWith, Pi.single_apply] at hv
            exact hj hv
          have hr_ne : LinearMap.range φx ≠ ⊥ := by
            intro hbot; apply hφ_ne; apply LinearMap.ext; intro w
            have : φx w ∈ LinearMap.range φx := ⟨w, rfl⟩; rw [hbot] at this; exact this
          have hr_pos : 0 < Module.finrank ℝ (LinearMap.range φx) := by
            obtain ⟨b, hb1, hb2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr_ne
            exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨b, hb1⟩, fun h => hb2 (congrArg Subtype.val h)⟩
          have hrn := LinearMap.finrank_range_add_finrank_ker φx
          rw [Module.finrank_fin_fun] at hrn
          change Module.finrank ℝ (LinearMap.ker φx) < d + 1
          omega
        · change Module.finrank ℝ (Submodule.span ℝ ({aVec i} : Set (Fin (d + 1) → ℝ))) < d + 1
          have hle : Module.finrank ℝ (Submodule.span ℝ ({aVec i} : Set (Fin (d + 1) → ℝ))) ≤ 1 :=
            (finrank_span_le_card (R := ℝ) ({aVec i} : Set (Fin (d + 1) → ℝ))).trans (by simp)
          omega
        · change Module.finrank ℝ (⊥ : Submodule ℝ (Fin (d + 1) → ℝ)) < d + 1
          simp
      obtain ⟨w, _, hw_avoids⟩ := exists_box_not_mem_proper_affine idxW pW SW hSW_dim 0 zero_lt_one
      let ell : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x => ∑ j : Fin (d + 1), w j * x j
          map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r a => by simp [mul_left_comm, Finset.mul_sum] }
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hmem : Sum.inr (Sum.inr ()) ∈ idxW := by simp [idxW]
        exact hw_avoids _ hmem (by simp [pW, SW, hw0])
      have hell_ne : ell ≠ 0 := by
        intro h0
        have hex_j : ∃ j, w j ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
        obtain ⟨j, hj⟩ := hex_j
        have hv : ell (Pi.single j 1) = 0 := by rw [h0]; rfl
        simp [ell, Pi.single_apply] at hv
        exact hj hv
      have hell_Sp : ∀ x ∈ S_plus, ell x ≠ 0 := by
        intro x hx h0
        have hmem : Sum.inl x ∈ idxW := by
          simp only [idxW, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          left; left; exact ⟨x, hx, rfl⟩
        exact hw_avoids _ hmem (by simpa [pW, SW, dotWith, ell] using h0)
      have hker_ell_ne : ∀ i : Fin M₁.N, LinearMap.ker ell ≠ LinearMap.ker (M₁.pa.a i) := by
        intro i hEq
        -- If `ker ell = ker (a i)`, then `w` is a scalar multiple of `aVec i`, contradicting `hw_avoids`!
        have hai_ne : M₁.pa.a i ≠ 0 := M₁.pa.a_ne i
        have hex_v : ∃ v, M₁.pa.a i v ≠ 0 := by by_contra h; push Not at h; exact hai_ne (LinearMap.ext h)
        obtain ⟨v, hv⟩ := hex_v
        let t : ℝ := ell v / M₁.pa.a i v
        have hw_eq : w = t • aVec i := by
          ext j
          let u : Fin (d + 1) → ℝ := Pi.single j 1 - (M₁.pa.a i (Pi.single j 1) / M₁.pa.a i v) • v
          have hu_ker : u ∈ LinearMap.ker (M₁.pa.a i) := by
            simp [u, div_mul_cancel₀ _ hv]
          rw [← hEq] at hu_ker
          have h0 : ell u = 0 := LinearMap.mem_ker.mp hu_ker
          simp only [u, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
          have h1 : ell (Pi.single j 1) = w j := by simp [ell, Pi.single_apply]
          rw [h1] at h0
          change w j = t * M₁.pa.a i (Pi.single j 1)
          rw [h0]; dsimp only [t]; field_simp [hv]
        have hmem : Sum.inr (Sum.inl i) ∈ idxW := by
          simp only [idxW, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          left; right; exact ⟨i, Finset.mem_univ i, rfl⟩
        exact hw_avoids _ hmem (by
          change w - 0 ∈ Submodule.span ℝ {aVec i}
          rw [sub_zero, hw_eq]
          exact Submodule.smul_mem _ t (Submodule.subset_span rfl))
      -- Step 4: Build `M' : OddPL (d + 1)` replacing last coordinate of `M₁` with `ell`!
      let replaceLast : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
        { toFun := fun v k => v (Fin.castSucc k)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let snocMap : ((Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)) →
          ((Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)) := fun L =>
        { toFun := fun x => Fin.snoc (fun k => L x (Fin.castSucc k)) (ell x)
          map_add' := fun a b => by
            ext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
          map_smul' := fun r a => by
            ext k; refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
      let toFun' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
        fun x => Fin.snoc (fun k => M₁.pa.toFun x (Fin.castSucc k)) (ell x)
      have hcont' : Continuous toFun' := by
        rw [continuous_pi_iff]
        intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp only [toFun', Fin.snoc_last]; exact ell.continuous_of_finiteDimensional
        · simp only [toFun', Fin.snoc_castSucc]
          exact (continuous_apply (Fin.castSucc j)).comp M₁.pa.continuous_toFun
      have hhomog' : ∀ t : ℝ, 0 ≤ t → ∀ x, toFun' (t • x) = t • toFun' x := by
        intro t ht x; ext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [toFun', Fin.snoc_last]
        · simp [toFun', Fin.snoc_castSucc, M₁.homog t ht x]
      have hodd' : ∀ x, toFun' (-x) = -toFun' x := by
        intro x; ext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [toFun', Fin.snoc_last]
        · simp [toFun', Fin.snoc_castSucc, M₁.odd x]
      -- Key ray characterization: any `x ≠ 0` with `∀ k < d, M₁ x k = 0` is `t • x₀` for `x₀ ∈ S_plus`!
      have hray_char : ∀ x : Fin (d + 1) → ℝ, x ≠ 0 →
          (∀ k : Fin d, M₁.pa.toFun x (Fin.castSucc k) = 0) →
          ∃ x₀ ∈ S_plus, ∃ s : ℝ, s ≠ 0 ∧ x = s • x₀ := by
        intro x hx_ne hfirst
        have hM1_ne : M₁.pa.toFun x ≠ 0 := fun h0 => hx_ne (M₁.zero_only x h0)
        let s : ℝ := M₁.pa.toFun x (Fin.last d)
        have hs_ne : s ≠ 0 := by
          intro hs0; apply hM1_ne; ext k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · exact hs0
          · exact hfirst j
        rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
        · let x₀ : Fin (d + 1) → ℝ := (-s)⁻¹ • (-x)
          have hx₀_S : x₀ ∈ S_plus := by
            rw [hSp_mem]
            dsimp only [x₀]
            rw [M₁.homog (-s)⁻¹ (le_of_lt (inv_pos.mpr (by linarith))) (-x), M₁.odd x]
            ext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, eLast, Pi.single_eq_same]
              change (-s)⁻¹ * (-s) = 1
              exact inv_mul_cancel₀ (by linarith)
            · simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hfirst j, neg_zero, mul_zero,
                eLast, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
          refine ⟨x₀, hx₀_S, s, hs_ne, ?_⟩
          dsimp only [x₀]
          have h1 : s • (-s)⁻¹ • (-x) = (s * (-s)⁻¹) • (-x) := smul_smul _ _ _
          rw [h1]
          have h2 : s * (-s)⁻¹ = -1 := by field_simp [hs_ne]
          rw [h2, neg_smul, one_smul, neg_neg]
        · let x₀ : Fin (d + 1) → ℝ := s⁻¹ • x
          have hx₀_S : x₀ ∈ S_plus := by
            rw [hSp_mem]
            dsimp only [x₀]
            rw [M₁.homog s⁻¹ (le_of_lt (inv_pos.mpr hs_pos)) x]
            ext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp only [Pi.smul_apply, smul_eq_mul, eLast, Pi.single_eq_same]
              exact inv_mul_cancel₀ (ne_of_gt hs_pos)
            · simp only [Pi.smul_apply, smul_eq_mul, hfirst j, mul_zero,
                eLast, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
          refine ⟨x₀, hx₀_S, s, hs_ne, ?_⟩
          dsimp only [x₀]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hs_pos), one_smul]
      have hzero' : ∀ x, toFun' x = 0 → x = 0 := by
        intro x hx
        by_contra hx_ne
        have hfirst : ∀ k : Fin d, M₁.pa.toFun x (Fin.castSucc k) = 0 := fun k => by
          have := congrFun hx (Fin.castSucc k); simpa [toFun', Fin.snoc_castSucc] using this
        have hell0 : ell x = 0 := by
          have := congrFun hx (Fin.last d); simpa [toFun', Fin.snoc_last] using this
        obtain ⟨x₀, hx₀_S, s, hs_ne, rfl⟩ := hray_char x hx_ne hfirst
        rw [map_smul, smul_eq_mul] at hell0
        exact hell_Sp x₀ hx₀_S ((mul_eq_zero.mp hell0).resolve_left hs_ne)
      obtain ⟨C', hC'_pos, hcoerc'⟩ := coercive_of_homog_zero_only toFun' hcont' hhomog' hzero'
      let pa' : PAMap (d + 1) M₁.N :=
        { a := M₁.pa.a
          c := M₁.pa.c
          a_ne := M₁.pa.a_ne
          hyp_distinct := M₁.pa.hyp_distinct
          toFun := toFun'
          continuous_toFun := hcont'
          coercive := ⟨C', hC'_pos, 0, fun x => by linarith [hcoerc' x]⟩
          lin := fun σ => snocMap (M₁.pa.lin σ)
          const := fun _ => 0
          eq_on_region := fun σ x hx => by
            have h1 := M₁.pa.eq_on_region σ x hx
            rw [M₁.const_zero σ, add_zero] at h1
            ext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp [toFun', snocMap, Fin.snoc_last]
            · simp [toFun', snocMap, Fin.snoc_castSucc, h1] }
      -- Check `pa'` at `eLast`: every actual preimage of `eLast` is `(ell x₀)⁻¹ • x₀` (`x₀ ∈ S_plus`)!
      have hpre_eLast_open : ∀ x, pa'.toFun x = eLast → ∀ i : Fin M₁.N, pa'.evalH i x ≠ 0 := by
        intro x hFx i h0
        have hx_ne : x ≠ 0 := by
          intro hx0; subst hx0
          have h0' : pa'.toFun 0 = 0 := by simpa using hhomog' 0 (le_refl 0) 0
          rw [h0'] at hFx
          have := congrFun hFx (Fin.last d); simp [eLast] at this
        have hfirst : ∀ k : Fin d, M₁.pa.toFun x (Fin.castSucc k) = 0 := fun k => by
          have := congrFun hFx (Fin.castSucc k)
          simpa [pa', toFun', Fin.snoc_castSucc, eLast, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)] using this
        obtain ⟨x₀, hx₀_S, s, hs_ne, rfl⟩ := hray_char x hx_ne hfirst
        have hx₀_0 : M₁.pa.evalH i x₀ = 0 := by
          change M₁.pa.a i (s • x₀) + M₁.pa.c i = 0 at h0
          rw [M₁.c_zero i, add_zero, map_smul, smul_eq_mul] at h0
          change M₁.pa.a i x₀ + M₁.pa.c i = 0
          rw [M₁.c_zero i, add_zero]
          exact (mul_eq_zero.mp h0).resolve_left hs_ne
        let σ₀ := fun j => decide (0 ≤ M₁.pa.evalH j x₀)
        have hcl₀ := M₁.pa.mem_closedReg_sign x₀
        have hlin₀ : M₁.pa.lin σ₀ x₀ + M₁.pa.const σ₀ = eLast := by
          rw [← M₁.pa.eq_on_region σ₀ x₀ hcl₀]; exact (hSp_mem x₀).mp hx₀_S
        exact hM₁_reg.2 σ₀ i x₀ hx₀_0 hlin₀
      have hpre_eLast_bij : ∀ x, pa'.toFun x = eLast →
          Function.Bijective (pa'.lin (fun i => decide (0 < pa'.evalH i x))) := by
        intro x hFx
        have hx_ne : x ≠ 0 := by
          intro hx0; subst hx0
          have h0' : pa'.toFun 0 = 0 := by simpa using hhomog' 0 (le_refl 0) 0
          rw [h0'] at hFx; have := congrFun hFx (Fin.last d); simp [eLast] at this
        have hfirst : ∀ k : Fin d, M₁.pa.toFun x (Fin.castSucc k) = 0 := fun k => by
          have := congrFun hFx (Fin.castSucc k)
          simpa [pa', toFun', Fin.snoc_castSucc, eLast, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)] using this
        have hell1 : ell x = 1 := by
          have := congrFun hFx (Fin.last d); simpa [pa', toFun', Fin.snoc_last, eLast] using this
        obtain ⟨x₀, hx₀_S, s, hs_ne, hx_eq⟩ := hray_char x hx_ne hfirst
        let σ := fun i => decide (0 < pa'.evalH i x)
        have hcl_x : x ∈ pa'.closedReg σ := by
          intro i; dsimp only [σ]
          by_cases h : 0 < pa'.evalH i x
          · simp [h, le_of_lt h]
          · simp [h, not_lt.mp h]
        -- Also `x` is in `M₁.pa.closedReg σ`! Hence `M₁.pa.lin σ x = M₁.pa.toFun x = t • eLast` (t ≠ 0)!
        have hM1_x : M₁.pa.lin σ x = M₁.pa.toFun x := by
          have h1 := M₁.pa.eq_on_region σ x hcl_x
          rw [M₁.const_zero σ, add_zero] at h1; exact h1.symm
        -- Check `M₁.pa.lin σ` is bijective!
        -- Notice `M₁.pa.lin σ x₀` = `s⁻¹ • M₁.pa.toFun x`, wait: if `s > 0`, `x₀ ∈ M₁.pa.closedReg σ`, else `x₀ ∈ M₁.pa.closedReg (!σ)`!
        -- Even simpler: `M₁.pa.lin σ (t • x) = eLast` for `t = (M₁.pa.toFun x (Fin.last d))⁻¹`, so `hM₁_reg.1` forces `Bijective (M₁.pa.lin σ)`!!
        have hM1_bij : Function.Bijective (M₁.pa.lin σ) := by
          by_contra hnb
          have hM1_ne : M₁.pa.toFun x ≠ 0 := fun h0 => hx_ne (M₁.zero_only x h0)
          let r : ℝ := M₁.pa.toFun x (Fin.last d)
          have hr_ne : r ≠ 0 := by
            intro hr0; apply hM1_ne; ext k
            refine Fin.lastCases hr0 (fun j => hfirst j) k
          have hhit : M₁.pa.lin σ (r⁻¹ • x) + M₁.pa.const σ = eLast := by
            rw [M₁.const_zero σ, add_zero, map_smul, hM1_x]
            ext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp only [Pi.smul_apply, smul_eq_mul, eLast, Pi.single_eq_same]
              exact inv_mul_cancel₀ hr_ne
            · simp only [Pi.smul_apply, smul_eq_mul, hfirst j, mul_zero,
                eLast, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
          exact hM₁_reg.1 σ hnb (r⁻¹ • x) hhit
        -- Now prove `pa'.lin σ = snocMap (M₁.pa.lin σ)` is injective (hence bijective)!
        have hinj : Function.Injective (pa'.lin σ) := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro z hz
          have hfz : pa'.lin σ z = 0 := LinearMap.mem_ker.mp hz
          have hfirst_z : ∀ k : Fin d, M₁.pa.lin σ z (Fin.castSucc k) = 0 := fun k => by
            have := congrFun hfz (Fin.castSucc k); simpa [pa', snocMap, Fin.snoc_castSucc] using this
          have hell_z : ell z = 0 := by
            have := congrFun hfz (Fin.last d); simpa [pa', snocMap, Fin.snoc_last] using this
          -- `M₁.pa.lin σ z = c_z • eLast`, while `M₁.pa.lin σ x = r • eLast` (`r ≠ 0`)!
          let r : ℝ := M₁.pa.toFun x (Fin.last d)
          have hr_ne : r ≠ 0 := by
            intro hr0; apply hx_ne; apply M₁.zero_only; ext k
            exact Fin.lastCases hr0 (fun j => hfirst j) k
          have hlin_eq : M₁.pa.lin σ z = ((M₁.pa.lin σ z (Fin.last d)) / r) • M₁.pa.lin σ x := by
            rw [hM1_x]; ext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp only [Pi.smul_apply, smul_eq_mul]
              exact (div_mul_cancel₀ _ hr_ne).symm
            · simp [hfirst_z j, hfirst j]
          have hz_eq : z = ((M₁.pa.lin σ z (Fin.last d)) / r) • x := by
            apply hM1_bij.1; rw [map_smul]; exact hlin_eq
          rw [hz_eq, map_smul, hell1, smul_eq_mul, mul_one] at hell_z
          rw [hz_eq, hell_z, zero_smul]
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      obtain ⟨S_eLast, hSeL_mem, δ1, hδ1_pos, hδ1_ok⟩ :=
        pa'.countChambers_eq_of_close eLast hpre_eLast_open hpre_eLast_bij
      -- Bijection `S_plus ≃ S_eLast` via `x₀ ↦ (ell x₀)⁻¹ • x₀`!
      have hSeL_card : S_eLast.card = S_plus.card := by
        symm
        refine Finset.card_bij (fun x₀ _ => (ell x₀)⁻¹ • x₀) ?_ ?_ ?_
        · intro x₀ hx₀
          rw [hSeL_mem]
          have hne_ell : ell x₀ ≠ 0 := hell_Sp x₀ hx₀
          have hM1_x0 : M₁.pa.toFun x₀ = eLast := (hSp_mem x₀).mp hx₀
          ext k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [pa', toFun', Fin.snoc_last, map_smul, smul_eq_mul, eLast, Pi.single_eq_same]
            exact inv_mul_cancel₀ hne_ell
          · simp only [pa', toFun', Fin.snoc_castSucc, eLast, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
            rcases lt_or_gt_of_ne hne_ell with hneg | hpos
            · have : (ell x₀)⁻¹ • x₀ = (-(ell x₀)⁻¹) • (-x₀) := by rw [smul_neg, neg_smul, neg_neg]
              rw [this, M₁.homog (-(ell x₀)⁻¹) (by linarith [inv_neg''.mpr hneg]) (-x₀), M₁.odd x₀, hM1_x0]
              simp [eLast]
            · rw [M₁.homog (ell x₀)⁻¹ (le_of_lt (inv_pos.mpr hpos)) x₀, hM1_x0]
              simp [eLast]
        · intro x₁ hx₁ x₂ hx₂ hEq
          -- Both `M₁ x₁ = eLast` and `M₁ x₂ = eLast`; if `c₁ • x₁ = c₂ • x₂` (`c₁, c₂ ≠ 0`),
          -- then `x₂ = (c₁/c₂) • x₁`; evaluating `M₁` forces `c₁/c₂ = 1` (cannot be negative since `eLast ≠ -eLast`)!
          have hc1 : (ell x₁)⁻¹ ≠ 0 := inv_ne_zero (hell_Sp x₁ hx₁)
          have hc2 : (ell x₂)⁻¹ ≠ 0 := inv_ne_zero (hell_Sp x₂ hx₂)
          let r : ℝ := (ell x₁)⁻¹ / (ell x₂)⁻¹
          have hx2_eq : x₂ = r • x₁ := by
            have := congrArg (fun v => ((ell x₂)⁻¹)⁻¹ • v) hEq
            simp only [smul_smul, inv_mul_cancel₀ hc2, one_smul] at this
            rw [← this]; congr 1; dsimp only [r]; field_simp [hc1, hc2]
          have hM1_1 : M₁.pa.toFun x₁ = eLast := (hSp_mem x₁).mp hx₁
          have hM1_2 : M₁.pa.toFun x₂ = eLast := (hSp_mem x₂).mp hx₂
          rw [hx2_eq] at hM1_2
          by_cases hr : 0 ≤ r
          · rw [M₁.homog r hr x₁, hM1_1] at hM1_2
            have hr1 : r = 1 := by
              have := congrFun hM1_2 (Fin.last d); simpa [eLast] using this
            rw [hx2_eq, hr1, one_smul]
          · push Not at hr
            have : r • x₁ = (-r) • (-x₁) := by rw [smul_neg, neg_smul, neg_neg]
            rw [this, M₁.homog (-r) (by linarith) (-x₁), M₁.odd x₁, hM1_1] at hM1_2
            have hlast := congrFun hM1_2 (Fin.last d)
            simp [eLast] at hlast
            linarith
        · intro x hx
          have hFx : pa'.toFun x = eLast := (hSeL_mem x).mp hx
          have hx_ne : x ≠ 0 := by
            intro hx0; subst hx0
            have h0' : pa'.toFun 0 = 0 := by simpa using hhomog' 0 (le_refl 0) 0
            rw [h0'] at hFx; have := congrFun hFx (Fin.last d); simp [eLast] at this
          have hfirst : ∀ k : Fin d, M₁.pa.toFun x (Fin.castSucc k) = 0 := fun k => by
            have := congrFun hFx (Fin.castSucc k)
            simpa [pa', toFun', Fin.snoc_castSucc, eLast, Pi.single_eq_of_ne (Fin.castSucc_ne_last k)] using this
          have hell1 : ell x = 1 := by
            have := congrFun hFx (Fin.last d); simpa [pa', toFun', Fin.snoc_last, eLast] using this
          obtain ⟨x₀, hx₀_S, s, hs_ne, rfl⟩ := hray_char x hx_ne hfirst
          rw [map_smul, smul_eq_mul] at hell1
          have hs_eq : s = (ell x₀)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
          exact ⟨x₀, hx₀_S, by rw [hs_eq]⟩
      -- Pick a regular value `y1` of `pa'` within `δ1` of `eLast`!
      obtain ⟨y1, hy1_box, hy1_reg⟩ := pa'.exists_regular_in_box (by omega) eLast (half_pos hδ1_pos)
      have hy1_norm : ‖y1 - eLast‖ < δ1 := by
        rw [pi_norm_lt_iff hδ1_pos]
        intro j; rw [Pi.sub_apply, Real.norm_eq_abs]; linarith [hy1_box j]
      have hcount1 : pa'.countChambers y1 = M₁.pa.countChambers eLast := by
        rw [hδ1_ok y1 hy1_reg hy1_norm, hSeL_card, hSp_card]
      -- Step 5: Restrict `(M₁_0, ..., M₁_{d-1})` to `ker ell ≅ Fin d → ℝ` and apply IH!
      have hker_ell_dim : Module.finrank ℝ (LinearMap.ker ell) = d := by
        have hrange_1 : Module.finrank ℝ (LinearMap.range ell) = 1 := by
          have hle : Module.finrank ℝ (LinearMap.range ell) ≤ 1 := by
            simpa using Submodule.finrank_le (LinearMap.range ell)
          have hr_ne : LinearMap.range ell ≠ ⊥ := by
            intro hbot; apply hell_ne; apply LinearMap.ext; intro x
            have : ell x ∈ LinearMap.range ell := ⟨x, rfl⟩; rw [hbot] at this; exact this
          obtain ⟨b, hb1, hb2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr_ne
          have hpos : 0 < Module.finrank ℝ (LinearMap.range ell) :=
            Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨b, hb1⟩, fun h => hb2 (congrArg Subtype.val h)⟩
          omega
        have hrn := LinearMap.finrank_range_add_finrank_ker ell
        rw [Module.finrank_fin_fun] at hrn
        omega
      let eH : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.ker ell :=
        LinearEquiv.ofFinrankEq (Fin d → ℝ) (LinearMap.ker ell) (by rw [Module.finrank_fin_fun, hker_ell_dim])
      let incH : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) := (LinearMap.ker ell).subtype.comp eH.toLinearMap
      have hincH_inj : Function.Injective incH := Subtype.val_injective.comp eH.injective
      have hincH_ell : ∀ v : Fin d → ℝ, ell (incH v) = 0 := fun v => LinearMap.mem_ker.mp (eH v).2
      -- Every restricted hyperplane `M₁.pa.a i ∘ incH` is NONZERO (since `ker ell ≠ ker (a i)`)!
      have ha_res_ne : ∀ i : Fin M₁.N, (M₁.pa.a i).comp incH ≠ 0 := by
        intro i h0
        apply hker_ell_ne i
        have hle : LinearMap.ker ell ≤ LinearMap.ker (M₁.pa.a i) := by
          intro x hx
          have hx_eq : x = incH (eH.symm ⟨x, hx⟩) := by
            change x = (eH (eH.symm ⟨x, hx⟩)).1; simp
          rw [hx_eq]
          have := LinearMap.congr_fun h0 (eH.symm ⟨x, hx⟩)
          simpa using this
        have hki := M₁.pa.finrank_ker_a i
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      -- Deduplicate the restricted hyperplanes on `Fin d → ℝ`!
      obtain ⟨N_hat, a_hat, c_hat, ha_hat_ne, ha_hat_dist, ha_hat_from, ha_hat_rep⟩ :=
        dedup_affine_forms (fun i => (M₁.pa.a i).comp incH) (fun _ => 0)
      have hc_hat_zero : ∀ i, c_hat i = 0 := by
        intro i; obtain ⟨_, _, hc⟩ := ha_hat_from i; exact hc
      let toFun_hat : (Fin d → ℝ) → (Fin d → ℝ) :=
        fun v k => M₁.pa.toFun (incH v) (Fin.castSucc k)
      have hcont_hat : Continuous toFun_hat := by
        rw [continuous_pi_iff]; intro k
        exact (continuous_apply (Fin.castSucc k)).comp
          (M₁.pa.continuous_toFun.comp incH.continuous_of_finiteDimensional)
      have hhomog_hat : ∀ t : ℝ, 0 ≤ t → ∀ v, toFun_hat (t • v) = t • toFun_hat v := by
        intro t ht v; ext k; simp [toFun_hat, map_smul, M₁.homog t ht (incH v)]
      have hodd_hat : ∀ v, toFun_hat (-v) = -toFun_hat v := by
        intro v; ext k; simp [toFun_hat, map_neg, M₁.odd (incH v)]
      have hzero_hat : ∀ v, toFun_hat v = 0 → v = 0 := by
        intro v hv
        apply hincH_inj
        rw [map_zero]
        apply hzero' (incH v)
        ext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [toFun', Fin.snoc_last, hincH_ell v]
        · simpa [toFun', Fin.snoc_castSucc, toFun_hat] using congrFun hv j
      obtain ⟨Chat, hChat_pos, hcoerc_hat⟩ :=
        coercive_of_homog_zero_only toFun_hat hcont_hat hhomog_hat hzero_hat
      -- For each `τ : Fin N_hat → Bool`, map `τ` back to a sign vector `liftSign τ : Fin M₁.N → Bool`!
      have hrep_choice : ∀ i : Fin M₁.N, ∃ (j : Fin N_hat) (t : ℝ), t ≠ 0 ∧
          (M₁.pa.a i).comp incH = t • a_hat j := by
        intro i
        obtain ⟨j, t, ht, ha_eq, _⟩ := ha_hat_rep i (ha_res_ne i)
        exact ⟨j, t, ht, ha_eq⟩
      choose repIdx repScale hrepScale_ne hrepScale_eq using hrep_choice
      let liftSign : (Fin N_hat → Bool) → (Fin M₁.N → Bool) := fun τ i =>
        if 0 < repScale i then τ (repIdx i) else !(τ (repIdx i))
      have hlift_reg : ∀ τ v,
          (∀ j : Fin N_hat, if τ j then 0 ≤ a_hat j v + c_hat j else a_hat j v + c_hat j ≤ 0) →
          incH v ∈ M₁.pa.closedReg (liftSign τ) := by
        intro τ v hv i
        have h1 : M₁.pa.evalH i (incH v) = repScale i * a_hat (repIdx i) v := by
          change M₁.pa.a i (incH v) + M₁.pa.c i = _
          rw [M₁.c_zero i, add_zero]
          have := LinearMap.congr_fun (hrepScale_eq i) v
          simpa using this
        have hj := hv (repIdx i)
        rw [hc_hat_zero (repIdx i), add_zero] at hj
        rw [h1]
        dsimp only [liftSign]
        by_cases hpos : 0 < repScale i
        · simp only [hpos, ↓reduceIte]
          cases hτ : τ (repIdx i) <;> simp only [hτ, Bool.false_eq_true, ↓reduceIte] at hj ⊢
          · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hj
          · exact mul_nonneg (le_of_lt hpos) hj
        · simp only [hpos, ↓reduceIte]
          have hneg : repScale i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hrepScale_ne i)
          cases hτ : τ (repIdx i) <;> simp only [hτ, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hj ⊢
          · exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg) hj
          · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) hj
      let M_hat : OddPL d :=
        { N := N_hat
          pa :=
            { a := a_hat
              c := c_hat
              a_ne := ha_hat_ne
              hyp_distinct := ha_hat_dist
              toFun := toFun_hat
              continuous_toFun := hcont_hat
              coercive := ⟨Chat, hChat_pos, 0, fun v => by linarith [hcoerc_hat v]⟩
              lin := fun τ => replaceLast.comp ((M₁.pa.lin (liftSign τ)).comp incH)
              const := fun _ => 0
              eq_on_region := fun τ v hv => by
                have hcl := hlift_reg τ v hv
                have h1 := M₁.pa.eq_on_region (liftSign τ) (incH v) hcl
                rw [M₁.const_zero _, add_zero] at h1
                ext k; simp [toFun_hat, replaceLast, h1] }
          c_zero := hc_hat_zero
          const_zero := fun _ => rfl
          homog := hhomog_hat
          odd := hodd_hat
          zero_only := hzero_hat }
      -- Pick ANY regular value `z` of `M_hat.pa`! By IH, `M_hat.pa.countChambers z % 2 = 1`!
      obtain ⟨z, _, hz_reg⟩ := M_hat.pa.exists_regular_in_box hd1 0 zero_lt_one
      have hz_odd : M_hat.pa.countChambers z % 2 = 1 := ih hd1 M_hat z hz_reg
      obtain ⟨S_z, hSz_mem, hSz_card⟩ := M_hat.pa.card_preimage_eq_countChambers hz_reg
      -- Check `pa'` at `z0 := Fin.snoc z 0`: every preimage of `z0` under `pa'` is `incH v` (`v ∈ S_z`)!
      let z0 : Fin (d + 1) → ℝ := Fin.snoc z 0
      have hpre_z0_char : ∀ x, pa'.toFun x = z0 ↔ ∃ v ∈ S_z, x = incH v := by
        intro x
        constructor
        · intro hFx
          have hell0 : ell x = 0 := by
            have := congrFun hFx (Fin.last d); simpa [pa', toFun', z0, Fin.snoc_last] using this
          let v : Fin d → ℝ := eH.symm ⟨x, LinearMap.mem_ker.mpr hell0⟩
          have hx_eq : x = incH v := by change x = (eH (eH.symm ⟨x, _⟩)).1; simp
          refine ⟨v, (hSz_mem v).mpr ?_, hx_eq⟩
          ext k
          have := congrFun hFx (Fin.castSucc k)
          simpa [M_hat, toFun_hat, pa', toFun', z0, Fin.snoc_castSucc, ← hx_eq] using this
        · rintro ⟨v, hv, rfl⟩
          have hfv : toFun_hat v = z := (hSz_mem v).mp hv
          ext k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp [pa', toFun', z0, Fin.snoc_last, hincH_ell v]
          · simpa [pa', toFun', z0, Fin.snoc_castSucc, toFun_hat] using congrFun hfv j
      have hpre_z0_open : ∀ x, pa'.toFun x = z0 → ∀ i : Fin M₁.N, pa'.evalH i x ≠ 0 := by
        intro x hFx i h0
        obtain ⟨v, hv_Sz, rfl⟩ := (hpre_z0_char x).mp hFx
        have ha_zero : a_hat (repIdx i) v = 0 := by
          change M₁.pa.a i (incH v) + M₁.pa.c i = 0 at h0
          rw [M₁.c_zero i, add_zero] at h0
          have h1 := LinearMap.congr_fun (hrepScale_eq i) v
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at h1
          rw [h1] at h0
          exact (mul_eq_zero.mp h0).resolve_left (hrepScale_ne i)
        have heval_zero : M_hat.pa.evalH (repIdx i) v = 0 := by
          change a_hat (repIdx i) v + c_hat (repIdx i) = 0
          rw [hc_hat_zero, add_zero]; exact ha_zero
        let τ := fun j => decide (0 ≤ M_hat.pa.evalH j v)
        have hcl_v := M_hat.pa.mem_closedReg_sign v
        have hlin_v : M_hat.pa.lin τ v + M_hat.pa.const τ = z := by
          rw [← M_hat.pa.eq_on_region τ v hcl_v]; exact (hSz_mem v).mp hv_Sz
        exact hz_reg.2 τ (repIdx i) v heval_zero hlin_v
      have hpre_z0_bij : ∀ x, pa'.toFun x = z0 →
          Function.Bijective (pa'.lin (fun i => decide (0 < pa'.evalH i x))) := by
        intro x hFx
        obtain ⟨v, hv_Sz, rfl⟩ := (hpre_z0_char x).mp hFx
        let σ := fun i => decide (0 < pa'.evalH i (incH v))
        let τ := fun j => decide (0 < M_hat.pa.evalH j v)
        -- Notice `liftSign τ = σ` (since every `pa'.evalH i (incH v) ≠ 0` and `M₁.pa.a i (incH v) = repScale i * a_hat (repIdx i) v`)!
        have hsign_eq : liftSign τ = σ := by
          ext i
          have hne_i := hpre_z0_open (incH v) hFx i
          have h1 : pa'.evalH i (incH v) = repScale i * M_hat.pa.evalH (repIdx i) v := by
            change M₁.pa.a i (incH v) + M₁.pa.c i = repScale i * (a_hat (repIdx i) v + c_hat (repIdx i))
            rw [M₁.c_zero i, hc_hat_zero, add_zero, add_zero]
            exact LinearMap.congr_fun (hrepScale_eq i) v
          have hne_hat : M_hat.pa.evalH (repIdx i) v ≠ 0 := fun h0 => hne_i (by rw [h1, h0, mul_zero])
          dsimp only [liftSign, τ, σ]
          rw [h1]
          by_cases hs : 0 < repScale i
          · rw [if_pos hs]
            by_cases ha : 0 < M_hat.pa.evalH (repIdx i) v
            · simp [ha, mul_pos hs ha]
            · have ha' : M_hat.pa.evalH (repIdx i) v < 0 := lt_of_le_of_ne (not_lt.mp ha) hne_hat
              simp [ha, not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hs ha'))]
          · rw [if_neg hs]
            have hs' : repScale i < 0 := lt_of_le_of_ne (not_lt.mp hs) (hrepScale_ne i)
            by_cases ha : 0 < M_hat.pa.evalH (repIdx i) v
            · simp [ha, not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hs' ha))]
            · have ha' : M_hat.pa.evalH (repIdx i) v < 0 := lt_of_le_of_ne (not_lt.mp ha) hne_hat
              simp [ha, mul_pos_of_neg_of_neg hs' ha']
        -- Since `z` is regular for `M_hat`, `M_hat.pa.lin τ` is bijective!
        have hv_cl : v ∈ M_hat.pa.closedReg τ := by
          intro j; dsimp only [τ]
          by_cases h : 0 < M_hat.pa.evalH j v
          · simp [h, le_of_lt h]
          · simp [h, not_lt.mp h]
        have hMhat_bij : Function.Bijective (M_hat.pa.lin τ) := by
          by_contra hnb
          have hlin_v : M_hat.pa.lin τ v + M_hat.pa.const τ = z := by
            rw [← M_hat.pa.eq_on_region τ v hv_cl]; exact (hSz_mem v).mp hv_Sz
          exact hz_reg.1 τ hnb v hlin_v
        -- Now prove `pa'.lin σ` is injective (hence bijective)!
        have hinj : Function.Injective (pa'.lin σ) := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro u hu
          have hfu : pa'.lin σ u = 0 := LinearMap.mem_ker.mp hu
          have hell0 : ell u = 0 := by
            have := congrFun hfu (Fin.last d); simpa [pa', snocMap, Fin.snoc_last] using this
          let u_hat : Fin d → ℝ := eH.symm ⟨u, LinearMap.mem_ker.mpr hell0⟩
          have hu_eq : u = incH u_hat := by change u = (eH (eH.symm ⟨u, _⟩)).1; simp
          have hhat0 : M_hat.pa.lin τ u_hat = 0 := by
            ext k
            have := congrFun hfu (Fin.castSucc k)
            simpa [M_hat, replaceLast, pa', snocMap, Fin.snoc_castSucc, hsign_eq, ← hu_eq] using this
          have hu_hat0 : u_hat = 0 := hMhat_bij.1 (by simpa using hhat0)
          rw [hu_eq, hu_hat0, map_zero]
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      obtain ⟨S_z0, hSz0_mem, δ2, hδ2_pos, hδ2_ok⟩ :=
        pa'.countChambers_eq_of_close z0 hpre_z0_open hpre_z0_bij
      have hSz0_card : S_z0.card = S_z.card := by
        symm
        refine Finset.card_bij (fun v _ => incH v) ?_ ?_ ?_
        · intro v hv; exact (hSz0_mem (incH v)).mpr ((hpre_z0_char (incH v)).mpr ⟨v, hv, rfl⟩)
        · intro v1 _ v2 _ hEq; exact hincH_inj hEq
        · intro x hx
          obtain ⟨v, hv, rfl⟩ := (hpre_z0_char x).mp ((hSz0_mem x).mp hx)
          exact ⟨v, hv, rfl⟩
      obtain ⟨y2, hy2_box, hy2_reg⟩ := pa'.exists_regular_in_box (by omega) z0 (half_pos hδ2_pos)
      have hy2_norm : ‖y2 - z0‖ < δ2 := by
        rw [pi_norm_lt_iff hδ2_pos]
        intro j; rw [Pi.sub_apply, Real.norm_eq_abs]; linarith [hy2_box j]
      have hcount2 : pa'.countChambers y2 = M_hat.pa.countChambers z := by
        rw [hδ2_ok y2 hy2_reg hy2_norm, hSz0_card, hSz_card]
      -- Combine via Theorem A (`pa'.countChambers_parity_invariant`)!
      have hpar := pa'.countChambers_parity_invariant hd2 hy1_reg hy2_reg
      rw [hcount1, hcount2] at hpar
      exact hpar.trans hz_odd

end OddPL

/-! ### Section 4: Median Cone Decomposition, General-Dimension Exact Bound `VC_n ≤ 2` (`n ≥ 2`), and Final Upstream Conjecture -/

/-- The two indices of `Fin 3` other than `m`. -/
def otherTwo (m : Fin 3) : Fin 3 × Fin 3 :=
  match m with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

lemma otherTwo_ne_left (m : Fin 3) : (otherTwo m).1 ≠ m := by fin_cases m <;> decide
lemma otherTwo_ne_right (m : Fin 3) : (otherTwo m).2 ≠ m := by fin_cases m <;> decide
lemma otherTwo_ne (m : Fin 3) : (otherTwo m).1 ≠ (otherTwo m).2 := by fin_cases m <;> decide

lemma fin3_eq_or_otherTwo (m j : Fin 3) : j = m ∨ j = (otherTwo m).1 ∨ j = (otherTwo m).2 := by
  fin_cases m <;> fin_cases j <;> decide

lemma sum_fin3_otherTwo {M : Type*} [AddCommMonoid M] (m : Fin 3) (f : Fin 3 → M) :
    ∑ j : Fin 3, f j = f m + f (otherTwo m).1 + f (otherTwo m).2 := by
  fin_cases m <;> rw [Fin.sum_univ_three] <;> dsimp only [otherTwo]
  · rfl
  · rw [add_comm (f 0) (f 1)]; rfl
  · rw [add_comm (f 0 + f 1) (f 2), ← add_assoc]; rfl

lemma med3_eq_min_otherTwo {f : Fin 3 → ℝ} {m : Fin 3}
    (hm : f m ≤ f (otherTwo m).1) (hm2 : f m ≤ f (otherTwo m).2) :
    med3 (f 0) (f 1) (f 2) = min (f (otherTwo m).1) (f (otherTwo m).2) := by
  fin_cases m
  · dsimp only [otherTwo] at hm hm2 ⊢
    rcases le_total (f 1) (f 2) with h12 | h21
    · rw [min_eq_left h12]; exact med3_eq_mid hm h12
    · rw [min_eq_right h21, med3_symm_bc]; exact med3_eq_mid hm2 h21
  · dsimp only [otherTwo] at hm hm2 ⊢
    rcases le_total (f 0) (f 2) with h02 | h20
    · rw [min_eq_left h02, med3_symm_ab]; exact med3_eq_mid hm h02
    · rw [min_eq_right h20, med3_symm_ab, med3_symm_bc]; exact med3_eq_mid hm2 h20
  · dsimp only [otherTwo] at hm hm2 ⊢
    rcases le_total (f 0) (f 1) with h01 | h10
    · rw [min_eq_left h01, med3_symm_bc, med3_symm_ab]; exact med3_eq_mid hm h01
    · rw [min_eq_right h10, med3_symm_bc, med3_symm_ab, med3_symm_bc]; exact med3_eq_mid hm2 h10

/-- Construct an `OddPL d` for the coordinatewise median map
`w ↦ (med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w))_k`. -/
lemma buildMedianOddPL {d : ℕ}
    (ℓ : Fin d → Fin 3 → ((Fin d → ℝ) →ₗ[ℝ] ℝ))
    (hzero : ∀ w : Fin d → ℝ, (∀ k : Fin d, med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w) = 0) → w = 0) :
    ∃ M : OddPL d, ∀ w k, M.pa.toFun w k = med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w) := by
  -- Feed the `d * 3` pairwise differences `(ℓ k 0 - ℓ k 1, ℓ k 0 - ℓ k 2, ℓ k 1 - ℓ k 2)` into `dedup_affine_forms`!
  let eIdx : Fin (d * 3) ≃ Fin d × Fin 3 := finProdFinEquiv.symm
  let diffOf : Fin d × Fin 3 → ((Fin d → ℝ) →ₗ[ℝ] ℝ) := fun kp =>
    match kp.2 with
    | 0 => ℓ kp.1 0 - ℓ kp.1 1
    | 1 => ℓ kp.1 0 - ℓ kp.1 2
    | 2 => ℓ kp.1 1 - ℓ kp.1 2
  obtain ⟨N, a, c, ha_ne, ha_dist, ha_from, ha_rep⟩ :=
    dedup_affine_forms (fun m : Fin (d * 3) => diffOf (eIdx m)) (fun _ => 0)
  have hc_zero : ∀ i, c i = 0 := fun i => (ha_from i).choose_spec.2
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun w k => med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w)
  have hf_cont : Continuous f := by
    rw [continuous_pi_iff]; intro k
    have hc0 := (ℓ k 0).continuous_of_finiteDimensional
    have hc1 := (ℓ k 1).continuous_of_finiteDimensional
    have hc2 := (ℓ k 2).continuous_of_finiteDimensional
    dsimp only [f, med3]
    exact (hc0.min hc1).max ((hc0.max hc1).min hc2)
  have hf_homog : ∀ t : ℝ, 0 ≤ t → ∀ w, f (t • w) = t • f w := by
    intro t ht w; ext k
    simp only [f, Pi.smul_apply, smul_eq_mul, map_smul]
    exact med3_smul_nonneg ht _ _ _
  have hf_odd : ∀ w, f (-w) = -f w := by
    intro w; ext k
    simp only [f, Pi.neg_apply, map_neg]
    exact med3_neg _ _ _
  have hf_zero : ∀ w, f w = 0 → w = 0 := fun w hw => hzero w (fun k => congrFun hw k)
  obtain ⟨C, hC_pos, hcoerc⟩ := coercive_of_homog_zero_only f hf_cont hf_homog hf_zero
  -- For each sign vector `σ : Fin N → Bool` and each coordinate `k : Fin d`,
  -- determine the sign of each of the 3 differences `diffOf (k, p)`!
  let nonnegIn : (Fin N → Bool) → Fin d → Fin 3 → Bool := fun σ k p =>
    if h : diffOf (k, p) = 0 then true
    else
      let m := eIdx.symm (k, p)
      have hm : diffOf (eIdx m) ≠ 0 := by simpa [m] using h
      let i := (ha_rep m hm).choose
      let t := (ha_rep m hm).choose_spec.choose
      if 0 < t then σ i else !(σ i)
  have hnonneg_sound : ∀ (σ : Fin N → Bool) (w : Fin d → ℝ)
      (hw : ∀ i : Fin N, if σ i then 0 ≤ a i w + c i else a i w + c i ≤ 0) (k : Fin d) (p : Fin 3),
      if nonnegIn σ k p then 0 ≤ diffOf (k, p) w else diffOf (k, p) w ≤ 0 := by
    intro σ w hw k p
    dsimp only [nonnegIn]
    by_cases h0 : diffOf (k, p) = 0
    · simp [h0]
    · simp only [dif_neg h0]
      let m := eIdx.symm (k, p)
      have hm : diffOf (eIdx m) ≠ 0 := by simpa [m] using h0
      let i := (ha_rep m hm).choose
      let t := (ha_rep m hm).choose_spec.choose
      have hspec := (ha_rep m hm).choose_spec.choose_spec
      have heq_w : diffOf (k, p) w = t * a i w := by
        have h1 := LinearMap.congr_fun hspec.2.1 w
        simp only [LinearMap.smul_apply, smul_eq_mul] at h1
        have hkp : diffOf (eIdx m) = diffOf (k, p) := by simp [m]
        exact (LinearMap.congr_fun hkp.symm w).trans h1
      have hwi := hw i; rw [hc_zero i, add_zero] at hwi
      change if (if 0 < t then σ i else !(σ i)) then 0 ≤ diffOf (k, p) w else diffOf (k, p) w ≤ 0
      rw [heq_w]
      by_cases hpos : 0 < t
      · simp only [if_pos hpos]
        cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hwi ⊢
        · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hwi
        · exact mul_nonneg (le_of_lt hpos) hwi
      · simp only [if_neg hpos]
        have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) hspec.1
        cases hσ : σ i <;> simp only [hσ, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwi ⊢
        · exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt ht_neg) hwi
        · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht_neg) hwi
  -- Pick the median index `pickMed σ k : Fin 3` purely from the 3 booleans `(nonnegIn σ k 0, 1, 2)`!
  let pickMed : (Fin N → Bool) → Fin d → Fin 3 := fun σ k =>
    if nonnegIn σ k 0 then
      -- ℓ0 ≥ ℓ1
      if nonnegIn σ k 2 then 1 else if nonnegIn σ k 1 then 2 else 0
    else
      -- ℓ0 ≤ ℓ1
      if nonnegIn σ k 2 then if nonnegIn σ k 1 then 0 else 2 else 1
  have hpick_eq : ∀ (σ : Fin N → Bool) (w : Fin d → ℝ)
      (hw : ∀ i : Fin N, if σ i then 0 ≤ a i w + c i else a i w + c i ≤ 0) (k : Fin d),
      med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w) = ℓ k (pickMed σ k) w := by
    intro σ w hw k
    have h0 := hnonneg_sound σ w hw k 0
    have h1 := hnonneg_sound σ w hw k 1
    have h2 := hnonneg_sound σ w hw k 2
    dsimp only [diffOf, LinearMap.sub_apply] at h0 h1 h2
    dsimp only [pickMed]
    cases hb0 : nonnegIn σ k 0 <;> cases hb1 : nonnegIn σ k 1 <;> cases hb2 : nonnegIn σ k 2 <;>
      simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 ⊢
    · -- ℓ0 ≤ ℓ1, ℓ0 ≤ ℓ2, ℓ1 ≤ ℓ2 → mid = 1
      exact med3_eq_mid (by linarith) (by linarith)
    · -- ℓ0 ≤ ℓ1, ℓ0 ≤ ℓ2, ℓ2 ≤ ℓ1 → mid = 2
      rw [med3_symm_bc]; exact med3_eq_mid (by linarith) (by linarith)
    · -- ℓ0 ≤ ℓ1, ℓ2 ≤ ℓ0, ℓ1 ≤ ℓ2 → ℓ0 = ℓ1 = ℓ2 → mid = 1
      have : ℓ k 0 w = ℓ k 1 w := by linarith
      have : ℓ k 1 w = ℓ k 2 w := by linarith
      exact med3_eq_mid (by linarith) (by linarith)
    · -- ℓ0 ≤ ℓ1, ℓ2 ≤ ℓ0, ℓ2 ≤ ℓ1 → mid = 0
      rw [med3_symm_bc, med3_symm_ab]; exact med3_eq_mid (by linarith) (by linarith)
    · -- ℓ1 ≤ ℓ0, ℓ0 ≤ ℓ2, ℓ1 ≤ ℓ2 → mid = 0
      rw [med3_symm_ab]; exact med3_eq_mid (by linarith) (by linarith)
    · -- ℓ1 ≤ ℓ0, ℓ0 ≤ ℓ2, ℓ2 ≤ ℓ1 → all equal → mid = 1
      exact med3_eq_mid (by linarith) (by linarith)
    · -- ℓ1 ≤ ℓ0, ℓ2 ≤ ℓ0, ℓ1 ≤ ℓ2 → mid = 2
      rw [med3_symm_ab, med3_symm_bc]; exact med3_eq_mid (by linarith) (by linarith)
    · -- ℓ1 ≤ ℓ0, ℓ2 ≤ ℓ0, ℓ2 ≤ ℓ1 → mid = 1
      rw [med3_symm_bc, med3_symm_ab, med3_symm_bc]; exact med3_eq_mid (by linarith) (by linarith)
  let M : OddPL d :=
    { N := N
      pa :=
        { a := a
          c := c
          a_ne := ha_ne
          hyp_distinct := ha_dist
          toFun := f
          continuous_toFun := hf_cont
          coercive := ⟨C, hC_pos, 0, fun w => by linarith [hcoerc w]⟩
          lin := fun σ =>
            { toFun := fun w k => ℓ k (pickMed σ k) w
              map_add' := fun x y => by ext k; simp
              map_smul' := fun r x => by ext k; simp }
          const := fun _ => 0
          eq_on_region := fun σ w hw => by
            ext k
            simpa [f] using hpick_eq σ w hw k }
      c_zero := hc_zero
      const_zero := fun _ => rfl
      homog := hf_homog
      odd := hf_odd
      zero_only := hf_zero }
  exact ⟨M, fun _ _ => rfl⟩

/-- Construct a `PAMap d N` for the shifted cone-min map
`Ψ_{m, b}(w)_k = min (ℓ k a_k w + b k a_k) (ℓ k b_k w + b k b_k)`. -/
lemma buildPsiPAMap {d : ℕ}
    (ℓ : Fin d → Fin 3 → ((Fin d → ℝ) →ₗ[ℝ] ℝ))
    (hsum0 : ∀ k, ℓ k 0 + ℓ k 1 + ℓ k 2 = 0)
    (hzero : ∀ w : Fin d → ℝ, (∀ k : Fin d, med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w) = 0) → w = 0)
    (m : Fin d → Fin 3) (b : Fin d → Fin 3 → ℝ) :
    ∃ (N : ℕ) (Ψ : PAMap d N),
      (∀ w k, Ψ.toFun w k =
        min (ℓ k (otherTwo (m k)).1 w + b k (otherTwo (m k)).1)
            (ℓ k (otherTwo (m k)).2 w + b k (otherTwo (m k)).2)) ∧
      (∀ i : Fin N, ∃ k : Fin d,
        Ψ.a i = ℓ k (otherTwo (m k)).1 - ℓ k (otherTwo (m k)).2 ∧
        Ψ.c i = b k (otherTwo (m k)).1 - b k (otherTwo (m k)).2) ∧
      (∀ k : Fin d, ℓ k (otherTwo (m k)).1 ≠ ℓ k (otherTwo (m k)).2 →
        ∃ (i : Fin N) (t : ℝ), t ≠ 0 ∧
          ℓ k (otherTwo (m k)).1 - ℓ k (otherTwo (m k)).2 = t • Ψ.a i ∧
          b k (otherTwo (m k)).1 - b k (otherTwo (m k)).2 = t * Ψ.c i) := by
  let a₀ : Fin d → ((Fin d → ℝ) →ₗ[ℝ] ℝ) :=
    fun k => ℓ k (otherTwo (m k)).1 - ℓ k (otherTwo (m k)).2
  let c₀ : Fin d → ℝ :=
    fun k => b k (otherTwo (m k)).1 - b k (otherTwo (m k)).2
  obtain ⟨N, a, c, ha_ne, ha_dist, ha_from, ha_rep⟩ := dedup_affine_forms a₀ c₀
  let f₀ : (Fin d → ℝ) → (Fin d → ℝ) := fun w k =>
    min (ℓ k (otherTwo (m k)).1 w) (ℓ k (otherTwo (m k)).2 w)
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun w k =>
    min (ℓ k (otherTwo (m k)).1 w + b k (otherTwo (m k)).1)
        (ℓ k (otherTwo (m k)).2 w + b k (otherTwo (m k)).2)
  have hf₀_cont : Continuous f₀ := by
    rw [continuous_pi_iff]; intro k
    exact (ℓ k (otherTwo (m k)).1).continuous_of_finiteDimensional.min
          (ℓ k (otherTwo (m k)).2).continuous_of_finiteDimensional
  have hf_cont : Continuous f := by
    rw [continuous_pi_iff]; intro k
    exact ((ℓ k (otherTwo (m k)).1).continuous_of_finiteDimensional.add continuous_const).min
          ((ℓ k (otherTwo (m k)).2).continuous_of_finiteDimensional.add continuous_const)
  have hf₀_homog : ∀ t : ℝ, 0 ≤ t → ∀ w, f₀ (t • w) = t • f₀ w := by
    intro t ht w; ext k
    simp only [f₀, Pi.smul_apply, smul_eq_mul, map_smul]
    exact (mul_min_of_nonneg _ _ ht).symm
  have hf₀_zero : ∀ w, f₀ w = 0 → w = 0 := by
    intro w hw
    apply hzero w
    intro k
    have hk : min (ℓ k (otherTwo (m k)).1 w) (ℓ k (otherTwo (m k)).2 w) = 0 := congrFun hw k
    have h1 : 0 ≤ ℓ k (otherTwo (m k)).1 w := by linarith [min_le_left (ℓ k (otherTwo (m k)).1 w) (ℓ k (otherTwo (m k)).2 w)]
    have h2 : 0 ≤ ℓ k (otherTwo (m k)).2 w := by linarith [min_le_right (ℓ k (otherTwo (m k)).1 w) (ℓ k (otherTwo (m k)).2 w)]
    have hsum_w : ∑ j : Fin 3, ℓ k j w = 0 := by
      have := LinearMap.congr_fun (hsum0 k) w
      rw [Fin.sum_univ_three]; simpa using this
    rw [sum_fin3_otherTwo (m k)] at hsum_w
    have hm1 : ℓ k (m k) w ≤ ℓ k (otherTwo (m k)).1 w := by linarith
    have hm2 : ℓ k (m k) w ≤ ℓ k (otherTwo (m k)).2 w := by linarith
    rw [med3_eq_min_otherTwo (f := fun j => ℓ k j w) hm1 hm2, hk]
  obtain ⟨C, hC_pos, hcoerc₀⟩ := coercive_of_homog_zero_only f₀ hf₀_cont hf₀_homog hf₀_zero
  let B : ℝ := ∑ k : Fin d, (|b k (otherTwo (m k)).1| + |b k (otherTwo (m k)).2|)
  have hf_diff : ∀ w, ‖f w - f₀ w‖ ≤ B := by
    intro w
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ => by positivity
    rw [pi_norm_le_iff_of_nonneg hB_nn]
    intro k
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hmin_diff : ∀ u₁ u₂ d₁ d₂ : ℝ, |min (u₁ + d₁) (u₂ + d₂) - min u₁ u₂| ≤ |d₁| + |d₂| := by
      intro u₁ u₂ d₁ d₂
      have h1 : min (u₁ + d₁) (u₂ + d₂) - (|d₁| + |d₂|) ≤ min u₁ u₂ :=
        le_min (by linarith [min_le_left (u₁ + d₁) (u₂ + d₂), le_abs_self d₁, abs_nonneg d₂])
               (by linarith [min_le_right (u₁ + d₁) (u₂ + d₂), le_abs_self d₂, abs_nonneg d₁])
      have h2 : min u₁ u₂ - (|d₁| + |d₂|) ≤ min (u₁ + d₁) (u₂ + d₂) :=
        le_min (by linarith [min_le_left u₁ u₂, neg_abs_le d₁, abs_nonneg d₂])
               (by linarith [min_le_right u₁ u₂, neg_abs_le d₂, abs_nonneg d₁])
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hle_k := hmin_diff (ℓ k (otherTwo (m k)).1 w) (ℓ k (otherTwo (m k)).2 w)
      (b k (otherTwo (m k)).1) (b k (otherTwo (m k)).2)
    have hle_B := Finset.single_le_sum (f := fun k' : Fin d => |b k' (otherTwo (m k')).1| + |b k' (otherTwo (m k')).2|)
      (fun _ _ => by positivity) (Finset.mem_univ k)
    exact le_trans hle_k hle_B
  -- Choose branch (`true` = pick `.1`, `false` = pick `.2`) on each chamber `σ : Fin N → Bool`!
  let pickFirst : (Fin N → Bool) → Fin d → Bool := fun σ k =>
    if h : a₀ k = 0 then decide (b k (otherTwo (m k)).1 ≤ b k (otherTwo (m k)).2)
    else
      let i := (ha_rep k h).choose
      let t := (ha_rep k h).choose_spec.choose
      if 0 < t then !(σ i) else σ i
  have hpick_eq : ∀ (σ : Fin N → Bool) (w : Fin d → ℝ)
      (hw : ∀ i : Fin N, if σ i then 0 ≤ a i w + c i else a i w + c i ≤ 0) (k : Fin d),
      f w k = (if pickFirst σ k then ℓ k (otherTwo (m k)).1 w + b k (otherTwo (m k)).1
               else ℓ k (otherTwo (m k)).2 w + b k (otherTwo (m k)).2) := by
    intro σ w hw k
    dsimp only [f, pickFirst]
    by_cases h0 : a₀ k = 0
    · simp only [dif_pos h0]
      have hEq_w : ℓ k (otherTwo (m k)).1 w = ℓ k (otherTwo (m k)).2 w := by
        have := LinearMap.congr_fun h0 w
        simp only [a₀, LinearMap.sub_apply, LinearMap.zero_apply] at this
        linarith
      rw [hEq_w]
      by_cases hb : b k (otherTwo (m k)).1 ≤ b k (otherTwo (m k)).2
      · simp only [hb, decide_true, ↓reduceIte]
        exact min_eq_left (by linarith)
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact min_eq_right (by linarith [not_le.mp hb])
    · simp only [dif_neg h0]
      let i := (ha_rep k h0).choose
      let t := (ha_rep k h0).choose_spec.choose
      have hspec := (ha_rep k h0).choose_spec.choose_spec
      have hdiff : (ℓ k (otherTwo (m k)).1 w + b k (otherTwo (m k)).1) -
          (ℓ k (otherTwo (m k)).2 w + b k (otherTwo (m k)).2) = t * (a i w + c i) := by
        have h1 := LinearMap.congr_fun hspec.2.1 w
        have h2 := hspec.2.2
        dsimp only [a₀, c₀, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1 h2
        linarith
      have hwi := hw i
      change min (ℓ k (otherTwo (m k)).1 w + b k (otherTwo (m k)).1)
                 (ℓ k (otherTwo (m k)).2 w + b k (otherTwo (m k)).2) =
             if (if 0 < t then !(σ i) else σ i) then ℓ k (otherTwo (m k)).1 w + b k (otherTwo (m k)).1
             else ℓ k (otherTwo (m k)).2 w + b k (otherTwo (m k)).2
      by_cases hpos : 0 < t
      · simp only [if_pos hpos]
        cases hσ : σ i <;> simp only [hσ, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwi ⊢
        · have hle : t * (a i w + c i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hwi
          exact min_eq_left (by linarith)
        · have hge : 0 ≤ t * (a i w + c i) := mul_nonneg (le_of_lt hpos) hwi
          exact min_eq_right (by linarith)
      · simp only [if_neg hpos]
        have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) hspec.1
        cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hwi ⊢
        · have hge : 0 ≤ t * (a i w + c i) := mul_nonneg_of_nonpos_of_nonpos (le_of_lt ht_neg) hwi
          exact min_eq_right (by linarith)
        · have hle : t * (a i w + c i) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht_neg) hwi
          exact min_eq_left (by linarith)
  let Ψ : PAMap d N :=
    { a := a
      c := c
      a_ne := ha_ne
      hyp_distinct := ha_dist
      toFun := f
      continuous_toFun := hf_cont
      coercive := ⟨C, hC_pos, B, fun w => by
        have h1 := hcoerc₀ w
        have h2 := hf_diff w
        have h3 := norm_add_le (f w) (f₀ w - f w)
        have h4 : f w + (f₀ w - f w) = f₀ w := by abel
        rw [h4, norm_sub_rev] at h3
        linarith⟩
      lin := fun σ =>
        { toFun := fun w k =>
            if pickFirst σ k then ℓ k (otherTwo (m k)).1 w else ℓ k (otherTwo (m k)).2 w
          map_add' := fun x y => by ext k; simp only [Pi.add_apply]; split_ifs <;> exact map_add _ _ _
          map_smul' := fun r x => by ext k; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> exact map_smul _ _ _ }
      const := fun σ k =>
        if pickFirst σ k then b k (otherTwo (m k)).1 else b k (otherTwo (m k)).2
      eq_on_region := fun σ w hw => by
        ext k
        have h := hpick_eq σ w hw k
        simp only [Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs at h ⊢ <;> exact h }
  refine ⟨N, Ψ, fun _ _ => rfl, ha_from, ?_⟩
  intro k hne
  exact ha_rep k (sub_ne_zero.mpr hne)

/-- **Theorems B + D Combined (`median_cone_zero_exists`)**:
Given `d ≥ 1` and zero-sum triples of linear functionals `ℓ k 0 + ℓ k 1 + ℓ k 2 = 0` on `ℝ^d`
whose coordinatewise median vanishes only at `0`, there exists a vertex choice `m : Fin d → Fin 3`
such that EVERY shifted cone-min map `Ψ_{m, b}` has a zero `w ∈ ℝ^d`. -/
theorem median_cone_zero_exists {d : ℕ} (hd : 1 ≤ d)
    (ℓ : Fin d → Fin 3 → ((Fin d → ℝ) →ₗ[ℝ] ℝ))
    (hsum0 : ∀ k, ℓ k 0 + ℓ k 1 + ℓ k 2 = 0)
    (hzero : ∀ w : Fin d → ℝ, (∀ k : Fin d, med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w) = 0) → w = 0) :
    ∃ m : Fin d → Fin 3, ∀ b : Fin d → Fin 3 → ℝ,
      ∃ w : Fin d → ℝ, ∀ k : Fin d,
        min (ℓ k (otherTwo (m k)).1 w + b k (otherTwo (m k)).1)
            (ℓ k (otherTwo (m k)).2 w + b k (otherTwo (m k)).2) = 0 := by
  by_cases hd1 : d = 1
  · -- Direct closed-form proof for `d = 1`!
    subst hd1
    let e0 : Fin 1 → ℝ := fun _ => 1
    have hmed_ne : med3 (ℓ 0 0 e0) (ℓ 0 1 e0) (ℓ 0 2 e0) ≠ 0 := by
      intro h0
      have he0 : e0 = 0 := hzero e0 (fun k => by fin_cases k; exact h0)
      have := congrFun he0 0; simp [e0] at this
    -- Pick sign `s ∈ {1, -1}` so that `v := s • e0` has `med3 (ℓ 0 0 v) (ℓ 0 1 v) (ℓ 0 2 v) > 0`!
    let v : Fin 1 → ℝ := if 0 < med3 (ℓ 0 0 e0) (ℓ 0 1 e0) (ℓ 0 2 e0) then e0 else -e0
    have hv_med : 0 < med3 (ℓ 0 0 v) (ℓ 0 1 v) (ℓ 0 2 v) := by
      dsimp only [v]
      split_ifs with hpos
      · exact hpos
      · simp only [map_neg, med3_neg]
        linarith [lt_of_le_of_ne (not_lt.mp hpos) hmed_ne]
    have hv_sum0 : ∑ j : Fin 3, ℓ 0 j v = 0 := by
      have := LinearMap.congr_fun (hsum0 0) v
      rw [Fin.sum_univ_three]; simpa using this
    rcases zero_sum_med3_nonneg hv_sum0 (le_of_lt hv_med) with hall0 | ⟨m0, hm0_neg, hm0_other⟩
    · exfalso
      rw [hall0 0, hall0 1, hall0 2] at hv_med
      simp [med3] at hv_med
    have hca : 0 < ℓ 0 (otherTwo m0).1 v := by
      have h1 := hm0_other (otherTwo m0).1 (otherTwo_ne_left m0)
      have h2 := hm0_other (otherTwo m0).2 (otherTwo_ne_right m0)
      have hmin := med3_eq_min_otherTwo (f := fun j => ℓ 0 j v) (by linarith) (by linarith)
      rw [hmin] at hv_med
      exact lt_of_lt_of_le hv_med (min_le_left _ _)
    have hcb : 0 < ℓ 0 (otherTwo m0).2 v := by
      have h1 := hm0_other (otherTwo m0).1 (otherTwo_ne_left m0)
      have h2 := hm0_other (otherTwo m0).2 (otherTwo_ne_right m0)
      have hmin := med3_eq_min_otherTwo (f := fun j => ℓ 0 j v) (by linarith) (by linarith)
      rw [hmin] at hv_med
      exact lt_of_lt_of_le hv_med (min_le_right _ _)
    refine ⟨fun _ => m0, fun b => ?_⟩
    let t : ℝ := max (-(b 0 (otherTwo m0).1) / ℓ 0 (otherTwo m0).1 v)
                     (-(b 0 (otherTwo m0).2) / ℓ 0 (otherTwo m0).2 v)
    refine ⟨t • v, fun k => ?_⟩
    fin_cases k
    simp only [map_smul, smul_eq_mul]
    change min (t * ℓ 0 (otherTwo m0).1 v + b 0 (otherTwo m0).1)
               (t * ℓ 0 (otherTwo m0).2 v + b 0 (otherTwo m0).2) = 0
    have ht1 : 0 ≤ t * ℓ 0 (otherTwo m0).1 v + b 0 (otherTwo m0).1 := by
      have hle := le_max_left (-(b 0 (otherTwo m0).1) / ℓ 0 (otherTwo m0).1 v)
                              (-(b 0 (otherTwo m0).2) / ℓ 0 (otherTwo m0).2 v)
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hca)
      rw [div_mul_cancel₀ _ (ne_of_gt hca)] at hmul
      dsimp only [t]; linarith
    have ht2 : 0 ≤ t * ℓ 0 (otherTwo m0).2 v + b 0 (otherTwo m0).2 := by
      have hle := le_max_right (-(b 0 (otherTwo m0).1) / ℓ 0 (otherTwo m0).1 v)
                               (-(b 0 (otherTwo m0).2) / ℓ 0 (otherTwo m0).2 v)
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hcb)
      rw [div_mul_cancel₀ _ (ne_of_gt hcb)] at hmul
      dsimp only [t]; linarith
    rcases le_total (-(b 0 (otherTwo m0).1) / ℓ 0 (otherTwo m0).1 v)
                    (-(b 0 (otherTwo m0).2) / ℓ 0 (otherTwo m0).2 v) with hle | hge
    · have ht_eq : t = -(b 0 (otherTwo m0).2) / ℓ 0 (otherTwo m0).2 v := max_eq_right hle
      have h2_zero : t * ℓ 0 (otherTwo m0).2 v + b 0 (otherTwo m0).2 = 0 := by
        rw [ht_eq, div_mul_cancel₀ _ (ne_of_gt hcb)]; ring
      rw [h2_zero, min_eq_right ht1]
    · have ht_eq : t = -(b 0 (otherTwo m0).1) / ℓ 0 (otherTwo m0).1 v := max_eq_left hge
      have h1_zero : t * ℓ 0 (otherTwo m0).1 v + b 0 (otherTwo m0).1 = 0 := by
        rw [ht_eq, div_mul_cancel₀ _ (ne_of_gt hca)]; ring
      rw [h1_zero, min_eq_left ht2]
  · -- General case `d ≥ 2`: use Borsuk-Ulam (`OddPL.countChambers_odd`) + Scaling Stability + Corollary A1!
    have hd2 : 2 ≤ d := by omega
    obtain ⟨M, hM_eq⟩ := buildMedianOddPL ℓ hzero
    -- Build `Ψ₀ m` for every `m : Fin d → Fin 3`!
    have hPsi0_ex : ∀ m : Fin d → Fin 3, ∃ (N : ℕ) (Ψ : PAMap d N),
        (∀ w k, Ψ.toFun w k = min (ℓ k (otherTwo (m k)).1 w) (ℓ k (otherTwo (m k)).2 w)) ∧
        (∀ i : Fin N, ∃ k : Fin d, Ψ.a i = ℓ k (otherTwo (m k)).1 - ℓ k (otherTwo (m k)).2 ∧ Ψ.c i = 0) ∧
        (∀ k : Fin d, ℓ k (otherTwo (m k)).1 ≠ ℓ k (otherTwo (m k)).2 →
          ∃ (i : Fin N) (t : ℝ), t ≠ 0 ∧ ℓ k (otherTwo (m k)).1 - ℓ k (otherTwo (m k)).2 = t • Ψ.a i) := by
      intro m
      obtain ⟨N, Ψ, h1, h2, h3⟩ := buildPsiPAMap ℓ hsum0 hzero m (fun _ _ => 0)
      refine ⟨N, Ψ, fun w k => by simpa using h1 w k, fun i => by
        obtain ⟨k, ha, hc⟩ := h2 i; exact ⟨k, ha, by simpa using hc⟩, fun k hne => ?_⟩
      obtain ⟨i, t, ht, ha, _⟩ := h3 k hne
      exact ⟨i, t, ht, ha⟩
    choose N0 Ψ0 hΨ0_eq hΨ0_from hΨ0_rep using hPsi0_ex
    -- Find ONE common regular value `y` in the box around `(1, ..., 1)` of radius `1/2` (so `∀ k, 0 < y k`)!
    -- Build finite list of proper subspaces for `M.pa` AND all `Ψ0 m` (`c = 0, const = 0` for all of them? Wait: `Ψ0 m` has `c = 0, const = 0`? Check!)
    have hΨ0_c0 : ∀ m i, (Ψ0 m).c i = 0 := fun m i => (hΨ0_from m i).choose_spec.2
    -- Wait: we can package bad1 for ANY `PAMap` cleanly via a helper!
    have hex_bad1 : ∀ {N : ℕ} (F : PAMap d N), ∃ (s : Finset ((Fin d → ℝ) × Submodule ℝ (Fin d → ℝ))),
        (∀ u ∈ s, Module.finrank ℝ u.2 < d) ∧
        (∀ y, (∀ u ∈ s, y - u.1 ∉ u.2) → F.IsRegular y) := by
      intro N F
      choose xh hxh_spec using F.exists_mem_hyp
      let s1 := (Finset.univ.filter (fun σ => ¬ Function.Bijective (F.lin σ))).image
        (fun σ => (F.const σ, LinearMap.range (F.lin σ)))
      let s2 := (Finset.univ : Finset ((Fin N → Bool) × Fin N)).image
        (fun q => (F.lin q.1 (xh q.2) + F.const q.1, (LinearMap.ker (F.a q.2)).map (F.lin q.1)))
      refine ⟨s1 ∪ s2, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨σ, hσ, rfl⟩
          have hnb : ¬ Function.Bijective (F.lin σ) := (Finset.mem_filter.mp hσ).2
          have hnsurj : ¬ Function.Surjective (F.lin σ) := fun hs =>
            hnb ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
          have hne_top : LinearMap.range (F.lin σ) ≠ ⊤ := fun ht => hnsurj (LinearMap.range_eq_top.mp ht)
          have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
          rw [finrank_top, Module.finrank_fin_fun] at hlt; exact hlt
        · rcases Finset.mem_image.mp h2 with ⟨⟨σ, i⟩, _, rfl⟩
          dsimp only
          have hle := Submodule.finrank_map_le (F.lin σ) (LinearMap.ker (F.a i))
          have hk := F.finrank_ker_a i
          omega
      · intro y hy
        refine ⟨fun σ hnb x hEq => ?_, fun σ i x hx0 hEq => ?_⟩
        · have hmem : (F.const σ, LinearMap.range (F.lin σ)) ∈ s1 ∪ s2 :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩, rfl⟩)
          exact hy _ hmem ⟨x, by rw [← hEq]; abel⟩
        · have hmem : (F.lin σ (xh i) + F.const σ, (LinearMap.ker (F.a i)).map (F.lin σ)) ∈ s1 ∪ s2 :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(σ, i), Finset.mem_univ _, rfl⟩)
          apply hy _ hmem
          dsimp only
          refine Submodule.mem_map.mpr ⟨x - xh i, ?_, ?_⟩
          · rw [LinearMap.mem_ker, map_sub]
            have hsp := hxh_spec i; dsimp only [PAMap.evalH] at hx0 hsp; linarith
          · rw [map_sub, ← hEq]; abel
    obtain ⟨badM, hbadM_dim, hbadM_ok⟩ := hex_bad1 M.pa
    choose badΨ hbadΨ_dim hbadΨ_ok using fun m => hex_bad1 (Ψ0 m)
    let badAll : Finset ((Fin d → ℝ) × Submodule ℝ (Fin d → ℝ)) :=
      badM ∪ Finset.univ.biUnion badΨ
    have hbadAll_dim : ∀ u ∈ badAll, Module.finrank ℝ u.2 < d := by
      intro u hu
      rcases Finset.mem_union.mp hu with hM | hΨ
      · exact hbadM_dim u hM
      · rcases Finset.mem_biUnion.mp hΨ with ⟨m, _, hm⟩
        exact hbadΨ_dim m u hm
    obtain ⟨y, hy_box, hy_avoids⟩ := exists_box_not_mem_proper_affine badAll Prod.fst Prod.snd
      hbadAll_dim (fun _ => 1) (by norm_num : (0 : ℝ) < 1 / 2)
    have hy_pos : ∀ k : Fin d, 0 < y k := fun k => by
      have := (abs_lt.mp (hy_box k)).1; linarith
    have hy_regM : M.pa.IsRegular y := hbadM_ok y fun u hu =>
      hy_avoids u (Finset.mem_union_left _ hu)
    have hy_regΨ : ∀ m, (Ψ0 m).IsRegular y := fun m => hbadΨ_ok m y fun u hu =>
      hy_avoids u (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hu⟩))
    -- Disjoint union of preimages: `M⁻¹(y) = ⨆_m (Ψ0 m)⁻¹(y)`!
    obtain ⟨SM, hSM_mem, hSM_card⟩ := M.pa.card_preimage_eq_countChambers hy_regM
    choose SΨ hSΨ_mem hSΨ_card using fun m => (Ψ0 m).card_preimage_eq_countChambers (hy_regΨ m)
    have hdisj : ∀ m₁ m₂ : Fin d → Fin 3, m₁ ≠ m₂ → Disjoint (SΨ m₁) (SΨ m₂) := by
      intro m₁ m₂ hne
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := (hSΨ_mem m₁ w).mp hw1
      have h2 := (hSΨ_mem m₂ w).mp hw2
      have hex_k : ∃ k : Fin d, m₁ k ≠ m₂ k := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨k, hk⟩ := hex_k
      have hpos1 : 0 < min (ℓ k (otherTwo (m₁ k)).1 w) (ℓ k (otherTwo (m₁ k)).2 w) := by
        rw [← hΨ0_eq m₁ w k, h1]; exact hy_pos k
      have hpos2 : 0 < min (ℓ k (otherTwo (m₂ k)).1 w) (ℓ k (otherTwo (m₂ k)).2 w) := by
        rw [← hΨ0_eq m₂ w k, h2]; exact hy_pos k
      have hsum_w : ∑ j : Fin 3, ℓ k j w = 0 := by
        have := LinearMap.congr_fun (hsum0 k) w
        rw [Fin.sum_univ_three]; simpa using this
      have hm1_neg : ℓ k (m₁ k) w < 0 := by
        rw [sum_fin3_otherTwo (m₁ k)] at hsum_w
        linarith [min_le_left (ℓ k (otherTwo (m₁ k)).1 w) (ℓ k (otherTwo (m₁ k)).2 w),
                  min_le_right (ℓ k (otherTwo (m₁ k)).1 w) (ℓ k (otherTwo (m₁ k)).2 w)]
      rcases fin3_eq_or_otherTwo (m₂ k) (m₁ k) with hEq | hL | hR
      · exact hk hEq
      · rw [hL] at hm1_neg; linarith [min_le_left (ℓ k (otherTwo (m₂ k)).1 w) (ℓ k (otherTwo (m₂ k)).2 w)]
      · rw [hR] at hm1_neg; linarith [min_le_right (ℓ k (otherTwo (m₂ k)).1 w) (ℓ k (otherTwo (m₂ k)).2 w)]
    have hSM_eq : SM = Finset.univ.biUnion SΨ := by
      ext w
      rw [hSM_mem, Finset.mem_biUnion]
      constructor
      · intro hMw
        -- For each `k`, `med3 = y k > 0`, so unique `m k` with `ℓ k (m k) w < 0`!
        have hm_ex : ∀ k : Fin d, ∃ m_k : Fin 3,
            min (ℓ k (otherTwo m_k).1 w) (ℓ k (otherTwo m_k).2 w) = y k := by
          intro k
          have hmk : med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w) = y k := by rw [← hM_eq w k, hMw]
          have hsum_w : ∑ j : Fin 3, ℓ k j w = 0 := by
            have := LinearMap.congr_fun (hsum0 k) w
            rw [Fin.sum_univ_three]; simpa using this
          rcases zero_sum_med3_nonneg hsum_w (le_of_lt (hmk ▸ hy_pos k)) with hall0 | ⟨m_k, hm_neg, hm_oth⟩
          · exfalso; rw [hall0 0, hall0 1, hall0 2] at hmk; simp [med3] at hmk; linarith [hy_pos k]
          refine ⟨m_k, ?_⟩
          have h1 := hm_oth (otherTwo m_k).1 (otherTwo_ne_left m_k)
          have h2 := hm_oth (otherTwo m_k).2 (otherTwo_ne_right m_k)
          rw [← med3_eq_min_otherTwo (f := fun j => ℓ k j w) (by linarith) (by linarith), hmk]
        choose m hm using hm_ex
        refine ⟨m, Finset.mem_univ m, (hSΨ_mem m w).mpr ?_⟩
        ext k; rw [hΨ0_eq m w k]; exact hm k
      · rintro ⟨m, _, hw⟩
        have hΨw := (hSΨ_mem m w).mp hw
        ext k
        rw [hM_eq w k]
        have hk : min (ℓ k (otherTwo (m k)).1 w) (ℓ k (otherTwo (m k)).2 w) = y k := by
          rw [← hΨ0_eq m w k, hΨw]
        have h1 : 0 < ℓ k (otherTwo (m k)).1 w :=
          lt_of_lt_of_le (hy_pos k) (hk ▸ min_le_left _ _)
        have h2 : 0 < ℓ k (otherTwo (m k)).2 w :=
          lt_of_lt_of_le (hy_pos k) (hk ▸ min_le_right _ _)
        have hsum_w : ∑ j : Fin 3, ℓ k j w = 0 := by
          have := LinearMap.congr_fun (hsum0 k) w
          rw [Fin.sum_univ_three]; simpa using this
        rw [sum_fin3_otherTwo (m k)] at hsum_w
        rw [med3_eq_min_otherTwo (f := fun j => ℓ k j w) (by linarith) (by linarith), hk]
    have hsum_card : M.pa.countChambers y = ∑ m : Fin d → Fin 3, (Ψ0 m).countChambers y := by
      rw [← hSM_card, hSM_eq, Finset.card_biUnion (fun m₁ _ m₂ _ hne => hdisj m₁ m₂ hne)]
      exact Finset.sum_congr rfl fun m _ => hSΨ_card m
    have hM_odd : M.pa.countChambers y % 2 = 1 := M.countChambers_odd d hd y hy_regM
    -- Some `m` has `(Ψ0 m).countChambers y % 2 = 1`!
    have hex_odd_m : ∃ m : Fin d → Fin 3, (Ψ0 m).countChambers y % 2 = 1 := by
      by_contra hall
      push Not at hall
      have heven : ∀ m : Fin d → Fin 3, (Ψ0 m).countChambers y % 2 = 0 := fun m => by
        have := hall m; omega
      have htot_even : (∑ m : Fin d → Fin 3, (Ψ0 m).countChambers y) % 2 = 0 := by
        have haux : ∀ (s : Finset (Fin d → Fin 3)), (∀ m ∈ s, (Ψ0 m).countChambers y % 2 = 0) →
            (∑ m ∈ s, (Ψ0 m).countChambers y) % 2 = 0 := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s' ha ih =>
            rw [Finset.sum_insert ha]
            have h1 := hs a (Finset.mem_insert_self a s')
            have h2 := ih fun m hm => hs m (Finset.mem_insert_of_mem hm)
            omega
        exact haux Finset.univ (fun m _ => heven m)
      omega
    obtain ⟨m, hm_odd⟩ := hex_odd_m
    -- Now prove that for EVERY shift `b`, `Ψ_{m, b}` has a zero!
    refine ⟨m, fun b => ?_⟩
    obtain ⟨Nb, Ψb, hΨb_eq, hΨb_from, hΨb_rep⟩ := buildPsiPAMap ℓ hsum0 hzero m b
    -- For every `u ∈ SΨ m`, `u` lies in a unique open chamber `σ_u` of `Ψ0 m` with bijective `A_u = (Ψ0 m).lin σ_u`!
    let S₀ : Finset (Fin d → ℝ) := SΨ m
    have hS₀_card : S₀.card % 2 = 1 := by rw [hSΨ_card m]; exact hm_odd
    have hu_strict : ∀ u ∈ S₀, ∀ k : Fin d, ℓ k (otherTwo (m k)).1 ≠ ℓ k (otherTwo (m k)).2 →
        ℓ k (otherTwo (m k)).1 u ≠ ℓ k (otherTwo (m k)).2 u := by
      intro u hu k hne hEq
      obtain ⟨i, t, ht_ne, ha_eq⟩ := hΨ0_rep m k hne
      have hi0 : (Ψ0 m).evalH i u = 0 := by
        change (Ψ0 m).a i u + (Ψ0 m).c i = 0
        rw [hΨ0_c0 m i, add_zero]
        have h1 := LinearMap.congr_fun ha_eq u
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
        have : t * (Ψ0 m).a i u = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left ht_ne
      let σ := fun j => decide (0 ≤ (Ψ0 m).evalH j u)
      have hcl := (Ψ0 m).mem_closedReg_sign u
      have hlin : (Ψ0 m).lin σ u + (Ψ0 m).const σ = y := by
        rw [← (Ψ0 m).eq_on_region σ u hcl]; exact (hSΨ_mem m u).mp hu
      exact (hy_regΨ m).2 σ i u hi0 hlin
    -- For each `u ∈ S₀`, build the exact linear part `A_u` (bijective!) and constant `c_u`!
    let pickB : (Fin d → ℝ) → Fin d → Bool := fun u k =>
      if ℓ k (otherTwo (m k)).1 = ℓ k (otherTwo (m k)).2 then
        decide (b k (otherTwo (m k)).1 ≤ b k (otherTwo (m k)).2)
      else decide (ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u)
    let linOf : (Fin d → Bool) → ((Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := fun τ =>
      { toFun := fun w k => if τ k then ℓ k (otherTwo (m k)).1 w else ℓ k (otherTwo (m k)).2 w
        map_add' := fun x y => by ext k; simp only [Pi.add_apply]; split_ifs <;> exact map_add _ _ _
        map_smul' := fun r x => by ext k; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> exact map_smul _ _ _ }
    let constOf : (Fin d → Bool) → (Fin d → ℝ) := fun τ k =>
      if τ k then b k (otherTwo (m k)).1 else b k (otherTwo (m k)).2
    have hAu_bij : ∀ u ∈ S₀, Function.Bijective (linOf (pickB u)) := by
      intro u hu
      let σ := fun j => decide (0 ≤ (Ψ0 m).evalH j u)
      have hcl := (Ψ0 m).mem_closedReg_sign u
      have hlin_u : (Ψ0 m).lin σ u + (Ψ0 m).const σ = y := by
        rw [← (Ψ0 m).eq_on_region σ u hcl]; exact (hSΨ_mem m u).mp hu
      have hσ_bij : Function.Bijective ((Ψ0 m).lin σ) := by
        by_contra hnb; exact (hy_regΨ m).1 σ hnb u hlin_u
      -- Show `linOf (pickB u) = (Ψ0 m).lin σ` (since both agree on an open neighborhood of `u`!)
      have hopen_u : u ∈ (Ψ0 m).openReg σ := by
        intro i
        have hne0 : (Ψ0 m).evalH i u ≠ 0 := fun h0 => (hy_regΨ m).2 σ i u h0 hlin_u
        by_cases hpos : 0 ≤ (Ψ0 m).evalH i u
        · simp only [σ, hpos, decide_true, ↓reduceIte]
          exact lt_of_le_of_ne hpos (Ne.symm hne0)
        · simp only [σ, hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact lt_of_le_of_ne (le_of_not_ge hpos) hne0
      have hEq_lin : linOf (pickB u) = (Ψ0 m).lin σ := by
        apply LinearMap.ext; intro v
        -- For tiny `ε > 0`, `u + ε • v` stays in `openReg σ` AND keeps all strict inequalities of `pickB u`!
        have hsmall : ∃ ε : ℝ, 0 < ε ∧ u + ε • v ∈ (Ψ0 m).closedReg σ ∧
            ∀ k : Fin d, ℓ k (otherTwo (m k)).1 ≠ ℓ k (otherTwo (m k)).2 →
              ((ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u →
                ℓ k (otherTwo (m k)).1 (u + ε • v) < ℓ k (otherTwo (m k)).2 (u + ε • v)) ∧
               (ℓ k (otherTwo (m k)).2 u < ℓ k (otherTwo (m k)).1 u →
                ℓ k (otherTwo (m k)).2 (u + ε • v) < ℓ k (otherTwo (m k)).1 (u + ε • v))) := by
          have h1 : ∀ᶠ ε in nhds (0 : ℝ), u + ε • v ∈ (Ψ0 m).openReg σ := by
            have hcont : Continuous (fun ε : ℝ => u + ε • v) := continuous_const.add (continuous_id.smul continuous_const)
            have hopen_set : IsOpen ((Ψ0 m).openReg σ) := by
              have : (Ψ0 m).openReg σ = ⋂ i : Fin (N0 m), {x | if σ i then 0 < (Ψ0 m).evalH i x else (Ψ0 m).evalH i x < 0} := by
                ext x; simp [PAMap.openReg]
              rw [this]; refine isOpen_iInter_of_finite fun i => ?_
              have hc : Continuous (fun x => (Ψ0 m).evalH i x) := ((Ψ0 m).a i).continuous_of_finiteDimensional.add continuous_const
              cases σ i <;> simp [isOpen_lt hc continuous_const, isOpen_lt continuous_const hc]
            exact hcont.continuousAt (hopen_set.mem_nhds (by simpa using hopen_u))
          have h2 : ∀ k : Fin d, ∀ᶠ ε in nhds (0 : ℝ),
              ℓ k (otherTwo (m k)).1 ≠ ℓ k (otherTwo (m k)).2 →
              ((ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u →
                ℓ k (otherTwo (m k)).1 (u + ε • v) < ℓ k (otherTwo (m k)).2 (u + ε • v)) ∧
               (ℓ k (otherTwo (m k)).2 u < ℓ k (otherTwo (m k)).1 u →
                ℓ k (otherTwo (m k)).2 (u + ε • v) < ℓ k (otherTwo (m k)).1 (u + ε • v))) := by
            intro k
            by_cases hne : ℓ k (otherTwo (m k)).1 = ℓ k (otherTwo (m k)).2
            · exact Filter.Eventually.of_forall fun _ h => absurd hne h
            · have hdiff_cont : Continuous (fun ε : ℝ => ℓ k (otherTwo (m k)).1 (u + ε • v) - ℓ k (otherTwo (m k)).2 (u + ε • v)) := by
                simp only [map_add, map_smul, smul_eq_mul]; fun_prop
              rcases lt_or_gt_of_ne (hu_strict u hu k hne) with hlt | hgt
              · have hev : ∀ᶠ ε in nhds (0 : ℝ), ℓ k (otherTwo (m k)).1 (u + ε • v) - ℓ k (otherTwo (m k)).2 (u + ε • v) < 0 :=
                  hdiff_cont.continuousAt (isOpen_Iio.mem_nhds (by simpa using sub_neg.mpr hlt))
                exact hev.mono fun ε hε _ => ⟨fun _ => sub_neg.mp hε, fun h => by linarith⟩
              · have hev : ∀ᶠ ε in nhds (0 : ℝ), 0 < ℓ k (otherTwo (m k)).1 (u + ε • v) - ℓ k (otherTwo (m k)).2 (u + ε • v) :=
                  hdiff_cont.continuousAt (isOpen_Ioi.mem_nhds (by simpa using sub_pos.mpr hgt))
                exact hev.mono fun ε hε _ => ⟨fun h => by linarith, fun _ => sub_pos.mp hε⟩
          have hboth := h1.and (Filter.eventually_all.mpr h2)
          obtain ⟨δ, hδ_pos, hδ_ok⟩ := Metric.eventually_nhds_iff.mp hboth
          have hmem := hδ_ok (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)
          exact ⟨δ / 2, half_pos hδ_pos, (Ψ0 m).openReg_subset_closedReg σ hmem.1, hmem.2⟩
        obtain ⟨ε, hε_pos, hcl_uv, hord_uv⟩ := hsmall
        have hF_u : (Ψ0 m).toFun u = linOf (pickB u) u := by
          ext k; rw [hΨ0_eq m u k]
          dsimp only [linOf, pickB, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hEq : ℓ k (otherTwo (m k)).1 = ℓ k (otherTwo (m k)).2
          · simp only [if_pos hEq]; have h1 := LinearMap.congr_fun hEq u; rw [h1, min_self]; split_ifs <;> rfl
          · simp only [if_neg hEq]
            by_cases hlt : ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u
            · simp only [hlt, decide_true, ↓reduceIte]; exact min_eq_left (le_of_lt hlt)
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact min_eq_right (not_lt.mp hlt)
        have hF_uv : (Ψ0 m).toFun (u + ε • v) = linOf (pickB u) (u + ε • v) := by
          ext k; rw [hΨ0_eq m (u + ε • v) k]
          dsimp only [linOf, pickB, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hEq : ℓ k (otherTwo (m k)).1 = ℓ k (otherTwo (m k)).2
          · simp only [if_pos hEq]; have h1 := LinearMap.congr_fun hEq (u + ε • v); rw [h1, min_self]; split_ifs <;> rfl
          · simp only [if_neg hEq]
            by_cases hlt : ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u
            · simp only [hlt, decide_true, ↓reduceIte]; exact min_eq_left (le_of_lt ((hord_uv k hEq).1 hlt))
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hgt : ℓ k (otherTwo (m k)).2 u < ℓ k (otherTwo (m k)).1 u :=
                lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hu_strict u hu k hEq))
              exact min_eq_right (le_of_lt ((hord_uv k hEq).2 hgt))
        have hlin_uv := (Ψ0 m).eq_on_region σ (u + ε • v) hcl_uv
        have hlin_u' := (Ψ0 m).eq_on_region σ u hcl
        have hsub : (Ψ0 m).toFun (u + ε • v) - (Ψ0 m).toFun u = ε • ((Ψ0 m).lin σ v) := by
          rw [hlin_uv, hlin_u', map_add, map_smul]; abel
        have hsub2 : linOf (pickB u) (u + ε • v) - linOf (pickB u) u = ε • (linOf (pickB u) v) := by
          rw [map_add, map_smul]; abel
        rw [hF_uv, hF_u, hsub2] at hsub
        exact smul_right_injective (Fin d → ℝ) (ne_of_gt hε_pos) hsub
      rwa [hEq_lin]
    -- Now choose huge `T > 0` so that:
    -- (1) For every `u ∈ S₀`, `x_u(T) = T • u - A_u⁻¹ c_u` solves `Ψb (x_u(T)) = T • y` with strict signs!
    -- (2) Every `x` with `Ψb x = T • y` satisfies `x = x_u(T)` for a unique `u ∈ S₀`!
    let xCand : (u : Fin d → ℝ) → (u ∈ S₀) → ℝ → (Fin d → ℝ) := fun u hu T =>
      T • u - (LinearEquiv.ofBijective (linOf (pickB u)) (hAu_bij u hu)).symm (constOf (pickB u))
    have hxCand_large : ∀ (u : Fin d → ℝ) (hu : u ∈ S₀), ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀,
        Ψb.toFun (xCand u hu T) = T • y ∧
        (∀ i : Fin Nb, Ψb.evalH i (xCand u hu T) ≠ 0) ∧
        Function.Bijective (Ψb.lin (fun i => decide (0 < Ψb.evalH i (xCand u hu T)))) := by
      intro u hu
      let eA := LinearEquiv.ofBijective (linOf (pickB u)) (hAu_bij u hu)
      let shiftVec : Fin d → ℝ := eA.symm (constOf (pickB u))
      -- For every k with `ℓ k a ≠ ℓ k b`, `T * (ℓ k a u - ℓ k b u) + O(1)` keeps strict sign for large T!
      have hT_k : ∀ k : Fin d, ∃ Tk : ℝ, 0 < Tk ∧ (ℓ k (otherTwo (m k)).1 ≠ ℓ k (otherTwo (m k)).2 → ∀ T ≥ Tk,
          (ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u →
            ℓ k (otherTwo (m k)).1 (T • u - shiftVec) + b k (otherTwo (m k)).1 <
            ℓ k (otherTwo (m k)).2 (T • u - shiftVec) + b k (otherTwo (m k)).2) ∧
          (ℓ k (otherTwo (m k)).2 u < ℓ k (otherTwo (m k)).1 u →
            ℓ k (otherTwo (m k)).2 (T • u - shiftVec) + b k (otherTwo (m k)).2 <
            ℓ k (otherTwo (m k)).1 (T • u - shiftVec) + b k (otherTwo (m k)).1)) := by
        intro k
        by_cases hne : ℓ k (otherTwo (m k)).1 = ℓ k (otherTwo (m k)).2
        · exact ⟨1, zero_lt_one, fun h => absurd hne h⟩
        · let gap := |ℓ k (otherTwo (m k)).1 u - ℓ k (otherTwo (m k)).2 u|
          have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr (hu_strict u hu k hne))
          let err := |ℓ k (otherTwo (m k)).1 shiftVec - ℓ k (otherTwo (m k)).2 shiftVec| +
                     |b k (otherTwo (m k)).1 - b k (otherTwo (m k)).2| + 1
          have herr : 0 < err := by positivity
          refine ⟨err / gap + 1, by positivity, fun _ T hT => ?_⟩
          have hTgap : err < T * gap := by
            have h1 : err / gap < T := by linarith
            have := mul_lt_mul_of_pos_right h1 hgap
            rwa [div_mul_cancel₀ _ (ne_of_gt hgap)] at this
          have hdiff_eq : (ℓ k (otherTwo (m k)).1 (T • u - shiftVec) + b k (otherTwo (m k)).1) -
              (ℓ k (otherTwo (m k)).2 (T • u - shiftVec) + b k (otherTwo (m k)).2) =
              T * (ℓ k (otherTwo (m k)).1 u - ℓ k (otherTwo (m k)).2 u) -
              (ℓ k (otherTwo (m k)).1 shiftVec - ℓ k (otherTwo (m k)).2 shiftVec) +
              (b k (otherTwo (m k)).1 - b k (otherTwo (m k)).2) := by
            rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
          have hbound : |(ℓ k (otherTwo (m k)).1 shiftVec - ℓ k (otherTwo (m k)).2 shiftVec)| +
              |b k (otherTwo (m k)).1 - b k (otherTwo (m k)).2| < err := by dsimp only [err]; linarith
          constructor
          · intro hlt
            have hgap_eq : gap = -(ℓ k (otherTwo (m k)).1 u - ℓ k (otherTwo (m k)).2 u) :=
              abs_of_neg (sub_neg.mpr hlt)
            have hTprod : T * (ℓ k (otherTwo (m k)).1 u - ℓ k (otherTwo (m k)).2 u) = -(T * gap) := by
              rw [hgap_eq]; ring
            have h1 := le_abs_self (ℓ k (otherTwo (m k)).1 shiftVec - ℓ k (otherTwo (m k)).2 shiftVec)
            have h2 := neg_abs_le (ℓ k (otherTwo (m k)).1 shiftVec - ℓ k (otherTwo (m k)).2 shiftVec)
            have h3 := le_abs_self (b k (otherTwo (m k)).1 - b k (otherTwo (m k)).2)
            linarith
          · intro hgt
            have hgap_eq : gap = ℓ k (otherTwo (m k)).1 u - ℓ k (otherTwo (m k)).2 u :=
              abs_of_pos (sub_pos.mpr hgt)
            have hTprod : T * (ℓ k (otherTwo (m k)).1 u - ℓ k (otherTwo (m k)).2 u) = T * gap := by
              rw [hgap_eq]
            have h1 := le_abs_self (ℓ k (otherTwo (m k)).1 shiftVec - ℓ k (otherTwo (m k)).2 shiftVec)
            have h2 := neg_abs_le (b k (otherTwo (m k)).1 - b k (otherTwo (m k)).2)
            linarith
      choose Tk hTk_pos hTk_ok using hT_k
      let T₀ : ℝ := (insert (1 : ℝ) (Finset.univ.image Tk)).max' (Finset.insert_nonempty 1 _)
      have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (Finset.le_max' _ 1 (Finset.mem_insert_self 1 _))
      refine ⟨T₀, hT₀_pos, fun T hT => ?_⟩
      have hT_k_ge : ∀ k, Tk k ≤ T := fun k => le_trans
        (Finset.le_max' _ (Tk k) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))) hT
      have hAu_u : linOf (pickB u) u = y := by
        have h1 : (Ψ0 m).toFun u = y := (hSΨ_mem m u).mp hu
        rw [← h1]; ext k; rw [hΨ0_eq m u k]
        dsimp only [linOf, pickB, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hEq : ℓ k (otherTwo (m k)).1 = ℓ k (otherTwo (m k)).2
        · simp only [if_pos hEq]; have h' := LinearMap.congr_fun hEq u; rw [h', min_self]; split_ifs <;> rfl
        · simp only [if_neg hEq]
          by_cases hlt : ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u
          · simp only [hlt, decide_true, ↓reduceIte]; exact (min_eq_left (le_of_lt hlt)).symm
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (min_eq_right (not_lt.mp hlt)).symm
      have hx_eval : Ψb.toFun (xCand u hu T) = T • y := by
        ext k; rw [hΨb_eq]
        have hlin_val : linOf (pickB u) (xCand u hu T) + constOf (pickB u) = T • y := by
          change eA (T • u - eA.symm (constOf (pickB u))) + constOf (pickB u) = T • y
          rw [map_sub, map_smul, eA.apply_symm_apply]
          change T • linOf (pickB u) u - constOf (pickB u) + constOf (pickB u) = T • y
          rw [hAu_u]; abel
        have hk_val := congrFun hlin_val k
        rw [← hk_val]
        simp only [Pi.add_apply, linOf, constOf, LinearMap.coe_mk, AddHom.coe_mk, pickB]
        by_cases hEq : ℓ k (otherTwo (m k)).1 = ℓ k (otherTwo (m k)).2
        · simp only [if_pos hEq]
          have h1 := LinearMap.congr_fun hEq (xCand u hu T); rw [h1]
          by_cases hb : b k (otherTwo (m k)).1 ≤ b k (otherTwo (m k)).2
          · simp only [hb, decide_true, ↓reduceIte]; exact min_eq_left (by linarith)
          · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]; exact min_eq_right (by linarith [not_le.mp hb])
        · simp only [if_neg hEq]
          by_cases hlt : ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u
          · simp only [hlt, decide_true, ↓reduceIte]
            exact min_eq_left (le_of_lt ((hTk_ok k hEq T (hT_k_ge k)).1 hlt))
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hgt : ℓ k (otherTwo (m k)).2 u < ℓ k (otherTwo (m k)).1 u :=
              lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hu_strict u hu k hEq))
            exact min_eq_right (le_of_lt ((hTk_ok k hEq T (hT_k_ge k)).2 hgt))
      have hx_open : ∀ i : Fin Nb, Ψb.evalH i (xCand u hu T) ≠ 0 := by
        intro i h0
        obtain ⟨k, ha_eq, hc_eq⟩ := hΨb_from i
        have hne_k : ℓ k (otherTwo (m k)).1 ≠ ℓ k (otherTwo (m k)).2 := by
          intro hEq; apply Ψb.a_ne i; rw [ha_eq, hEq, sub_self]
        have hdiff0 : (ℓ k (otherTwo (m k)).1 (xCand u hu T) + b k (otherTwo (m k)).1) -
            (ℓ k (otherTwo (m k)).2 (xCand u hu T) + b k (otherTwo (m k)).2) = 0 := by
          dsimp only [PAMap.evalH] at h0
          rw [ha_eq, hc_eq] at h0; simp only [LinearMap.sub_apply] at h0; linarith
        rcases lt_or_gt_of_ne (hu_strict u hu k hne_k) with hlt | hgt
        · linarith [(hTk_ok k hne_k T (hT_k_ge k)).1 hlt]
        · linarith [(hTk_ok k hne_k T (hT_k_ge k)).2 hgt]
      have hx_bij : Function.Bijective (Ψb.lin (fun i => decide (0 < Ψb.evalH i (xCand u hu T)))) := by
        let σ := fun i => decide (0 < Ψb.evalH i (xCand u hu T))
        have hEq_lin : Ψb.lin σ = linOf (pickB u) := by
          apply LinearMap.ext; intro v
          -- On a small neighborhood of `xCand u hu T`, both `Ψb.lin σ` and `linOf (pickB u)` equal `Ψb.toFun - const`!
          have hcl_x : xCand u hu T ∈ Ψb.closedReg σ := by
            intro i; dsimp only [σ]
            by_cases h : 0 < Ψb.evalH i (xCand u hu T)
            · simp [h, le_of_lt h]
            · simp [h, not_lt.mp h]
          have hopen_x : xCand u hu T ∈ Ψb.openReg σ := by
            intro i; have hne := hx_open i; have hi := hcl_x i
            cases hs : σ i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
            · exact lt_of_le_of_ne hi hne
            · exact lt_of_le_of_ne hi (Ne.symm hne)
          have hsmall : ∃ ε : ℝ, 0 < ε ∧ xCand u hu T + ε • v ∈ Ψb.closedReg σ ∧
              ∀ k : Fin d, ℓ k (otherTwo (m k)).1 ≠ ℓ k (otherTwo (m k)).2 →
                ((ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u →
                  ℓ k (otherTwo (m k)).1 (xCand u hu T + ε • v) + b k (otherTwo (m k)).1 <
                  ℓ k (otherTwo (m k)).2 (xCand u hu T + ε • v) + b k (otherTwo (m k)).2) ∧
                 (ℓ k (otherTwo (m k)).2 u < ℓ k (otherTwo (m k)).1 u →
                  ℓ k (otherTwo (m k)).2 (xCand u hu T + ε • v) + b k (otherTwo (m k)).2 <
                  ℓ k (otherTwo (m k)).1 (xCand u hu T + ε • v) + b k (otherTwo (m k)).1)) := by
            have h1 : ∀ᶠ ε in nhds (0 : ℝ), xCand u hu T + ε • v ∈ Ψb.openReg σ := by
              have hc : Continuous (fun ε : ℝ => xCand u hu T + ε • v) :=
                continuous_const.add (continuous_id.smul continuous_const)
              have ho : IsOpen (Ψb.openReg σ) := by
                have : Ψb.openReg σ = ⋂ i : Fin Nb, {x | if σ i then 0 < Ψb.evalH i x else Ψb.evalH i x < 0} := by
                  ext x; simp [PAMap.openReg]
                rw [this]; refine isOpen_iInter_of_finite fun i => ?_
                have hc' : Continuous (fun x => Ψb.evalH i x) := (Ψb.a i).continuous_of_finiteDimensional.add continuous_const
                cases σ i <;> simp [isOpen_lt hc' continuous_const, isOpen_lt continuous_const hc']
              exact hc.continuousAt (ho.mem_nhds (by simpa using hopen_x))
            have h2 : ∀ k : Fin d, ∀ᶠ ε in nhds (0 : ℝ),
                ℓ k (otherTwo (m k)).1 ≠ ℓ k (otherTwo (m k)).2 →
                ((ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u →
                  ℓ k (otherTwo (m k)).1 (xCand u hu T + ε • v) + b k (otherTwo (m k)).1 <
                  ℓ k (otherTwo (m k)).2 (xCand u hu T + ε • v) + b k (otherTwo (m k)).2) ∧
                 (ℓ k (otherTwo (m k)).2 u < ℓ k (otherTwo (m k)).1 u →
                  ℓ k (otherTwo (m k)).2 (xCand u hu T + ε • v) + b k (otherTwo (m k)).2 <
                  ℓ k (otherTwo (m k)).1 (xCand u hu T + ε • v) + b k (otherTwo (m k)).1)) := by
              intro k
              by_cases hEq : ℓ k (otherTwo (m k)).1 = ℓ k (otherTwo (m k)).2
              · exact Filter.Eventually.of_forall fun _ h => absurd hEq h
              · have hc' : Continuous (fun ε : ℝ =>
                    (ℓ k (otherTwo (m k)).1 (xCand u hu T + ε • v) + b k (otherTwo (m k)).1) -
                    (ℓ k (otherTwo (m k)).2 (xCand u hu T + ε • v) + b k (otherTwo (m k)).2)) := by
                  simp only [map_add, map_smul, smul_eq_mul]; fun_prop
                rcases lt_or_gt_of_ne (hu_strict u hu k hEq) with hlt | hgt
                · have hlt0 := (hTk_ok k hEq T (hT_k_ge k)).1 hlt
                  have hev : ∀ᶠ ε in nhds (0 : ℝ),
                      (ℓ k (otherTwo (m k)).1 (xCand u hu T + ε • v) + b k (otherTwo (m k)).1) -
                      (ℓ k (otherTwo (m k)).2 (xCand u hu T + ε • v) + b k (otherTwo (m k)).2) < 0 :=
                    hc'.continuousAt (isOpen_Iio.mem_nhds (by rw [zero_smul, add_zero]; exact sub_neg.mpr hlt0))
                  exact hev.mono fun ε hε _ => ⟨fun _ => sub_neg.mp hε, fun h => by linarith⟩
                · have hgt0 := (hTk_ok k hEq T (hT_k_ge k)).2 hgt
                  have hev : ∀ᶠ ε in nhds (0 : ℝ),
                      0 < (ℓ k (otherTwo (m k)).1 (xCand u hu T + ε • v) + b k (otherTwo (m k)).1) -
                          (ℓ k (otherTwo (m k)).2 (xCand u hu T + ε • v) + b k (otherTwo (m k)).2) :=
                    hc'.continuousAt (isOpen_Ioi.mem_nhds (by rw [zero_smul, add_zero]; exact sub_pos.mpr hgt0))
                  exact hev.mono fun ε hε _ => ⟨fun h => by linarith, fun _ => sub_pos.mp hε⟩
            obtain ⟨δ, hδ_pos, hδ_ok⟩ := Metric.eventually_nhds_iff.mp (h1.and (Filter.eventually_all.mpr h2))
            have hmem := hδ_ok (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)
            exact ⟨δ / 2, half_pos hδ_pos, Ψb.openReg_subset_closedReg σ hmem.1, hmem.2⟩
          obtain ⟨ε, hε_pos, hcl_xv, hord_xv⟩ := hsmall
          have hF_xv : Ψb.toFun (xCand u hu T + ε • v) = linOf (pickB u) (xCand u hu T + ε • v) + constOf (pickB u) := by
            ext k; rw [hΨb_eq]
            simp only [Pi.add_apply, linOf, constOf, LinearMap.coe_mk, AddHom.coe_mk, pickB]
            by_cases hEq : ℓ k (otherTwo (m k)).1 = ℓ k (otherTwo (m k)).2
            · simp only [if_pos hEq]
              have h1 := LinearMap.congr_fun hEq (xCand u hu T + ε • v); rw [h1]
              by_cases hb : b k (otherTwo (m k)).1 ≤ b k (otherTwo (m k)).2
              · simp only [hb, decide_true, ↓reduceIte]; exact min_eq_left (by linarith)
              · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]; exact min_eq_right (by linarith [not_le.mp hb])
            · simp only [if_neg hEq]
              by_cases hlt : ℓ k (otherTwo (m k)).1 u < ℓ k (otherTwo (m k)).2 u
              · simp only [hlt, decide_true, ↓reduceIte]
                exact min_eq_left (le_of_lt ((hord_xv k hEq).1 hlt))
              · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hgt : ℓ k (otherTwo (m k)).2 u < ℓ k (otherTwo (m k)).1 u :=
                  lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hu_strict u hu k hEq))
                exact min_eq_right (le_of_lt ((hord_xv k hEq).2 hgt))
          have hF_x : Ψb.toFun (xCand u hu T) = linOf (pickB u) (xCand u hu T) + constOf (pickB u) := by
            rw [hx_eval]
            change T • y = eA (T • u - eA.symm (constOf (pickB u))) + constOf (pickB u)
            rw [map_sub, map_smul, eA.apply_symm_apply]
            change T • y = T • linOf (pickB u) u - constOf (pickB u) + constOf (pickB u)
            rw [hAu_u]; abel
          have h1 := Ψb.eq_on_region σ (xCand u hu T + ε • v) hcl_xv
          have h2 := Ψb.eq_on_region σ (xCand u hu T) hcl_x
          have hsub : Ψb.toFun (xCand u hu T + ε • v) - Ψb.toFun (xCand u hu T) = ε • (Ψb.lin σ v) := by
            rw [h1, h2, map_add, map_smul]; abel
          have hsub2 : Ψb.toFun (xCand u hu T + ε • v) - Ψb.toFun (xCand u hu T) = ε • (linOf (pickB u) v) := by
            rw [hF_xv, hF_x, map_add, map_smul]; abel
          exact smul_right_injective (Fin d → ℝ) (ne_of_gt hε_pos) (hsub.symm.trans hsub2)
        rw [hEq_lin]; exact hAu_bij u hu
      exact ⟨hx_eval, hx_open, hx_bij⟩
    -- (2) For sufficiently large `T > 0`, EVERY solution `x` of `Ψb x = T • y` equals `xCand u hu T` for some `u ∈ S₀`!
    have hT_no_extra : ∃ T₁ > 0, ∀ T ≥ T₁, ∀ x : Fin d → ℝ, Ψb.toFun x = T • y →
        ∃ (u : Fin d → ℝ) (hu : u ∈ S₀), x = xCand u hu T := by
      by_contra hno
      push Not at hno
      have hseq : ∀ k : ℕ, ∃ T x, (k : ℝ) + 1 ≤ T ∧ Ψb.toFun x = T • y ∧
          ∀ (u : Fin d → ℝ) (hu : u ∈ S₀), x ≠ xCand u hu T := by
        intro k
        obtain ⟨T, hT, x, hFx, hne⟩ := hno ((k : ℝ) + 1) (by positivity)
        exact ⟨T, x, hT, hFx, hne⟩
      choose Tk xk hTk_ge hxk_eq hxk_ne using hseq
      let uk : ℕ → (Fin d → ℝ) := fun k => (Tk k)⁻¹ • xk k
      have hTk_pos : ∀ k, 0 < Tk k := fun k => lt_of_lt_of_le (by positivity) (hTk_ge k)
      -- Boundedness of `uk`:
      rcases Ψb.coercive with ⟨C, hC_pos, K, hcoerc⟩
      let R : ℝ := (‖y‖ + |K|) / C
      have huk_ball : ∀ k : ℕ, uk k ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
        intro k
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := hcoerc (xk k); rw [hxk_eq k, norm_smul, Real.norm_eq_abs, abs_of_pos (hTk_pos k)] at h1
        have hT1 : 1 ≤ Tk k := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hTk_ge k)
        have hle : C * ‖xk k‖ ≤ Tk k * ‖y‖ + Tk k * |K| := by
          have : K ≤ Tk k * |K| := le_trans (le_abs_self K) (le_mul_of_one_le_left (abs_nonneg K) hT1)
          linarith
        have hdiv : C * ‖uk k‖ ≤ ‖y‖ + |K| := by
          dsimp only [uk]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hTk_pos k))]
          have := mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos.mpr (hTk_pos k)))
          have hL : (Tk k)⁻¹ * (C * ‖xk k‖) = C * ((Tk k)⁻¹ * ‖xk k‖) := by ring
          have hR : (Tk k)⁻¹ * (Tk k * ‖y‖ + Tk k * |K|) = ‖y‖ + |K| := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hTk_pos k)), one_mul, one_mul]
          linarith
        exact (le_div_iff₀' hC_pos).mpr hdiv
      obtain ⟨u_lim, _, φ, hφ_mono, hu_tendsto⟩ :=
        (isCompact_closedBall (0 : Fin d → ℝ) R).tendsto_subseq huk_ball
      -- Show `(Ψ0 m).toFun u_lim = y` (so `u_lim ∈ S₀`!)
      have hu_lim_S₀ : u_lim ∈ S₀ := by
        rw [hSΨ_mem m u_lim]
        have hF0_tend : Filter.Tendsto (fun k => (Ψ0 m).toFun (uk (φ k))) Filter.atTop (nhds ((Ψ0 m).toFun u_lim)) :=
          ((Ψ0 m).continuous_toFun.tendsto u_lim).comp hu_tendsto
        have hdiff_tend : Filter.Tendsto (fun k => (Ψ0 m).toFun (uk (φ k)) - y) Filter.atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          let B : ℝ := ∑ j : Fin d, (|b j (otherTwo (m j)).1| + |b j (otherTwo (m j)).2|) + 1
          have hB_pos : 0 < B := by
            have : 0 ≤ ∑ j : Fin d, (|b j (otherTwo (m j)).1| + |b j (otherTwo (m j)).2|) :=
              Finset.sum_nonneg fun _ _ => by positivity
            dsimp only [B]; linarith
          obtain ⟨M, hM⟩ := exists_nat_gt (B / ε)
          refine ⟨M, fun k hk => ?_⟩
          rw [dist_zero_right]
          have hM_le : (M : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast le_trans hk (hφ_mono.id_le k)
          have hT_gt : B / ε < Tk (φ k) := by linarith [hTk_ge (φ k)]
          have hT_pos := hTk_pos (φ k)
          have hnorm_le : ‖(Ψ0 m).toFun (uk (φ k)) - y‖ ≤ B / Tk (φ k) := by
            rw [pi_norm_le_iff_of_nonneg (div_nonneg (le_of_lt hB_pos) (le_of_lt hT_pos))]
            intro j
            rw [Pi.sub_apply, Real.norm_eq_abs, hΨ0_eq m (uk (φ k)) j]
            -- Notice `y j = (Tk (φ k))⁻¹ * Ψb (xk (φ k)) j = min (ℓ j a (uk (φ k)) + b j a / T, ...)`!
            have hy_eq : y j = min (ℓ j (otherTwo (m j)).1 (uk (φ k)) + b j (otherTwo (m j)).1 / Tk (φ k))
                                   (ℓ j (otherTwo (m j)).2 (uk (φ k)) + b j (otherTwo (m j)).2 / Tk (φ k)) := by
              have hxj := congrFun (hxk_eq (φ k)) j
              rw [hΨb_eq] at hxj
              simp only [Pi.smul_apply, smul_eq_mul] at hxj
              have hmul := congrArg (fun r => (Tk (φ k))⁻¹ * r) hxj
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hT_pos), one_mul] at hmul
              rw [← hmul, mul_min_of_nonneg _ _ (le_of_lt (inv_pos.mpr hT_pos))]
              dsimp only [uk]
              simp only [map_smul, smul_eq_mul, mul_add, div_eq_inv_mul]
            rw [hy_eq]
            have hmd : |min (ℓ j (otherTwo (m j)).1 (uk (φ k))) (ℓ j (otherTwo (m j)).2 (uk (φ k))) -
                min (ℓ j (otherTwo (m j)).1 (uk (φ k)) + b j (otherTwo (m j)).1 / Tk (φ k))
                    (ℓ j (otherTwo (m j)).2 (uk (φ k)) + b j (otherTwo (m j)).2 / Tk (φ k))| ≤
                |b j (otherTwo (m j)).1 / Tk (φ k)| + |b j (otherTwo (m j)).2 / Tk (φ k)| := by
              have h1 : ∀ u₁ u₂ d₁ d₂ : ℝ, |min u₁ u₂ - min (u₁ + d₁) (u₂ + d₂)| ≤ |d₁| + |d₂| := by
                intro u₁ u₂ d₁ d₂
                have ha : min u₁ u₂ - (|d₁| + |d₂|) ≤ min (u₁ + d₁) (u₂ + d₂) :=
                  le_min (by linarith [min_le_left u₁ u₂, neg_abs_le d₁, abs_nonneg d₂])
                         (by linarith [min_le_right u₁ u₂, neg_abs_le d₂, abs_nonneg d₁])
                have hb : min (u₁ + d₁) (u₂ + d₂) - (|d₁| + |d₂|) ≤ min u₁ u₂ :=
                  le_min (by linarith [min_le_left (u₁ + d₁) (u₂ + d₂), le_abs_self d₁, abs_nonneg d₂])
                         (by linarith [min_le_right (u₁ + d₁) (u₂ + d₂), le_abs_self d₂, abs_nonneg d₁])
                exact abs_le.mpr ⟨by linarith, by linarith⟩
              exact h1 _ _ _ _
            have hsum_le : |b j (otherTwo (m j)).1| + |b j (otherTwo (m j)).2| ≤ B := by
              have := Finset.single_le_sum (f := fun j' : Fin d => |b j' (otherTwo (m j')).1| + |b j' (otherTwo (m j')).2|)
                (fun _ _ => by positivity) (Finset.mem_univ j)
              dsimp only [B]; linarith
            calc _ ≤ |b j (otherTwo (m j)).1 / Tk (φ k)| + |b j (otherTwo (m j)).2 / Tk (φ k)| := hmd
              _ = (|b j (otherTwo (m j)).1| + |b j (otherTwo (m j)).2|) / Tk (φ k) := by
                rw [abs_div, abs_div, abs_of_pos hT_pos, add_div]
              _ ≤ B / Tk (φ k) := div_le_div_of_nonneg_right hsum_le (le_of_lt hT_pos)
          have hB_lt : B / Tk (φ k) < ε := (div_lt_iff₀ hT_pos).mpr (by
            have := (div_lt_iff₀ hε).mp hT_gt; linarith)
          linarith
        have hF0_y : Filter.Tendsto (fun k => (Ψ0 m).toFun (uk (φ k))) Filter.atTop (nhds y) := by
          have := hdiff_tend.add_const y
          simpa using this
        exact tendsto_nhds_unique hF0_tend hF0_y
      -- Now for large `k`, `uk (φ k)` is so close to `u_lim` and `Tk (φ k)` is so large that
      -- `xk (φ k)` satisfies the EXACT same strict branch `pickB u_lim`, forcing `xk (φ k) = xCand u_lim hu_lim_S₀ (Tk (φ k))`!
      have hev_eq : ∀ᶠ k in Filter.atTop,
          linOf (pickB u_lim) (xk (φ k)) + constOf (pickB u_lim) = (Tk (φ k)) • y := by
        have hper_k : ∀ j : Fin d, ∀ᶠ k in Filter.atTop,
            (linOf (pickB u_lim) (xk (φ k)) + constOf (pickB u_lim)) j = ((Tk (φ k)) • y) j := by
          intro j
          by_cases hEq : ℓ j (otherTwo (m j)).1 = ℓ j (otherTwo (m j)).2
          · refine Filter.Eventually.of_forall fun k => ?_
            have hxk_j := congrFun (hxk_eq (φ k)) j
            rw [hΨb_eq] at hxk_j
            rw [← hxk_j]
            simp only [Pi.add_apply, linOf, constOf, LinearMap.coe_mk, AddHom.coe_mk, pickB, hEq, ↓reduceIte]
            by_cases hb : b j (otherTwo (m j)).1 ≤ b j (otherTwo (m j)).2
            · simp only [hb, decide_true, ↓reduceIte]
              exact (min_eq_left (by linarith)).symm
            · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact (min_eq_right (by linarith [not_le.mp hb])).symm
          · -- Strict inequality at `u_lim`, preserved for large `k`!
            have hdiff_tend : Filter.Tendsto
                (fun k => (ℓ j (otherTwo (m j)).1 (uk (φ k)) + b j (otherTwo (m j)).1 / Tk (φ k)) -
                          (ℓ j (otherTwo (m j)).2 (uk (φ k)) + b j (otherTwo (m j)).2 / Tk (φ k)))
                Filter.atTop (nhds (ℓ j (otherTwo (m j)).1 u_lim - ℓ j (otherTwo (m j)).2 u_lim)) := by
              have h1 := ((ℓ j (otherTwo (m j)).1).continuous_of_finiteDimensional.tendsto u_lim).comp hu_tendsto
              have h2 := ((ℓ j (otherTwo (m j)).2).continuous_of_finiteDimensional.tendsto u_lim).comp hu_tendsto
              have hinv : Filter.Tendsto (fun k => (Tk (φ k))⁻¹) Filter.atTop (nhds 0) := by
                rw [Metric.tendsto_atTop]; intro ε hε
                obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
                refine ⟨M, fun k hk => ?_⟩
                rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (hTk_pos (φ k)))]
                have hM_le : (M : ℝ) + 1 ≤ Tk (φ k) := by
                  have h1' : (M : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast le_trans hk (hφ_mono.id_le k)
                  linarith [hTk_ge (φ k)]
                have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (M : ℝ) + 1) hM_le
                rw [one_div] at this; linarith
              have hb1 : Filter.Tendsto (fun k => b j (otherTwo (m j)).1 / Tk (φ k)) Filter.atTop (nhds 0) := by
                simpa [div_eq_mul_inv] using hinv.const_mul (b j (otherTwo (m j)).1)
              have hb2 : Filter.Tendsto (fun k => b j (otherTwo (m j)).2 / Tk (φ k)) Filter.atTop (nhds 0) := by
                simpa [div_eq_mul_inv] using hinv.const_mul (b j (otherTwo (m j)).2)
              simpa using (h1.add hb1).sub (h2.add hb2)
            rcases lt_or_gt_of_ne (hu_strict u_lim hu_lim_S₀ j hEq) with hlt | hgt
            · have hev : ∀ᶠ k in Filter.atTop,
                  (ℓ j (otherTwo (m j)).1 (uk (φ k)) + b j (otherTwo (m j)).1 / Tk (φ k)) -
                  (ℓ j (otherTwo (m j)).2 (uk (φ k)) + b j (otherTwo (m j)).2 / Tk (φ k)) < 0 :=
                hdiff_tend (isOpen_Iio.mem_nhds (sub_neg.mpr hlt))
              refine hev.mono fun k hk => ?_
              have hmul := mul_neg_of_pos_of_neg (hTk_pos (φ k)) hk
              have hscal : ℓ j (otherTwo (m j)).1 (xk (φ k)) + b j (otherTwo (m j)).1 <
                  ℓ j (otherTwo (m j)).2 (xk (φ k)) + b j (otherTwo (m j)).2 := by
                have hx_eq : xk (φ k) = Tk (φ k) • uk (φ k) := by
                  dsimp only [uk]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hTk_pos (φ k))), one_smul]
                have hs1 : ℓ j (otherTwo (m j)).1 (xk (φ k)) = Tk (φ k) * ℓ j (otherTwo (m j)).1 (uk (φ k)) := by
                  conv_lhs => rw [hx_eq]
                  rw [map_smul, smul_eq_mul]
                have hs2 : ℓ j (otherTwo (m j)).2 (xk (φ k)) = Tk (φ k) * ℓ j (otherTwo (m j)).2 (uk (φ k)) := by
                  conv_lhs => rw [hx_eq]
                  rw [map_smul, smul_eq_mul]
                have hd1 := mul_div_cancel₀ (b j (otherTwo (m j)).1) (ne_of_gt (hTk_pos (φ k)))
                have hd2 := mul_div_cancel₀ (b j (otherTwo (m j)).2) (ne_of_gt (hTk_pos (φ k)))
                rw [mul_sub, mul_add, mul_add, hd1, hd2] at hmul
                linarith
              have hxk_j := congrFun (hxk_eq (φ k)) j
              rw [hΨb_eq, min_eq_left (le_of_lt hscal)] at hxk_j
              rw [← hxk_j]
              simp [linOf, constOf, pickB, hEq, hlt]
            · have hev : ∀ᶠ k in Filter.atTop,
                  0 < (ℓ j (otherTwo (m j)).1 (uk (φ k)) + b j (otherTwo (m j)).1 / Tk (φ k)) -
                      (ℓ j (otherTwo (m j)).2 (uk (φ k)) + b j (otherTwo (m j)).2 / Tk (φ k)) :=
                hdiff_tend (isOpen_Ioi.mem_nhds (sub_pos.mpr hgt))
              refine hev.mono fun k hk => ?_
              have hmul := mul_pos (hTk_pos (φ k)) hk
              have hscal : ℓ j (otherTwo (m j)).2 (xk (φ k)) + b j (otherTwo (m j)).2 <
                  ℓ j (otherTwo (m j)).1 (xk (φ k)) + b j (otherTwo (m j)).1 := by
                have hx_eq : xk (φ k) = Tk (φ k) • uk (φ k) := by
                  dsimp only [uk]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hTk_pos (φ k))), one_smul]
                have hs1 : ℓ j (otherTwo (m j)).1 (xk (φ k)) = Tk (φ k) * ℓ j (otherTwo (m j)).1 (uk (φ k)) := by
                  conv_lhs => rw [hx_eq]
                  rw [map_smul, smul_eq_mul]
                have hs2 : ℓ j (otherTwo (m j)).2 (xk (φ k)) = Tk (φ k) * ℓ j (otherTwo (m j)).2 (uk (φ k)) := by
                  conv_lhs => rw [hx_eq]
                  rw [map_smul, smul_eq_mul]
                have hd1 := mul_div_cancel₀ (b j (otherTwo (m j)).1) (ne_of_gt (hTk_pos (φ k)))
                have hd2 := mul_div_cancel₀ (b j (otherTwo (m j)).2) (ne_of_gt (hTk_pos (φ k)))
                rw [mul_sub, mul_add, mul_add, hd1, hd2] at hmul
                linarith
              have hxk_j := congrFun (hxk_eq (φ k)) j
              rw [hΨb_eq, min_eq_right (le_of_lt hscal)] at hxk_j
              rw [← hxk_j]
              simp [linOf, constOf, pickB, hEq, not_lt.mpr (le_of_lt hgt)]
        exact (Filter.eventually_all.mpr hper_k).mono fun k hk => funext hk
      obtain ⟨k0, hk0⟩ := hev_eq.exists
      have hAu_u : linOf (pickB u_lim) u_lim = y := by
        have h1 : (Ψ0 m).toFun u_lim = y := (hSΨ_mem m u_lim).mp hu_lim_S₀
        rw [← h1]; ext j; rw [hΨ0_eq m u_lim j]
        dsimp only [linOf, pickB, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hEq : ℓ j (otherTwo (m j)).1 = ℓ j (otherTwo (m j)).2
        · simp only [if_pos hEq]; have h' := LinearMap.congr_fun hEq u_lim; rw [h', min_self]; split_ifs <;> rfl
        · simp only [if_neg hEq]
          by_cases hlt : ℓ j (otherTwo (m j)).1 u_lim < ℓ j (otherTwo (m j)).2 u_lim
          · simp only [hlt, decide_true, ↓reduceIte]; exact (min_eq_left (le_of_lt hlt)).symm
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (min_eq_right (not_lt.mp hlt)).symm
      have hx_eq_cand : xk (φ k0) = xCand u_lim hu_lim_S₀ (Tk (φ k0)) := by
        apply (hAu_bij u_lim hu_lim_S₀).1
        let eA := LinearEquiv.ofBijective (linOf (pickB u_lim)) (hAu_bij u_lim hu_lim_S₀)
        change linOf (pickB u_lim) (xk (φ k0)) = eA (Tk (φ k0) • u_lim - eA.symm (constOf (pickB u_lim)))
        rw [map_sub, map_smul, eA.apply_symm_apply]
        change linOf (pickB u_lim) (xk (φ k0)) = Tk (φ k0) • linOf (pickB u_lim) u_lim - constOf (pickB u_lim)
        rw [hAu_u]
        exact eq_sub_of_add_eq hk0
      exact hxk_ne (φ k0) u_lim hu_lim_S₀ hx_eq_cand
    -- Also pick `T` large enough that `xCand u₁ hu₁ T ≠ xCand u₂ hu₂ T` for distinct `u₁ ≠ u₂ ∈ S₀`!
    obtain ⟨T₁, hT₁_pos, hT₁_ok⟩ := hT_no_extra
    have hT_all_u : ∀ u : Fin d → ℝ, ∃ Tu > 0, (hu : u ∈ S₀) → ∀ T ≥ Tu,
        Ψb.toFun (xCand u hu T) = T • y ∧
        (∀ i : Fin Nb, Ψb.evalH i (xCand u hu T) ≠ 0) ∧
        Function.Bijective (Ψb.lin (fun i => decide (0 < Ψb.evalH i (xCand u hu T)))) := by
      intro u
      by_cases hu : u ∈ S₀
      · obtain ⟨Tu, hTu_pos, hTu_ok⟩ := hxCand_large u hu
        exact ⟨Tu, hTu_pos, fun _ => hTu_ok⟩
      · exact ⟨1, zero_lt_one, fun h => absurd h hu⟩
    choose Tu hTu_pos hTu_ok using hT_all_u
    -- Pairwise separation radius for `u₁ ≠ u₂ ∈ S₀`:
    have hT_sep : ∃ T₂ > 0, ∀ T ≥ T₂, ∀ (u₁ : Fin d → ℝ) (h₁ : u₁ ∈ S₀) (u₂ : Fin d → ℝ) (h₂ : u₂ ∈ S₀),
        xCand u₁ h₁ T = xCand u₂ h₂ T → u₁ = u₂ := by
      have hpair : ∀ p : (Fin d → ℝ) × (Fin d → ℝ), ∃ Tp > 0,
          (h₁ : p.1 ∈ S₀) → (h₂ : p.2 ∈ S₀) → p.1 ≠ p.2 → ∀ T ≥ Tp, xCand p.1 h₁ T ≠ xCand p.2 h₂ T := by
        intro ⟨u₁, u₂⟩
        by_cases hcond : u₁ ∈ S₀ ∧ u₂ ∈ S₀ ∧ u₁ ≠ u₂
        · rcases hcond with ⟨h₁, h₂, hne⟩
          let s1 := (LinearEquiv.ofBijective (linOf (pickB u₁)) (hAu_bij u₁ h₁)).symm (constOf (pickB u₁))
          let s2 := (LinearEquiv.ofBijective (linOf (pickB u₂)) (hAu_bij u₂ h₂)).symm (constOf (pickB u₂))
          have hnorm_pos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          refine ⟨‖s1 - s2‖ / ‖u₁ - u₂‖ + 1, by positivity, fun _ _ _ T hT hEq => ?_⟩
          have h1 : T • (u₁ - u₂) = s1 - s2 := by
            have : (T • u₁ - s1) - (T • u₂ - s2) = 0 := sub_eq_zero.mpr hEq
            have : T • (u₁ - u₂) - (s1 - s2) = 0 := by rw [← this]; module
            exact sub_eq_zero.mp this
          have h2 : T * ‖u₁ - u₂‖ = ‖s1 - s2‖ := by
            have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
            have := congrArg norm h1
            rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hTpos] at this
          have h3 : ‖s1 - s2‖ < T * ‖u₁ - u₂‖ := by
            have hlt : ‖s1 - s2‖ / ‖u₁ - u₂‖ < T := by linarith
            have := mul_lt_mul_of_pos_right hlt hnorm_pos
            rwa [div_mul_cancel₀ _ (ne_of_gt hnorm_pos)] at this
          linarith
        · refine ⟨1, zero_lt_one, fun h₁ h₂ hne => absurd ⟨h₁, h₂, hne⟩ hcond⟩
      choose Tp hTp_pos hTp_ok using hpair
      let s_pair : Finset ℝ := insert 1 ((S₀.product S₀).image Tp)
      let T₂ := s_pair.max' (Finset.insert_nonempty 1 _)
      refine ⟨T₂, lt_of_lt_of_le zero_lt_one (Finset.le_max' _ 1 (Finset.mem_insert_self 1 _)), fun T hT u₁ h₁ u₂ h₂ hEq => ?_⟩
      by_contra hne
      have hle : Tp (u₁, u₂) ≤ T := le_trans
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨h₁, h₂⟩, rfl⟩))) hT
      exact hTp_ok (u₁, u₂) h₁ h₂ hne T hle hEq
    obtain ⟨T₂, hT₂_pos, hT₂_ok⟩ := hT_sep
    let sT : Finset ℝ := insert T₁ (insert T₂ (S₀.image Tu))
    let T : ℝ := sT.max' (Finset.insert_nonempty T₁ _)
    have hT_ge1 : T₁ ≤ T := Finset.le_max' sT T₁ (Finset.mem_insert_self T₁ _)
    have hT_ge2 : T₂ ≤ T := Finset.le_max' sT T₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self T₂ _))
    have hT_geu : ∀ u ∈ S₀, Tu u ≤ T := fun u hu => Finset.le_max' sT (Tu u)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)))
    -- Verify local stability hypotheses of `Ψb` at `T • y`!
    have hpre_open : ∀ x, Ψb.toFun x = T • y → ∀ i : Fin Nb, Ψb.evalH i x ≠ 0 := by
      intro x hFx
      obtain ⟨u, hu, rfl⟩ := hT₁_ok T hT_ge1 x hFx
      exact (hTu_ok u hu T (hT_geu u hu)).2.1
    have hpre_bij : ∀ x, Ψb.toFun x = T • y →
        Function.Bijective (Ψb.lin (fun i => decide (0 < Ψb.evalH i x))) := by
      intro x hFx
      obtain ⟨u, hu, rfl⟩ := hT₁_ok T hT_ge1 x hFx
      exact (hTu_ok u hu T (hT_geu u hu)).2.2
    obtain ⟨Sb, hSb_mem, δ, hδ_pos, hδ_ok⟩ := Ψb.countChambers_eq_of_close (T • y) hpre_open hpre_bij
    have hSb_card : Sb.card = S₀.card := by
      symm
      refine Finset.card_bij (fun u hu => xCand u hu T) ?_ ?_ ?_
      · intro u hu; exact (hSb_mem _).mpr (hTu_ok u hu T (hT_geu u hu)).1
      · intro u₁ h₁ u₂ h₂ hEq; exact hT₂_ok T hT_ge2 u₁ h₁ u₂ h₂ hEq
      · intro x hx; obtain ⟨u, hu, rfl⟩ := hT₁_ok T hT_ge1 x ((hSb_mem x).mp hx); exact ⟨u, hu, rfl⟩
    obtain ⟨y_reg, hy_reg_box, hy_reg⟩ := Ψb.exists_regular_in_box hd (T • y) (half_pos hδ_pos)
    have hy_reg_norm : ‖y_reg - T • y‖ < δ := by
      rw [pi_norm_lt_iff hδ_pos]; intro j; rw [Pi.sub_apply, Real.norm_eq_abs]; linarith [hy_reg_box j]
    have hodd_b : Ψb.countChambers y_reg % 2 = 1 := by
      rw [hδ_ok y_reg hy_reg hy_reg_norm, hSb_card]; exact hS₀_card
    obtain ⟨w, hw0⟩ := Ψb.surjective_of_odd_countChambers hd2 hy_reg hodd_b 0
    exact ⟨w, fun k => by rw [← hΨb_eq w k, hw0]; rfl⟩

/-- **Sharp General-Dimension Exact Bound (`n ≥ 2`)**:
Every convex set `C ⊆ Fin (n + 1) → ℝ` (`n ≥ 2`) has `HasAddVCNDimAtMost C n 2`. -/
theorem hasAddVCNDimAtMost_n_two_of_convex_fin {n : ℕ} (hn : 2 ≤ n)
    {C : Set (Fin (n + 1) → ℝ)} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C n 2 := by
  by_contra hnot
  obtain ⟨x, hsh⟩ := shattersGridN_of_not_hasAddVCNDimAtMost hnot
  -- Zero-sum barycentric space `E := {α : Fin n → Fin 3 → ℝ | ∀ k, ∑ j, α k j = 0}` (`finrank = 2 * n`)!
  let E : Submodule ℝ (Fin n → Fin 3 → ℝ) :=
    { carrier := {α | ∀ k, ∑ j : Fin 3, α k j = 0}
      add_mem' := fun ha hb k => by simp [Finset.sum_add_distrib, ha k, hb k]
      zero_mem' := fun k => by simp
      smul_mem' := fun r a ha k => by simp [← Finset.mul_sum, ha k] }
  let eE : (Fin n → Fin 2 → ℝ) ≃ₗ[ℝ] E :=
    { toFun := fun c => ⟨fun k => ![-(c k 0 + c k 1), c k 0, c k 1], fun k => by
        rw [Fin.sum_univ_three]; simp⟩
      invFun := fun α k i => if i = 0 then α.1 k 1 else α.1 k 2
      map_add' := fun a b => by
        apply Subtype.ext; funext k j; fin_cases j <;> (simp; try ring)
      map_smul' := fun r a => by
        apply Subtype.ext; funext k j; fin_cases j <;> (simp; try ring)
      left_inv := fun c => by funext k i; fin_cases i <;> simp
      right_inv := fun α => by
        apply Subtype.ext; funext k j
        have hs := α.2 k; rw [Fin.sum_univ_three] at hs
        fin_cases j
        · change -(α.1 k 1 + α.1 k 2) = α.1 k 0; linarith
        · rfl
        · rfl }
  have hE_dim : Module.finrank ℝ E = 2 * n := by
    rw [← eE.finrank_eq, Module.finrank_pi_fintype ℝ]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  let Φ : E →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun α => ∑ k : Fin n, ∑ j : Fin 3, α.1 k j • x k j
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
  have : Module.Free ℝ (LinearMap.ker Φ) := Module.Free.of_divisionRing ℝ (LinearMap.ker Φ)
  have hker_add : Module.finrank ℝ (LinearMap.range Φ) + Module.finrank ℝ (LinearMap.ker Φ) = 2 * n := by
    have := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hE_dim] at this; exact this
  -- Split into Case 1 (`finrank (range Φ) ≤ n`, impossible via Theorem C!) and Case 2 (`finrank (range Φ) = n + 1`)!
  by_cases hlow : Module.finrank ℝ (LinearMap.range Φ) ≤ n
  · -- Case 1: `finrank (ker Φ) ≥ n`! Pick injective `ι : (Fin n → ℝ) →ₗ[ℝ] ker Φ` and apply Theorem C!
    have hker_ge : n ≤ Module.finrank ℝ (LinearMap.ker Φ) := by omega
    let eKer : (Fin (Module.finrank ℝ (LinearMap.ker Φ)) → ℝ) ≃ₗ[ℝ] LinearMap.ker Φ :=
      LinearEquiv.ofFinrankEq (Fin (Module.finrank ℝ (LinearMap.ker Φ)) → ℝ) (LinearMap.ker Φ)
        (by rw [Module.finrank_fin_fun])
    let pad : (Fin n → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ (LinearMap.ker Φ)) → ℝ) :=
      { toFun := fun w i => if h : i.val < n then w ⟨i.val, h⟩ else 0
        map_add' := fun a b => by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun r a => by ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    have hpad_inj : Function.Injective pad := by
      intro w1 w2 hEq; ext k
      have := congrFun hEq ⟨k.val, lt_of_lt_of_le k.isLt hker_ge⟩
      simpa [pad, k.isLt] using this
    let ι : (Fin n → ℝ) →ₗ[ℝ] LinearMap.ker Φ := eKer.toLinearMap.comp pad
    have hι_inj : Function.Injective ι := eKer.injective.comp hpad_inj
    let ℓ : Fin n → Fin 3 → ((Fin n → ℝ) →ₗ[ℝ] ℝ) := fun k j =>
      { toFun := fun w => (ι w).1.1 k j
        map_add' := fun a b => by simp [map_add]
        map_smul' := fun r a => by simp [map_smul] }
    have hno_nonneg : ∀ w : Fin n → ℝ, w ≠ 0 →
        ¬ ∀ k : Fin n, 0 ≤ med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w) := by
      intro w hw hmed
      have hι_ne : ι w ≠ 0 := fun h0 => hw (hι_inj (by rw [h0, map_zero]))
      have hne_entry : ∃ k j, (ι w).1.1 k j ≠ 0 := by
        by_contra h; push Not at h
        apply hι_ne; apply Subtype.ext; apply Subtype.ext; funext k j; exact h k j
      exact no_all_nonneg_median hC hsh (ι w).1.2 (LinearMap.mem_ker.mp (ι w).2) hmed hne_entry
    have hzero : ∀ w : Fin n → ℝ, (∀ k : Fin n, med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w) = 0) → w = 0 := by
      intro w hw
      by_contra hne
      exact hno_nonneg w hne (fun k => by rw [hw k])
    obtain ⟨M, hM_eq⟩ := buildMedianOddPL ℓ hzero
    obtain ⟨y, hy_box, hy_reg⟩ := M.pa.exists_regular_in_box (by omega) (fun _ => 1) (by norm_num : (0 : ℝ) < 1 / 2)
    have hodd := M.countChambers_odd n (by omega) y hy_reg
    obtain ⟨S, hS_mem, hS_card⟩ := M.pa.card_preimage_eq_countChambers hy_reg
    have hS_pos : 0 < S.card := by omega
    obtain ⟨w, hwS⟩ := Finset.card_pos.mp hS_pos
    have hMw : M.pa.toFun w = y := (hS_mem w).mp hwS
    have hw_ne : w ≠ 0 := by
      intro hw0; subst hw0
      have h0 : M.pa.toFun 0 = 0 := by simpa using M.homog 0 (le_refl 0) 0
      rw [h0] at hMw
      have hk := congrFun hMw ⟨0, by omega⟩
      have hb := (abs_lt.mp (hy_box ⟨0, by omega⟩)).1
      simp at hk; linarith
    refine hno_nonneg w hw_ne fun k => ?_
    rw [← hM_eq w k, hMw]
    linarith [(abs_lt.mp (hy_box k)).1]
  · -- Case 2: `finrank (range Φ) = n + 1`, so `Φ` is SURJECTIVE and `finrank (ker Φ) = n - 1`!
    push Not at hlow
    have hrange_le : Module.finrank ℝ (LinearMap.range Φ) ≤ n + 1 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Φ)
    have hrange_eq : Module.finrank ℝ (LinearMap.range Φ) = n + 1 := by omega
    have hΦ_surj : Function.Surjective Φ := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by rw [hrange_eq, Module.finrank_fin_fun])
    let d : ℕ := n - 1
    have hd1 : 1 ≤ d := by omega
    have hnd : d + 1 = n := by omega
    have hker_dim : Module.finrank ℝ (LinearMap.ker Φ) = d := by omega
    let eW : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.ker Φ :=
      LinearEquiv.ofFinrankEq (Fin d → ℝ) (LinearMap.ker Φ) (by rw [Module.finrank_fin_fun, hker_dim])
    -- Identify `Fin n` with `Fin (d + 1)` via `Fin.cast hnd`!
    let k0 : Fin n := Fin.cast hnd 0
    let kSucc : Fin d → Fin n := fun k => Fin.cast hnd (Fin.succ k)
    let ℓ : Fin d → Fin 3 → ((Fin d → ℝ) →ₗ[ℝ] ℝ) := fun k j =>
      { toFun := fun w => (eW w).1.1 (kSucc k) j
        map_add' := fun a b => by simp [map_add]
        map_smul' := fun r a => by simp [map_smul] }
    have hℓ_sum0 : ∀ k, ℓ k 0 + ℓ k 1 + ℓ k 2 = 0 := by
      intro k; apply LinearMap.ext; intro w
      have hs := (eW w).1.2 (kSucc k)
      rw [Fin.sum_univ_three] at hs
      simpa [ℓ] using hs
    have hℓ_zero : ∀ w : Fin d → ℝ, (∀ k : Fin d, med3 (ℓ k 0 w) (ℓ k 1 w) (ℓ k 2 w) = 0) → w = 0 := by
      intro w hw
      by_contra hne
      have heW_ne : eW w ≠ 0 := fun h0 => hne (eW.injective (by rw [h0, map_zero]))
      have hne_entry : ∃ k j, (eW w).1.1 k j ≠ 0 := by
        by_contra h; push Not at h
        apply heW_ne; apply Subtype.ext; apply Subtype.ext; funext k j; exact h k j
      by_cases hm0 : 0 ≤ med3 ((eW w).1.1 k0 0) ((eW w).1.1 k0 1) ((eW w).1.1 k0 2)
      · refine no_all_nonneg_median hC hsh (eW w).1.2 (LinearMap.mem_ker.mp (eW w).2) ?_ hne_entry
        intro k
        let k' : Fin (d + 1) := Fin.cast hnd.symm k
        have hk_eq : k = Fin.cast hnd k' := by ext; rfl
        rw [hk_eq]
        refine Fin.cases ?_ (fun i => ?_) k'
        · exact hm0
        · exact le_of_eq (hw i).symm
      · -- Flip sign `-w`!
        push Not at hm0
        have heW_neg : eW (-w) = -(eW w) := map_neg eW w
        refine no_all_nonneg_median hC hsh (eW (-w)).1.2 (LinearMap.mem_ker.mp (eW (-w)).2) ?_ ?_
        · intro k
          let k' : Fin (d + 1) := Fin.cast hnd.symm k
          have hk_eq : k = Fin.cast hnd k' := by ext; rfl
          rw [hk_eq, heW_neg]
          refine Fin.cases ?_ (fun i => ?_) k'
          · change 0 ≤ med3 (-(eW w).1.1 k0 0) (-(eW w).1.1 k0 1) (-(eW w).1.1 k0 2)
            rw [med3_neg]; linarith
          · change 0 ≤ med3 (-(ℓ i 0 w)) (-(ℓ i 1 w)) (-(ℓ i 2 w))
            rw [med3_neg, hw i, neg_zero]
        · rcases hne_entry with ⟨k, j, hkj⟩
          refine ⟨k, j, ?_⟩
          rw [heW_neg]
          change -((eW w).1.1 k j) ≠ 0
          exact neg_ne_zero.mpr hkj
    -- Apply Theorems B + D (`median_cone_zero_exists`)!
    obtain ⟨m_tail, hm_tail⟩ := median_cone_zero_exists hd1 ℓ hℓ_sum0 hℓ_zero
    -- First obtain `w_star` where `min_{j ≠ m_tail k} ℓ k j w_star = 1 > 0`!
    obtain ⟨w_star, hw_star⟩ := hm_tail (fun _ _ => -1)
    let α_star : Fin n → Fin 3 → ℝ := (eW w_star).1.1
    have hαs_tail : ∀ k : Fin d, 0 < ℓ k (otherTwo (m_tail k)).1 w_star ∧
        0 < ℓ k (otherTwo (m_tail k)).2 w_star := by
      intro k
      have hk := hw_star k
      have h1 : 1 ≤ ℓ k (otherTwo (m_tail k)).1 w_star := by
        linarith [min_le_left (ℓ k (otherTwo (m_tail k)).1 w_star + -1) (ℓ k (otherTwo (m_tail k)).2 w_star + -1)]
      have h2 : 1 ≤ ℓ k (otherTwo (m_tail k)).2 w_star := by
        linarith [min_le_right (ℓ k (otherTwo (m_tail k)).1 w_star + -1) (ℓ k (otherTwo (m_tail k)).2 w_star + -1)]
      exact ⟨by linarith, by linarith⟩
    -- Since `α_star` has positive median on all `kSucc k`, `no_all_nonneg_median` forces `med3 (α_star k0 ...) < 0`!
    have hαs_k0_neg : med3 (α_star k0 0) (α_star k0 1) (α_star k0 2) < 0 := by
      by_contra hge; push Not at hge
      have hne_entry : ∃ k j, α_star k j ≠ 0 := by
        refine ⟨kSucc ⟨0, hd1⟩, (otherTwo (m_tail ⟨0, hd1⟩)).1, ?_⟩
        exact ne_of_gt (hαs_tail ⟨0, hd1⟩).1
      refine no_all_nonneg_median hC hsh (eW w_star).1.2 (LinearMap.mem_ker.mp (eW w_star).2) ?_ hne_entry
      intro k
      let k' : Fin (d + 1) := Fin.cast hnd.symm k
      have hk_eq : k = Fin.cast hnd k' := by ext; rfl
      rw [hk_eq]
      refine Fin.cases ?_ (fun i => ?_) k'
      · exact hge
      · have hs := (eW w_star).1.2 (kSucc i)
        rw [sum_fin3_otherTwo (m_tail i)] at hs
        change ℓ i (m_tail i) w_star + ℓ i (otherTwo (m_tail i)).1 w_star + ℓ i (otherTwo (m_tail i)).2 w_star = 0 at hs
        have hp := hαs_tail i
        change 0 ≤ med3 (ℓ i 0 w_star) (ℓ i 1 w_star) (ℓ i 2 w_star)
        rw [med3_eq_min_otherTwo (f := fun j => ℓ i j w_star) (by linarith) (by linarith)]
        exact le_of_lt (lt_min hp.1 hp.2)
    -- Therefore `-α_star k0` has strictly positive median → unique `m0 : Fin 3` with `α_star k0 m0 > 0` and `∀ j ≠ m0, α_star k0 j < 0`!
    have hneg_sum0 : ∑ j : Fin 3, -(α_star k0 j) = 0 := by
      rw [Finset.sum_neg_distrib, (eW w_star).1.2 k0, neg_zero]
    have hneg_med : 0 < med3 (-(α_star k0 0)) (-(α_star k0 1)) (-(α_star k0 2)) := by
      rw [med3_neg]; linarith
    rcases zero_sum_med3_nonneg hneg_sum0 (le_of_lt hneg_med) with hall0 | ⟨m0, hm0_pos, hm0_other⟩
    · exfalso; rw [hall0 0, hall0 1, hall0 2] at hneg_med; simp [med3] at hneg_med
    have hαs_k0_oth_neg : ∀ j ≠ m0, α_star k0 j < 0 := by
      intro j hj
      have h1 := hm0_other (otherTwo m0).1 (otherTwo_ne_left m0)
      have h2 := hm0_other (otherTwo m0).2 (otherTwo_ne_right m0)
      have hmin := med3_eq_min_otherTwo (f := fun i => -(α_star k0 i)) (by linarith) (by linarith)
      rw [hmin] at hneg_med
      rcases fin3_eq_or_otherTwo m0 j with rfl | rfl | rfl
      · exact absurd rfl hj
      · linarith [min_le_left (-(α_star k0 (otherTwo m0).1)) (-(α_star k0 (otherTwo m0).2))]
      · linarith [min_le_right (-(α_star k0 (otherTwo m0).1)) (-(α_star k0 (otherTwo m0).2))]
    -- Define the Universal 2-Subset Cone Partition `(IA, IB)`!
    let mid : Fin n → Fin 3 := fun k =>
      Fin.cases m0 m_tail (Fin.cast hnd.symm k)
    have hmid_k0 : mid k0 = m0 := by simp [mid, k0]
    have hmid_succ : ∀ i : Fin d, mid (kSucc i) = m_tail i := fun i => by simp [mid, kSucc]
    let IA : Set (Fin n → Fin 3) := {p | p k0 = m0 ∧ ∀ i : Fin d, p (kSucc i) ≠ m_tail i}
    let IB : Set (Fin n → Fin 3) := {p | p k0 ≠ m0 ∧ ∀ i : Fin d, p (kSucc i) = m_tail i}
    let A : Set (Fin n → Fin 3) := IAᶜ
    let B : Set (Fin n → Fin 3) := IBᶜ
    rcases hsh with ⟨y_sh, hy_sh⟩
    let yA := y_sh A
    let yB := y_sh B
    let v : Fin (n + 1) → ℝ := yB - yA
    obtain ⟨β, hΦβ⟩ := hΦ_surj v
    -- Find `w_tilde` solving `Ψ_{m_tail, β_tail}(w_tilde) = 0`!
    obtain ⟨w_tilde, hw_tilde⟩ := hm_tail (fun i j => β.1 (kSucc i) j)
    let γ : E := β + (eW w_tilde).1
    have hΦγ : Φ γ = v := by
      rw [map_add, hΦβ, LinearMap.mem_ker.mp (eW w_tilde).2, add_zero]
    have hγ_tail_nn : ∀ i : Fin d, ∀ j ≠ m_tail i, 0 ≤ γ.1 (kSucc i) j := by
      intro i j hj
      have hi := hw_tilde i
      have h1 : 0 ≤ γ.1 (kSucc i) (otherTwo (m_tail i)).1 := by
        have := min_le_left (ℓ i (otherTwo (m_tail i)).1 w_tilde + β.1 (kSucc i) (otherTwo (m_tail i)).1)
                            (ℓ i (otherTwo (m_tail i)).2 w_tilde + β.1 (kSucc i) (otherTwo (m_tail i)).2)
        change 0 ≤ β.1 (kSucc i) (otherTwo (m_tail i)).1 + ℓ i (otherTwo (m_tail i)).1 w_tilde
        linarith
      have h2 : 0 ≤ γ.1 (kSucc i) (otherTwo (m_tail i)).2 := by
        have := min_le_right (ℓ i (otherTwo (m_tail i)).1 w_tilde + β.1 (kSucc i) (otherTwo (m_tail i)).1)
                             (ℓ i (otherTwo (m_tail i)).2 w_tilde + β.1 (kSucc i) (otherTwo (m_tail i)).2)
        change 0 ≤ β.1 (kSucc i) (otherTwo (m_tail i)).2 + ℓ i (otherTwo (m_tail i)).2 w_tilde
        linarith
      rcases fin3_eq_or_otherTwo (m_tail i) j with rfl | rfl | rfl
      · exact absurd rfl hj
      · exact h1
      · exact h2
    have hγ_tail_zero : ∀ i : Fin d, γ.1 (kSucc i) (otherTwo (m_tail i)).1 = 0 ∨
        γ.1 (kSucc i) (otherTwo (m_tail i)).2 = 0 := by
      intro i
      have hi := hw_tilde i
      rcases min_cases (ℓ i (otherTwo (m_tail i)).1 w_tilde + β.1 (kSucc i) (otherTwo (m_tail i)).1)
                       (ℓ i (otherTwo (m_tail i)).2 w_tilde + β.1 (kSucc i) (otherTwo (m_tail i)).2) with ⟨h, _⟩ | ⟨h, _⟩
      · left; change β.1 (kSucc i) (otherTwo (m_tail i)).1 + ℓ i (otherTwo (m_tail i)).1 w_tilde = 0; linarith
      · right; change β.1 (kSucc i) (otherTwo (m_tail i)).2 + ℓ i (otherTwo (m_tail i)).2 w_tilde = 0; linarith
    -- Helper: expressing `Φ η` using edges around any point `q` when `η k j` is supported appropriately!
    -- Split into Case 2A (`∀ j ≠ m0, γ.1 k0 j ≤ 0` → `v ∈ cone(G_A(ε))`) and Case 2B (ray step → `v ∈ cone(-G_B(δ))`)!
    by_cases hcaseA : γ.1 k0 (otherTwo m0).1 ≤ 0 ∧ γ.1 k0 (otherTwo m0).2 ≤ 0
    · -- Case 2A: Pick `ε i ∈ {a_i, b_i}` to be the surviving (non-dropped) index of factor `kSucc i`!
      let eps : Fin d → Fin 3 := fun i =>
        if γ.1 (kSucc i) (otherTwo (m_tail i)).1 = 0 then (otherTwo (m_tail i)).2 else (otherTwo (m_tail i)).1
      let q : Fin n → Fin 3 := fun k => Fin.cases m0 eps (Fin.cast hnd.symm k)
      have hq_k0 : q k0 = m0 := by simp [q, k0]
      have hq_succ : ∀ i : Fin d, q (kSucc i) = eps i := fun i => by simp [q, kSucc]
      have hq_IA : q ∈ IA := by
        refine ⟨hq_k0, fun i => ?_⟩
        rw [hq_succ i]; dsimp only [eps]
        split_ifs
        · exact otherTwo_ne_right (m_tail i)
        · exact otherTwo_ne_left (m_tail i)
      have hq_B : q ∈ B := fun hIB => hIB.1 hq_k0
      have hqB_C : yB + ∑ k, x k (q k) ∈ C := (hy_sh q B).mpr hq_B
      have hqA_nC : yA + ∑ k, x k (q k) ∉ C := fun h => ((hy_sh q A).mp h) hq_IA
      -- Build the `(n + 1)` 1-step neighbors in `A` indexed by `Unit ⊕ Unit ⊕ Fin d`!
      let nbr : (Unit ⊕ Unit ⊕ Fin d) → (Fin n → Fin 3) := fun u =>
        match u with
        | Sum.inl () => Function.update q k0 (otherTwo m0).1
        | Sum.inr (Sum.inl ()) => Function.update q k0 (otherTwo m0).2
        | Sum.inr (Sum.inr i) => Function.update q (kSucc i) (m_tail i)
      let coef : (Unit ⊕ Unit ⊕ Fin d) → ℝ := fun u =>
        match u with
        | Sum.inl () => -(γ.1 k0 (otherTwo m0).1)
        | Sum.inr (Sum.inl ()) => -(γ.1 k0 (otherTwo m0).2)
        | Sum.inr (Sum.inr i) => γ.1 (kSucc i) (eps i)
      have hnbr_A : ∀ u ∈ (Finset.univ : Finset (Unit ⊕ Unit ⊕ Fin d)), yA + ∑ k, x k (nbr u k) ∈ C := by
        intro u _
        apply (hy_sh (nbr u) A).mpr
        intro hIA
        rcases u with ⟨⟩ | (⟨⟩ | i)
        · have h1 := hIA.1; simp [nbr] at h1; exact otherTwo_ne_left m0 h1
        · have h1 := hIA.1; simp [nbr] at h1; exact otherTwo_ne_right m0 h1
        · have h1 := hIA.2 i; simp [nbr] at h1
      have hcoef_nn : ∀ u ∈ (Finset.univ : Finset (Unit ⊕ Unit ⊕ Fin d)), 0 ≤ coef u := by
        intro u _
        rcases u with ⟨⟩ | (⟨⟩ | i)
        · dsimp only [coef]; linarith [hcaseA.1]
        · dsimp only [coef]; linarith [hcaseA.2]
        · dsimp only [coef]; exact hγ_tail_nn i (eps i) (by
            dsimp only [eps]; split_ifs
            · exact otherTwo_ne_right (m_tail i)
            · exact otherTwo_ne_left (m_tail i))
      have hvec : yB - yA = ∑ u : Unit ⊕ Unit ⊕ Fin d,
          coef u • ((∑ k, x k (q k)) - ∑ k, x k (nbr u k)) := by
        -- Compute each difference `(∑ k, x k (q k)) - ∑ k, x k (nbr u k)`!
        have hdiff_upd : ∀ (k_idx : Fin n) (j_new : Fin 3),
            (∑ k, x k (q k)) - ∑ k, x k (Function.update q k_idx j_new k) =
              x k_idx (q k_idx) - x k_idx j_new := by
          intro k_idx j_new
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k_idx)]
          simp only [Function.update_self]
          have h0 : ∑ k ∈ Finset.univ.erase k_idx, (x k (q k) - x k (Function.update q k_idx j_new k)) = 0 :=
            Finset.sum_eq_zero fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), sub_self]
          rw [h0, add_zero]
        rw [show yB - yA = Φ γ from hΦγ.symm]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
        dsimp only [nbr, coef]
        rw [hdiff_upd k0 (otherTwo m0).1, hdiff_upd k0 (otherTwo m0).2, hq_k0]
        have htail_eq : ∑ i : Fin d, γ.1 (kSucc i) (eps i) •
            ((∑ k, x k (q k)) - ∑ k, x k (Function.update q (kSucc i) (m_tail i) k)) =
            ∑ i : Fin d, ∑ j : Fin 3, γ.1 (kSucc i) j • x (kSucc i) j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdiff_upd (kSucc i) (m_tail i), hq_succ i, sum_fin3_otherTwo (m_tail i)]
          have hs := γ.2 (kSucc i); rw [sum_fin3_otherTwo (m_tail i)] at hs
          rcases hγ_tail_zero i with h1 | h2
          · have heps : eps i = (otherTwo (m_tail i)).2 := by dsimp only [eps]; rw [if_pos h1]
            rw [heps, h1, zero_smul]
            have hm_eq : γ.1 (kSucc i) (m_tail i) = -(γ.1 (kSucc i) (otherTwo (m_tail i)).2) := by linarith
            rw [hm_eq]; module
          · by_cases h1 : γ.1 (kSucc i) (otherTwo (m_tail i)).1 = 0
            · have heps : eps i = (otherTwo (m_tail i)).2 := by dsimp only [eps]; rw [if_pos h1]
              rw [heps, h1, h2, zero_smul, zero_smul]
              have hm_eq : γ.1 (kSucc i) (m_tail i) = 0 := by linarith
              rw [hm_eq]; module
            · have heps : eps i = (otherTwo (m_tail i)).1 := by dsimp only [eps]; rw [if_neg h1]
              rw [heps, h2, zero_smul]
              have hm_eq : γ.1 (kSucc i) (m_tail i) = -(γ.1 (kSucc i) (otherTwo (m_tail i)).1) := by linarith
              rw [hm_eq]; module
        rw [htail_eq]
        have hk0_eq : (-(γ.1 k0 (otherTwo m0).1)) • (x k0 m0 - x k0 (otherTwo m0).1) +
            (-(γ.1 k0 (otherTwo m0).2)) • (x k0 m0 - x k0 (otherTwo m0).2) =
            ∑ j : Fin 3, γ.1 k0 j • x k0 j := by
          rw [sum_fin3_otherTwo m0]
          have hs := γ.2 k0; rw [sum_fin3_otherTwo m0] at hs
          have hm_eq : γ.1 k0 m0 = -(γ.1 k0 (otherTwo m0).1 + γ.1 k0 (otherTwo m0).2) := by linarith
          rw [hm_eq]; module
        rw [← add_assoc, hk0_eq]
        -- Reindex `Φ γ = ∑ k : Fin n, ...` via `Fin.cast hnd` and `Fin.sum_univ_succ`!
        change ∑ k : Fin n, ∑ j : Fin 3, γ.1 k j • x k j = _
        rw [← (Fin.castOrderIso hnd).toEquiv.sum_comp, Fin.sum_univ_succ]
        rfl
      exact hqA_nC (mem_of_cone_finset hC hqB_C hnbr_A hcoef_nn hvec)
    · -- Case 2B: At least one of `γ.1 k0 (otherTwo m0).1, γ.1 k0 (otherTwo m0).2` is `> 0`!
      -- Step along `γ' := γ + t_star • (eW w_star).1` so both become `≤ 0` and ONE hits `0`!
      have hpos_a : 0 < -(α_star k0 (otherTwo m0).1) := by linarith [hαs_k0_oth_neg _ (otherTwo_ne_left m0)]
      have hpos_b : 0 < -(α_star k0 (otherTwo m0).2) := by linarith [hαs_k0_oth_neg _ (otherTwo_ne_right m0)]
      let t_star : ℝ := max (γ.1 k0 (otherTwo m0).1 / (-(α_star k0 (otherTwo m0).1)))
                            (γ.1 k0 (otherTwo m0).2 / (-(α_star k0 (otherTwo m0).2)))
      have ht_star_pos : 0 < t_star := by
        by_cases h1 : γ.1 k0 (otherTwo m0).1 ≤ 0
        · have h2 : 0 < γ.1 k0 (otherTwo m0).2 := by
            by_contra h2'; push Not at h2'; exact hcaseA ⟨h1, h2'⟩
          exact lt_of_lt_of_le (div_pos h2 hpos_b) (le_max_right _ _)
        · push Not at h1
          exact lt_of_lt_of_le (div_pos h1 hpos_a) (le_max_left _ _)
      let γ' : E := γ + t_star • (eW w_star).1
      have hΦγ' : Φ γ' = v := by
        rw [map_add, map_smul, hΦγ, LinearMap.mem_ker.mp (eW w_star).2, smul_zero, add_zero]
      have hγ'_tail_nn : ∀ i : Fin d, ∀ j ≠ m_tail i, 0 ≤ γ'.1 (kSucc i) j := by
        intro i j hj
        change 0 ≤ γ.1 (kSucc i) j + t_star * α_star (kSucc i) j
        have h1 := hγ_tail_nn i j hj
        have h2 : 0 < α_star (kSucc i) j := by
          rcases fin3_eq_or_otherTwo (m_tail i) j with rfl | rfl | rfl
          · exact absurd rfl hj
          · exact (hαs_tail i).1
          · exact (hαs_tail i).2
        nlinarith
      have hγ'_k0_le1 : γ'.1 k0 (otherTwo m0).1 ≤ 0 := by
        change γ.1 k0 (otherTwo m0).1 + t_star * α_star k0 (otherTwo m0).1 ≤ 0
        have hle := le_max_left (γ.1 k0 (otherTwo m0).1 / (-(α_star k0 (otherTwo m0).1)))
                                (γ.1 k0 (otherTwo m0).2 / (-(α_star k0 (otherTwo m0).2)))
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos_a)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos_a)] at hmul
        dsimp only [t_star]; linarith
      have hγ'_k0_le2 : γ'.1 k0 (otherTwo m0).2 ≤ 0 := by
        change γ.1 k0 (otherTwo m0).2 + t_star * α_star k0 (otherTwo m0).2 ≤ 0
        have hle := le_max_right (γ.1 k0 (otherTwo m0).1 / (-(α_star k0 (otherTwo m0).1)))
                                 (γ.1 k0 (otherTwo m0).2 / (-(α_star k0 (otherTwo m0).2)))
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos_b)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos_b)] at hmul
        dsimp only [t_star]; linarith
      have hγ'_k0_zero : γ'.1 k0 (otherTwo m0).1 = 0 ∨ γ'.1 k0 (otherTwo m0).2 = 0 := by
        rcases le_total (γ.1 k0 (otherTwo m0).1 / (-(α_star k0 (otherTwo m0).1)))
                        (γ.1 k0 (otherTwo m0).2 / (-(α_star k0 (otherTwo m0).2))) with hle | hge
        · right
          change γ.1 k0 (otherTwo m0).2 + t_star * α_star k0 (otherTwo m0).2 = 0
          have ht_eq : t_star = γ.1 k0 (otherTwo m0).2 / (-(α_star k0 (otherTwo m0).2)) := max_eq_right hle
          rw [ht_eq]
          have h1 : γ.1 k0 (otherTwo m0).2 / (-(α_star k0 (otherTwo m0).2)) * (-(α_star k0 (otherTwo m0).2)) =
              γ.1 k0 (otherTwo m0).2 := div_mul_cancel₀ _ (ne_of_gt hpos_b)
          linarith
        · left
          change γ.1 k0 (otherTwo m0).1 + t_star * α_star k0 (otherTwo m0).1 = 0
          have ht_eq : t_star = γ.1 k0 (otherTwo m0).1 / (-(α_star k0 (otherTwo m0).1)) := max_eq_left hge
          rw [ht_eq]
          have h1 : γ.1 k0 (otherTwo m0).1 / (-(α_star k0 (otherTwo m0).1)) * (-(α_star k0 (otherTwo m0).1)) =
              γ.1 k0 (otherTwo m0).1 := div_mul_cancel₀ _ (ne_of_gt hpos_a)
          linarith
      -- Pick `δ_idx ∈ {(otherTwo m0).1, (otherTwo m0).2}` to be the surviving index of factor `k0`!
      let delta : Fin 3 :=
        if γ'.1 k0 (otherTwo m0).1 = 0 then (otherTwo m0).2 else (otherTwo m0).1
      have hdelta_ne : delta ≠ m0 := by
        dsimp only [delta]; split_ifs
        · exact otherTwo_ne_right m0
        · exact otherTwo_ne_left m0
      let q : Fin n → Fin 3 := fun k => Fin.cases delta m_tail (Fin.cast hnd.symm k)
      have hq_k0 : q k0 = delta := by simp [q, k0]
      have hq_succ : ∀ i : Fin d, q (kSucc i) = m_tail i := fun i => by simp [q, kSucc]
      have hq_IB : q ∈ IB := ⟨by rw [hq_k0]; exact hdelta_ne, hq_succ⟩
      have hq_A : q ∈ A := fun hIA => hdelta_ne (hq_k0 ▸ hIA.1)
      have hqA_C : yA + ∑ k, x k (q k) ∈ C := (hy_sh q A).mpr hq_A
      have hqB_nC : yB + ∑ k, x k (q k) ∉ C := fun h => ((hy_sh q B).mp h) hq_IB
      -- Build the `(2 * d + 1)` 1-step neighbors in `B` indexed by `Unit ⊕ (Fin d × Bool)`!
      let nbr : (Unit ⊕ (Fin d × Bool)) → (Fin n → Fin 3) := fun u =>
        match u with
        | Sum.inl () => Function.update q k0 m0
        | Sum.inr (i, false) => Function.update q (kSucc i) (otherTwo (m_tail i)).1
        | Sum.inr (i, true) => Function.update q (kSucc i) (otherTwo (m_tail i)).2
      let coef : (Unit ⊕ (Fin d × Bool)) → ℝ := fun u =>
        match u with
        | Sum.inl () => -(γ'.1 k0 delta)
        | Sum.inr (i, false) => γ'.1 (kSucc i) (otherTwo (m_tail i)).1
        | Sum.inr (i, true) => γ'.1 (kSucc i) (otherTwo (m_tail i)).2
      have hnbr_B : ∀ u ∈ (Finset.univ : Finset (Unit ⊕ (Fin d × Bool))), yB + ∑ k, x k (nbr u k) ∈ C := by
        intro u _
        apply (hy_sh (nbr u) B).mpr
        intro hIB
        rcases u with ⟨⟩ | ⟨i, b_flag⟩
        · have h1 := hIB.1; simp [nbr] at h1
        · cases b_flag
          · have h1 := hIB.2 i; simp [nbr] at h1; exact otherTwo_ne_left (m_tail i) h1
          · have h1 := hIB.2 i; simp [nbr] at h1; exact otherTwo_ne_right (m_tail i) h1
      have hcoef_nn : ∀ u ∈ (Finset.univ : Finset (Unit ⊕ (Fin d × Bool))), 0 ≤ coef u := by
        intro u _
        rcases u with ⟨⟩ | ⟨i, b_flag⟩
        · dsimp only [coef, delta]; split_ifs <;> linarith
        · cases b_flag
          · exact hγ'_tail_nn i _ (otherTwo_ne_left (m_tail i))
          · exact hγ'_tail_nn i _ (otherTwo_ne_right (m_tail i))
      have hvec : yA - yB = ∑ u : Unit ⊕ (Fin d × Bool),
          coef u • ((∑ k, x k (q k)) - ∑ k, x k (nbr u k)) := by
        have hdiff_upd : ∀ (k_idx : Fin n) (j_new : Fin 3),
            (∑ k, x k (q k)) - ∑ k, x k (Function.update q k_idx j_new k) =
              x k_idx (q k_idx) - x k_idx j_new := by
          intro k_idx j_new
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k_idx)]
          simp only [Function.update_self]
          have h0 : ∑ k ∈ Finset.univ.erase k_idx, (x k (q k) - x k (Function.update q k_idx j_new k)) = 0 :=
            Finset.sum_eq_zero fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), sub_self]
          rw [h0, add_zero]
        have hneg_v : yA - yB = -(Φ γ') := by rw [hΦγ']; dsimp only [v]; abel
        rw [hneg_v, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Fintype.sum_prod_type]
        have htail_eq : ∑ i : Fin d, ∑ b_flag : Bool,
            coef (Sum.inr (i, b_flag)) • ((∑ k, x k (q k)) - ∑ k, x k (nbr (Sum.inr (i, b_flag)) k)) =
            -(∑ i : Fin d, ∑ j : Fin 3, γ'.1 (kSucc i) j • x (kSucc i) j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_bool]
          dsimp only [nbr, coef]
          rw [hdiff_upd (kSucc i) (otherTwo (m_tail i)).1, hdiff_upd (kSucc i) (otherTwo (m_tail i)).2,
              hq_succ i, sum_fin3_otherTwo (m_tail i)]
          have hs := γ'.2 (kSucc i); rw [sum_fin3_otherTwo (m_tail i)] at hs
          have hm_eq : γ'.1 (kSucc i) (m_tail i) =
              -(γ'.1 (kSucc i) (otherTwo (m_tail i)).1 + γ'.1 (kSucc i) (otherTwo (m_tail i)).2) := by linarith
          rw [hm_eq]; module
        rw [htail_eq]
        dsimp only [nbr, coef]
        rw [hdiff_upd k0 m0, hq_k0]
        have hk0_eq : (-(γ'.1 k0 delta)) • (x k0 delta - x k0 m0) = -(∑ j : Fin 3, γ'.1 k0 j • x k0 j) := by
          rw [sum_fin3_otherTwo m0]
          have hs := γ'.2 k0; rw [sum_fin3_otherTwo m0] at hs
          rcases hγ'_k0_zero with h1 | h2
          · have hd_eq : delta = (otherTwo m0).2 := by dsimp only [delta]; rw [if_pos h1]
            rw [hd_eq, h1, zero_smul]
            have hm_eq : γ'.1 k0 m0 = -(γ'.1 k0 (otherTwo m0).2) := by linarith
            rw [hm_eq]; module
          · by_cases h1 : γ'.1 k0 (otherTwo m0).1 = 0
            · have hd_eq : delta = (otherTwo m0).2 := by dsimp only [delta]; rw [if_pos h1]
              rw [hd_eq, h1, h2, zero_smul, zero_smul]
              have hm_eq : γ'.1 k0 m0 = 0 := by linarith
              rw [hm_eq]; module
            · have hd_eq : delta = (otherTwo m0).1 := by dsimp only [delta]; rw [if_neg h1]
              rw [hd_eq, h2, zero_smul]
              have hm_eq : γ'.1 k0 m0 = -(γ'.1 k0 (otherTwo m0).1) := by linarith
              rw [hm_eq]; module
        rw [hk0_eq, ← neg_add]
        congr 1
        change ∑ k : Fin n, ∑ j : Fin 3, γ'.1 k j • x k j = _
        rw [← (Fin.castOrderIso hnd).toEquiv.sum_comp, Fin.sum_univ_succ]
        rfl
      exact hqB_nC (mem_of_cone_finset hC hqA_C hnbr_B hcoef_nn hvec)

/-- Sharp bound on `EuclideanSpace ℝ (Fin (n + 1))` for every `n ≥ 2`: `HasAddVCNDimAtMost C n 2`. -/
theorem hasAddVCNDimAtMost_n_two_of_convex_rn_add_one_sharp {n : ℕ} (hn : 2 ≤ n)
    {C : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hC : Convex ℝ C) :
    HasAddVCNDimAtMost C n 2 := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)
  have hCL : Convex ℝ (L '' C) := hC.linear_image L.toLinearMap
  have hfin : HasAddVCNDimAtMost (L '' C) n 2 := hasAddVCNDimAtMost_n_two_of_convex_fin hn hCL
  intro x y hxy
  refine hfin (fun k j => L (x k j)) (fun S => L (y S)) fun p S => ?_
  have hmap : L (y S) + ∑ k, L (x k (p k)) = L (y S + ∑ k, x k (p k)) := by
    rw [← map_sum, ← map_add]
  rw [hmap, L.injective.mem_set_image]
  exact hxy p S

/-! ### Exact Upstream Target Statements (`FormalConjectures/Other/VCDimConvex.lean`) -/

/-- Exact verbatim proof of `VCDimConvex.hasAddVCDimAtMost_three_of_convex_r2`:
every convex set in `ℝ²` has additive VC dimension at most `3`. -/
lemma hasAddVCDimAtMost_three_of_convex_r2 {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) : HasAddVCDimAtMost C 3 := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have hCL : Convex ℝ (L '' C) := hC.linear_image L.toLinearMap
  have hfin : HasAddVCDimAtMost (L '' C) 3 := hasAddVCDimAtMost_three_of_convex_fin2 hCL
  intro x y hxy
  refine hfin (fun i => L (x i)) (fun S => L (y S)) fun i S => ?_
  have hmap : L (y S) + L (x i) = L (y S + x i) := (map_add L _ _).symm
  rw [hmap, L.injective.mem_set_image]
  exact hxy i S

/-- Exact verbatim proof of OPEN CONJECTURE #1
`VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3`:
every convex set in `ℝ³` has `VC₂` dimension at most `2`. -/
lemma hasAddVCNDimAtMost_two_two_of_convex_r3 {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : Convex ℝ C) : HasAddVCNDimAtMost C 2 2 :=
  hasAddVCNDimAtMost_n_two_of_convex_rn_add_one_sharp (le_refl 2) hC

/-- Exact verbatim proof of `VCDimConvex.exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one`
(collapsing the previous `2^{8(n+2)^n} - 1` bound down to the exact sharp constant `3`,
and `2` for every `n ≥ 2`). -/
lemma exists_hasAddVCNDimAtMost_n_of_convex_rn_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ d : ℕ, ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n d := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨3, fun C hC => ?_⟩
    rw [hasAddVCNDimAtMost_one]
    exact hasAddVCDimAtMost_three_of_convex_fin2 hC
  · refine ⟨2, fun C hC => hasAddVCNDimAtMost_n_two_of_convex_fin (by omega) hC⟩

/-- Exact verbatim proof of OPEN CONJECTURE #2
`VCDimConvex.exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one`:
with constant `c = 3` (in fact uniform constant `3` for all `n ≥ 1`, `2` for `n ≥ 2`). -/
lemma exists_exponential_bound_hasAddVCNDimAtMost_n_of_convex_rn_add_one :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ C : Set (Fin (n + 1) → ℝ), Convex ℝ C → HasAddVCNDimAtMost C n (c ^ n) := by
  refine ⟨3, by decide, fun n hn C hC => ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    simp only [pow_one]
    rw [hasAddVCNDimAtMost_one]
    exact hasAddVCDimAtMost_three_of_convex_fin2 hC
  · have hn2 : 2 ≤ n := by omega
    have hpow : 2 ≤ 3 ^ n := by
      have h1 : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
    exact (hasAddVCNDimAtMost_n_two_of_convex_fin hn2 hC).mono hpow

/-- Exact verbatim proof of OPEN CONJECTURE #3
`VCDimConvex.hasAddVCNDimAtMost_n_two_of_convex_rn_add_one`:
for every `n ≠ 0` and every convex set `C ⊆ ℝ^{n+1}`, `HasAddVCNDimAtMost C n 3`
(in fact `HasAddVCNDimAtMost C n 2` for all `n ≥ 2`, and `HasAddVCDimAtMost C 3` for `n = 1`). -/
lemma hasAddVCNDimAtMost_n_two_of_convex_rn_add_one :
    ∀ ⦃n : ℕ⦄, n ≠ 0 → ∀ ⦃C : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
      Convex ℝ C → HasAddVCNDimAtMost C n 3 := by
  intro n hn C hC
  by_cases hn1 : n = 1
  · subst hn1
    rw [hasAddVCNDimAtMost_one]
    exact hasAddVCDimAtMost_three_of_convex_r2 hC
  · have hn2 : 2 ≤ n := by omega
    exact (hasAddVCNDimAtMost_n_two_of_convex_rn_add_one_sharp hn2 hC).mono (by decide)

end Godelnütz.VCDimConvexGeneral
