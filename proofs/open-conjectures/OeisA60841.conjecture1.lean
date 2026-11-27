module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Complete Kernel-Verified Proof of `OeisA60841.conjecture1`

Inlined byte-exact definitions from `FormalConjectures/OEIS/60841.lean` (upstream commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`) using standalone Mathlib imports.

Exact target:
  `∀ n : ℕ, 1 ≤ n → (((OeisA60841.lcmMatrix n).det)⁻¹.den = 1 ↔ n ∈ OeisA60841.integerDetN)`
-/

@[expose] public section

namespace OeisA60841

/-- The $n \times n$ matrix with entry $(i,j)$ equal to
$1/\operatorname{lcm}(i+1, j+1)$ over $\mathbb{Q}$. -/
def lcmMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j : Fin n ↦ 1 / ((Nat.lcm (i.val + 1) (j.val + 1) : ℚ))

/-- The exceptional values of $n$ where $1/\det(M)$ is conjectured to be an integer. -/
def integerDetN : Set ℕ :=
  Set.Icc 1 34 ∪ {36, 38}

end OeisA60841

namespace OeisA60841Proof

open scoped BigOperators
open Matrix Finset

private lemma gcd_divisors_sum_totient (n a b : ℕ) (ha : a ≤ n) (ha0 : 0 < a) (_hb0 : 0 < b) :
    (∑ k : Fin n, if (k.val + 1) ∣ a ∧ (k.val + 1) ∣ b then (Nat.totient (k.val + 1) : ℚ) else 0) =
      (Nat.gcd a b : ℚ) := by
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
  have hgcd_le : Nat.gcd a b ≤ n := le_trans (Nat.gcd_le_left b ha0) ha
  have h1 :
      (∑ k : Fin n, if (k.val + 1) ∣ a ∧ (k.val + 1) ∣ b then (Nat.totient (k.val + 1) : ℚ) else 0) =
      (∑ k ∈ Finset.Icc 1 n, if k ∣ Nat.gcd a b then (Nat.totient k : ℚ) else 0) := by
    refine Finset.sum_bij (fun (k : Fin n) _ => k.val + 1) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.isLt⟩
    · intro k₁ _ k₂ _ h
      exact Fin.ext (Nat.succ.inj h)
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro k _
      simp only [Nat.dvd_gcd_iff]
  rw [h1, ← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 n).filter (fun k => k ∣ Nat.gcd a b) = (Nat.gcd a b).divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, Nat.ne_of_gt hgcd_pos⟩
    · rintro ⟨hd, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hgcd_pos
      have hd_le : d ≤ n := le_trans (Nat.le_of_dvd hgcd_pos hd) hgcd_le
      exact ⟨⟨hd_pos, hd_le⟩, hd⟩
  rw [hfilt]
  exact_mod_cast Nat.sum_totient (Nat.gcd a b)

private lemma lcmMatrix_factorization (n : ℕ) :
    OeisA60841.lcmMatrix n =
      Matrix.diagonal (fun i : Fin n => ((i.val + 1 : ℚ))⁻¹) *
        ((Matrix.of fun i j : Fin n => if (j.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0) *
          Matrix.diagonal (fun k : Fin n => (Nat.totient (k.val + 1) : ℚ)) *
          (Matrix.of fun i j : Fin n => if (j.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0)ᵀ) *
        Matrix.diagonal (fun i : Fin n => ((i.val + 1 : ℚ))⁻¹) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
  have hinner :
      (∑ k : Fin n,
        ((Matrix.of fun i j : Fin n => if (j.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0) *
          Matrix.diagonal (fun k : Fin n => (Nat.totient (k.val + 1) : ℚ))) i k *
          (Matrix.of fun i j : Fin n => if (j.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0)ᵀ k j) =
      (Nat.gcd (i.val + 1) (j.val + 1) : ℚ) := by
    have hrew :
        (∑ k : Fin n,
          ((Matrix.of fun i j : Fin n => if (j.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0) *
            Matrix.diagonal (fun k : Fin n => (Nat.totient (k.val + 1) : ℚ))) i k *
            (Matrix.of fun i j : Fin n => if (j.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0)ᵀ k j) =
        (∑ k : Fin n,
          if (k.val + 1) ∣ (i.val + 1) ∧ (k.val + 1) ∣ (j.val + 1) then
            (Nat.totient (k.val + 1) : ℚ)
          else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal]
      simp only [Matrix.of_apply, Matrix.transpose_apply]
      by_cases hi : (k.val + 1) ∣ (i.val + 1) <;> by_cases hj : (k.val + 1) ∣ (j.val + 1) <;> simp [hi, hj]
    rw [hrew]
    exact gcd_divisors_sum_totient n (i.val + 1) (j.val + 1) i.isLt (Nat.succ_pos _) (Nat.succ_pos _)
  rw [hinner]
  simp only [OeisA60841.lcmMatrix, Matrix.of_apply]
  have hi_ne : ((i.val + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hj_ne : ((j.val + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hlcm_ne : ((Nat.lcm (i.val + 1) (j.val + 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
  have hgl :
      ((Nat.gcd (i.val + 1) (j.val + 1) : ℕ) : ℚ) * ((Nat.lcm (i.val + 1) (j.val + 1) : ℕ) : ℚ) =
      ((i.val + 1 : ℕ) : ℚ) * ((j.val + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.gcd_mul_lcm (i.val + 1) (j.val + 1)
  push_cast at hi_ne hj_ne hgl ⊢
  field_simp [hi_ne, hj_ne, hlcm_ne]
  linarith [hgl]

private def numProd (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, k ^ 2
private def denProd (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, Nat.totient k

private lemma numProd_pos (n : ℕ) : 0 < numProd n := by
  unfold numProd
  refine Finset.prod_pos fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  positivity

private lemma denProd_pos (n : ℕ) : 0 < denProd n := by
  unfold denProd
  refine Finset.prod_pos fun k hk => ?_
  exact Nat.totient_pos.mpr (Finset.mem_Icc.mp hk).1

private lemma lcmMatrix_det (n : ℕ) :
    (OeisA60841.lcmMatrix n).det = ((denProd n : ℕ) : ℚ) / ((numProd n : ℕ) : ℚ) := by
  rw [lcmMatrix_factorization n]
  set L : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j : Fin n => if (j.val + 1) ∣ (i.val + 1) then (1 : ℚ) else 0
  have hL_lower : L.IsLowerTriangular := by
    intro i j hij
    have hlt : i.val + 1 < j.val + 1 := Nat.succ_lt_succ hij
    have hndvd : ¬ ((j.val + 1) ∣ (i.val + 1)) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hlt
    simp [L, hndvd]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_lower]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [L]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hL_det, Matrix.det_diagonal, Matrix.det_diagonal]
  simp only [one_mul, mul_one]
  have hprod_phi :
      (∏ i : Fin n, (Nat.totient (i.val + 1) : ℚ)) = ((denProd n : ℕ) : ℚ) := by
    unfold denProd
    rw [Nat.cast_prod]
    refine Finset.prod_bij (fun (i : Fin n) _ => i.val + 1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (Nat.succ.inj h)
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro i _; rfl
  have hprod_inv :
      (∏ i : Fin n, ((i.val + 1 : ℚ))⁻¹) * (∏ i : Fin n, ((i.val + 1 : ℚ))⁻¹) =
      (((numProd n : ℕ) : ℚ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    have hinv_each :
        (∏ x : Fin n, ((x.val + 1 : ℚ))⁻¹ * ((x.val + 1 : ℚ))⁻¹) =
        (∏ x : Fin n, (((x.val + 1 : ℚ) * (x.val + 1 : ℚ)))⁻¹) := by
      refine Finset.prod_congr rfl fun x _ => (mul_inv _ _).symm
    rw [hinv_each, Finset.prod_inv_distrib]
    congr 1
    unfold numProd
    rw [Nat.cast_prod]
    refine Finset.prod_bij (fun (i : Fin n) _ => i.val + 1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (Nat.succ.inj h)
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro i _
      push_cast
      ring
  rw [hprod_phi]
  calc
    (∏ i : Fin n, ((i.val + 1 : ℚ))⁻¹) * (denProd n : ℚ) * (∏ i : Fin n, ((i.val + 1 : ℚ))⁻¹)
        = (denProd n : ℚ) * ((∏ i : Fin n, ((i.val + 1 : ℚ))⁻¹) * (∏ i : Fin n, ((i.val + 1 : ℚ))⁻¹)) := by ring
    _ = (denProd n : ℚ) * ((numProd n : ℚ))⁻¹ := by rw [hprod_inv]
    _ = (denProd n : ℚ) / (numProd n : ℚ) := by rw [div_eq_mul_inv]

private lemma det_inv_den_eq_one_iff (n : ℕ) :
    ((OeisA60841.lcmMatrix n).det)⁻¹.den = 1 ↔ denProd n ∣ numProd n := by
  rw [lcmMatrix_det n, inv_div]
  have hden_ne : denProd n ≠ 0 := Nat.ne_of_gt (denProd_pos n)
  constructor
  · intro h
    have hq : ((numProd n : ℚ) / (denProd n : ℚ)) = (((numProd n : ℚ) / (denProd n : ℚ)).num : ℚ) := by
      have hrat := Rat.num_div_den ((numProd n : ℚ) / (denProd n : ℚ))
      rw [h] at hrat
      simpa using hrat.symm
    set z : ℤ := ((numProd n : ℚ) / (denProd n : ℚ)).num
    have hz_nonneg : 0 ≤ z := by
      have hq_nonneg : (0 : ℚ) ≤ (numProd n : ℚ) / (denProd n : ℚ) := by positivity
      rw [hq] at hq_nonneg
      exact_mod_cast hq_nonneg
    have hmul : (numProd n : ℚ) = (z : ℚ) * (denProd n : ℚ) := by
      have hden_q : (denProd n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
      field_simp [hden_q] at hq
      linarith
    have hmul_z : (numProd n : ℤ) = z * (denProd n : ℤ) := by exact_mod_cast hmul
    refine ⟨z.toNat, ?_⟩
    have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nonneg
    have : (numProd n : ℤ) = (denProd n : ℤ) * (z.toNat : ℤ) := by
      rw [hz_eq]; linarith
    exact_mod_cast this
  · rintro ⟨c, hc⟩
    have hden_q : (denProd n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
    have hdiv : ((numProd n : ℚ) / (denProd n : ℚ)) = (c : ℚ) := by
      rw [hc]
      push_cast
      field_simp [hden_q]
    rw [hdiv]
    simp

-- ============================================================================
-- 2-adic valuation helpers
-- ============================================================================

private lemma padicValNat_prod_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 2 (f i) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hpt : (∏ i ∈ t, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hft
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul hfa hpt, ih hft]

private lemma padicValNat_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    padicValNat 2 a ≤ padicValNat 2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hab with ⟨c, rfl⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hb
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hb
  rw [padicValNat.mul ha0 hc0]
  omega

private lemma nat_prod_dvd_of_coprime (T : Finset ℕ) (m : ℕ)
    (hT_prime : ∀ p ∈ T, p.Prime) (hT_dvd : ∀ p ∈ T, p ∣ m) :
    (∏ p ∈ T, p) ∣ m := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_p : a.Prime := hT_prime a (Finset.mem_insert_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hT_prime p (Finset.mem_insert_of_mem hp)
    have hs_d : ∀ p ∈ s, p ∣ m := fun p hp => hT_dvd p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes ha_p (hs_p p hp)).mpr (fun h => ha (h ▸ hp))
    rw [Finset.prod_insert ha]
    exact hcop.mul_dvd_of_dvd_of_dvd (hT_dvd a (Finset.mem_insert_self a s)) (ih hs_p hs_d)

private lemma prod_Icc_eq_factorial (n : ℕ) : (∏ k ∈ Finset.Icc 1 n, k) = n.factorial := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), ih, Nat.factorial_succ, mul_comm]

private lemma numProd_eq_factorial_sq (n : ℕ) : numProd n = n.factorial ^ 2 := by
  unfold numProd
  rw [Finset.prod_pow, prod_Icc_eq_factorial]

private lemma padicValNat_numProd (n : ℕ) :
    padicValNat 2 (numProd n) = 2 * padicValNat 2 n.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [numProd_eq_factorial_sq, pow_two,
    padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)]
  ring

private lemma padicValNat_denProd (n : ℕ) :
    padicValNat 2 (denProd n) = ∑ k ∈ Finset.Icc 1 n, padicValNat 2 (Nat.totient k) := by
  unfold denProd
  exact padicValNat_prod_eq _ _ fun k hk => Nat.ne_of_gt (Nat.totient_pos.mpr (Finset.mem_Icc.mp hk).1)

private lemma sum_padicValNat_sub_one_le_totient (T : Finset ℕ) (m : ℕ) (hm : m ≠ 0)
    (hT_prime : ∀ p ∈ T, p.Prime) (hT_dvd : ∀ p ∈ T, p ∣ m) :
    ∑ p ∈ T, padicValNat 2 (p - 1) ≤ padicValNat 2 (Nat.totient m) := by
  have hprod_dvd : (∏ p ∈ T, p) ∣ m := nat_prod_dvd_of_coprime T m hT_prime hT_dvd
  have hphi_prod : Nat.totient (∏ p ∈ T, p) = ∏ p ∈ T, (p - 1) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_prime : a.Prime := hT_prime a (Finset.mem_insert_self a s)
      have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hT_prime p (Finset.mem_insert_of_mem hp)
      have hs_dvd : ∀ p ∈ s, p ∣ m := fun p hp => hT_dvd p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        exact (Nat.coprime_primes ha_prime (hs_prime p hp)).mpr (fun h => ha (h ▸ hp))
      rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_prime,
        ih hs_prime hs_dvd (nat_prod_dvd_of_coprime s m hs_prime hs_dvd), Finset.prod_insert ha]
  have hv_prod : padicValNat 2 (Nat.totient (∏ p ∈ T, p)) = ∑ p ∈ T, padicValNat 2 (p - 1) := by
    rw [hphi_prod]
    exact padicValNat_prod_eq T (fun p => p - 1) fun p hp =>
      Nat.sub_ne_zero_of_lt (hT_prime p hp).one_lt
  rw [← hv_prod]
  exact padicValNat_le_of_dvd (Nat.ne_of_gt (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)))
    (Nat.totient_dvd_of_dvd hprod_dvd)

private lemma term_v2_totient_bound (S : Finset ℕ) (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_odd : ∀ p ∈ S, p ≠ 2) (k : ℕ) (hk : 0 < k) :
    padicValNat 2 k + ∑ p ∈ S, (if p ∣ k then padicValNat 2 (p - 1) else 0) ≤
      (if 2 ∣ k then 1 else 0) + padicValNat 2 (Nat.totient k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  set a := padicValNat 2 k
  have h2a_dvd : 2 ^ a ∣ k := pow_padicValNat_dvd
  obtain ⟨m, hm_eq⟩ := h2a_dvd
  have hm0 : m ≠ 0 := by
    intro hm0; rw [hm0, mul_zero] at hm_eq; exact hk0 hm_eq
  have hm_odd : ¬ (2 ∣ m) := by
    intro h2m
    have hpow : 2 ^ (a + 1) ∣ k := by
      rcases h2m with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hm_eq, hr, pow_succ]; ring
    have hle : a + 1 ≤ a := (padicValNat_dvd_iff_le hk0).mp hpow
    omega
  have hcop : Nat.Coprime (2 ^ a) m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_odd |>.pow_left a
  have hphi_split : Nat.totient k = Nat.totient (2 ^ a) * Nat.totient m := by
    rw [hm_eq, Nat.totient_mul hcop]
  have hv_split : padicValNat 2 (Nat.totient k) =
      padicValNat 2 (Nat.totient (2 ^ a)) + padicValNat 2 (Nat.totient m) := by
    rw [hphi_split, padicValNat.mul
      (Nat.ne_of_gt (Nat.totient_pos.mpr (pow_pos (by decide) a)))
      (Nat.ne_of_gt (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)))]
  have h2_part : a ≤ (if 2 ∣ k then 1 else 0) + padicValNat 2 (Nat.totient (2 ^ a)) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · have h2k : 2 ∣ k :=
        dvd_trans (dvd_pow_self 2 ha0) (hm_eq ▸ dvd_mul_right (2 ^ a) m)
      have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have hphi2a : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
        rw [Nat.totient_prime_pow Nat.prime_two ha_pos]; simp
      have hv2a : padicValNat 2 (Nat.totient (2 ^ a)) = a - 1 := by
        rw [hphi2a, padicValNat.prime_pow]
      simp [h2k, hv2a]
      omega
  have hodd_part :
      ∑ p ∈ S, (if p ∣ k then padicValNat 2 (p - 1) else 0) ≤ padicValNat 2 (Nat.totient m) := by
    rw [← Finset.sum_filter]
    refine sum_padicValNat_sub_one_le_totient (S.filter (fun p => p ∣ k)) m hm0 ?_ ?_
    · intro p hp; exact hS_prime p (Finset.mem_filter.mp hp).1
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpk⟩
      have hcop_p2 : Nat.Coprime p (2 ^ a) :=
        ((Nat.coprime_primes (hS_prime p hpS) Nat.prime_two).mpr (hS_odd p hpS)).pow_right a
      rw [hm_eq] at hpk
      exact hcop_p2.dvd_of_dvd_mul_left hpk
  rw [hv_split]
  omega

private lemma card_multiples_Icc (n d : ℕ) (_hd : 0 < d) :
    ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [Finset.filter_insert]
    by_cases h : d ∣ (m + 1)
    · rw [if_pos h, Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1), ih]
      rw [Nat.succ_div_of_dvd h]
    · rw [if_neg h, ih]
      rw [Nat.succ_div_of_not_dvd h]

private lemma v2_sum_bound (S : Finset ℕ) (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_odd : ∀ p ∈ S, p ≠ 2) (n : ℕ) :
    padicValNat 2 n.factorial + ∑ p ∈ S, padicValNat 2 (p - 1) * (n / p) ≤
      n / 2 + padicValNat 2 (denProd n) := by
  have hfact_sum : padicValNat 2 n.factorial = ∑ k ∈ Finset.Icc 1 n, padicValNat 2 k := by
    rw [← prod_Icc_eq_factorial]
    exact padicValNat_prod_eq _ _ fun k hk => Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  have hterm :
      ∑ k ∈ Finset.Icc 1 n, (padicValNat 2 k + ∑ p ∈ S, if p ∣ k then padicValNat 2 (p - 1) else 0) ≤
      ∑ k ∈ Finset.Icc 1 n, ((if 2 ∣ k then 1 else 0) + padicValNat 2 (Nat.totient k)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact term_v2_totient_bound S hS_prime hS_odd k (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hfact_sum, ← padicValNat_denProd] at hterm
  have h2_sum : (∑ k ∈ Finset.Icc 1 n, if 2 ∣ k then 1 else 0) = n / 2 := by
    rw [Finset.sum_boole, Nat.cast_id]
    exact card_multiples_Icc n 2 (by decide)
  have hS_sum :
      (∑ k ∈ Finset.Icc 1 n, ∑ p ∈ S, if p ∣ k then padicValNat 2 (p - 1) else 0) =
      ∑ p ∈ S, padicValNat 2 (p - 1) * (n / p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
      card_multiples_Icc n p (hS_prime p hp).pos]
  rw [h2_sum, hS_sum] at hterm
  exact hterm

private def S10 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 29, 37, 41}

private lemma S10_prime : ∀ p ∈ S10, p.Prime := by
  intro p hp
  simp only [S10, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma S10_odd : ∀ p ∈ S10, p ≠ 2 := by
  intro p hp
  simp only [S10, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma S10_sum_eval (n : ℕ) :
    ∑ p ∈ S10, padicValNat 2 (p - 1) * (n / p) =
      n / 3 + 2 * (n / 5) + n / 7 + n / 11 + 2 * (n / 13) +
      4 * (n / 17) + n / 19 + 2 * (n / 29) + 2 * (n / 37) + 3 * (n / 41) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h12 : 1 < 2 := by decide
  have hv2 : padicValNat 2 2 = 1 := padicValNat.self h12
  have hv4 : padicValNat 2 4 = 2 := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, padicValNat.prime_pow]
  have hv6 : padicValNat 2 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, padicValNat.mul (by decide) (by decide),
      padicValNat.self h12, padicValNat.eq_zero_of_not_dvd (by decide)]
  have hv10 : padicValNat 2 10 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by rfl, padicValNat.mul (by decide) (by decide),
      padicValNat.self h12, padicValNat.eq_zero_of_not_dvd (by decide)]
  have hv12 : padicValNat 2 12 = 2 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by rfl, padicValNat.mul (by decide) (by decide),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
  have hv16 : padicValNat 2 16 = 4 := by rw [show (16 : ℕ) = 2 ^ 4 by rfl, padicValNat.prime_pow]
  have hv18 : padicValNat 2 18 = 1 := by
    rw [show (18 : ℕ) = 2 * 9 by rfl, padicValNat.mul (by decide) (by decide),
      padicValNat.self h12, padicValNat.eq_zero_of_not_dvd (by decide)]
  have hv28 : padicValNat 2 28 = 2 := by
    rw [show (28 : ℕ) = 2 ^ 2 * 7 by rfl, padicValNat.mul (by decide) (by decide),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
  have hv36 : padicValNat 2 36 = 2 := by
    rw [show (36 : ℕ) = 2 ^ 2 * 9 by rfl, padicValNat.mul (by decide) (by decide),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
  have hv40 : padicValNat 2 40 = 3 := by
    rw [show (40 : ℕ) = 2 ^ 3 * 5 by rfl, padicValNat.mul (by decide) (by decide),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide)]
  simp only [S10]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [hv2, hv4, hv6, hv10, hv12, hv16, hv18, hv28, hv36, hv40]
  ring

private lemma div_mul_ge_sub (n p : ℕ) (hp : 0 < p) : n ≤ p * (n / p) + (p - 1) := by
  have h1 := Nat.div_add_mod n p
  have h2 := Nat.mod_lt n hp
  omega

private lemma arith_S10_ge_167 (n : ℕ) (hn : 167 ≤ n) :
    n + n / 2 ≤
      n / 3 + 2 * (n / 5) + n / 7 + n / 11 + 2 * (n / 13) +
      4 * (n / 17) + n / 19 + 2 * (n / 29) + 2 * (n / 37) + 3 * (n / 41) := by
  have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h3 := div_mul_ge_sub n 3 (by decide)
  have h5 := div_mul_ge_sub n 5 (by decide)
  have h7 := div_mul_ge_sub n 7 (by decide)
  have h11 := div_mul_ge_sub n 11 (by decide)
  have h13 := div_mul_ge_sub n 13 (by decide)
  have h17 := div_mul_ge_sub n 17 (by decide)
  have h19 := div_mul_ge_sub n 19 (by decide)
  have h29 := div_mul_ge_sub n 29 (by decide)
  have h37 := div_mul_ge_sub n 37 (by decide)
  have h41 := div_mul_ge_sub n 41 (by decide)
  have hq :
      (n : ℚ) + (n / 2 : ℕ) ≤
        (n / 3 : ℕ) + 2 * (n / 5 : ℕ) + (n / 7 : ℕ) + (n / 11 : ℕ) + 2 * (n / 13 : ℕ) +
        4 * (n / 17 : ℕ) + (n / 19 : ℕ) + 2 * (n / 29 : ℕ) + 2 * (n / 37 : ℕ) + 3 * (n / 41 : ℕ) := by
    have hn' : (167 : ℚ) ≤ n := by exact_mod_cast hn
    have h2' : 2 * ((n / 2 : ℕ) : ℚ) ≤ n := by exact_mod_cast h2
    have h3' : (n : ℚ) ≤ 3 * ((n / 3 : ℕ) : ℚ) + 2 := by exact_mod_cast h3
    have h5' : (n : ℚ) ≤ 5 * ((n / 5 : ℕ) : ℚ) + 4 := by exact_mod_cast h5
    have h7' : (n : ℚ) ≤ 7 * ((n / 7 : ℕ) : ℚ) + 6 := by exact_mod_cast h7
    have h11' : (n : ℚ) ≤ 11 * ((n / 11 : ℕ) : ℚ) + 10 := by exact_mod_cast h11
    have h13' : (n : ℚ) ≤ 13 * ((n / 13 : ℕ) : ℚ) + 12 := by exact_mod_cast h13
    have h17' : (n : ℚ) ≤ 17 * ((n / 17 : ℕ) : ℚ) + 16 := by exact_mod_cast h17
    have h19' : (n : ℚ) ≤ 19 * ((n / 19 : ℕ) : ℚ) + 18 := by exact_mod_cast h19
    have h29' : (n : ℚ) ≤ 29 * ((n / 29 : ℕ) : ℚ) + 28 := by exact_mod_cast h29
    have h37' : (n : ℚ) ≤ 37 * ((n / 37 : ℕ) : ℚ) + 36 := by exact_mod_cast h37
    have h41' : (n : ℚ) ≤ 41 * ((n / 41 : ℕ) : ℚ) + 40 := by exact_mod_cast h41
    linarith
  exact_mod_cast hq

private def checkArithS10 : ℕ → Bool
  | 0 => true
  | m + 1 =>
    let n := m + 85
    decide (n + n / 2 ≤
      n / 3 + 2 * (n / 5) + n / 7 + n / 11 + 2 * (n / 13) +
      4 * (n / 17) + n / 19 + 2 * (n / 29) + 2 * (n / 37) + 3 * (n / 41)) &&
      checkArithS10 m

private lemma checkArithS10_ok : checkArithS10 82 = true := by decide

private lemma arith_S10_of_check : ∀ (k m : ℕ), checkArithS10 k = true → m < k →
    let n := m + 85
    n + n / 2 ≤
      n / 3 + 2 * (n / 5) + n / 7 + n / 11 + 2 * (n / 13) +
      4 * (n / 17) + n / 19 + 2 * (n / 29) + 2 * (n / 37) + 3 * (n / 41)
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, hchk, hm => by
    simp only [checkArithS10, Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases hmk : m = k
    · subst hmk; exact hchk.1
    · exact arith_S10_of_check k m hchk.2 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hmk)

private lemma not_dvd_of_ge_85 (n : ℕ) (hn : 85 ≤ n) : ¬ (denProd n ∣ numProd n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have harith :
      n + n / 2 ≤
        n / 3 + 2 * (n / 5) + n / 7 + n / 11 + 2 * (n / 13) +
        4 * (n / 17) + n / 19 + 2 * (n / 29) + 2 * (n / 37) + 3 * (n / 41) := by
    by_cases h167 : 167 ≤ n
    · exact arith_S10_ge_167 n h167
    · have hlt : n - 85 < 82 := by omega
      have h := arith_S10_of_check 82 (n - 85) checkArithS10_ok hlt
      simpa [Nat.sub_add_cancel hn] using h
  intro hdvd
  have hle : padicValNat 2 (denProd n) ≤ padicValNat 2 (numProd n) :=
    padicValNat_le_of_dvd (Nat.ne_of_gt (numProd_pos n)) hdvd
  rw [padicValNat_numProd] at hle
  have hfact_lt : padicValNat 2 n.factorial < n := by
    have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := 2) (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hn))
    simpa using h
  have hvb := v2_sum_bound S10 S10_prime S10_odd n
  rw [S10_sum_eval] at hvb
  linarith


-- ============================================================================
-- Fast finite verification for n ≤ 84 (kernel-reduced prime-valuation check)
-- ============================================================================

private lemma coprime_of_bezout {a b x y : ℕ} (h : a * x + 1 = b * y ∨ b * y + 1 = a * x) :
    Nat.Coprime a b := by
  refine Nat.coprime_of_dvd fun p hp ha hb => ?_
  have h1 : p ∣ 1 := by
    rcases h with h | h
    · exact (Nat.dvd_add_right (dvd_mul_of_dvd_left ha x)).mp (h ▸ dvd_mul_of_dvd_left hb y)
    · exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hb y)).mp (h ▸ dvd_mul_of_dvd_left ha x)
  exact hp.not_dvd_one h1

private lemma padicValNat_prod_eq_any {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hpt : (∏ i ∈ t, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hft
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul hfa hpt, ih hft]

private lemma dvd_of_prime_padicVal_le :
    ∀ (a b : ℕ), a ≠ 0 → b ≠ 0 →
      (∀ p : ℕ, p.Prime → padicValNat p a ≤ padicValNat p b) → a ∣ b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b ha hb hle
    by_cases ha1 : a = 1
    · rw [ha1]; exact one_dvd b
    · set p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      have : Fact p.Prime := ⟨hp⟩
      have hpa : p ∣ a := Nat.minFac_dvd a
      obtain ⟨a', ha'⟩ := hpa
      have ha'0 : a' ≠ 0 := by intro h0; rw [h0, mul_zero] at ha'; exact ha ha'
      have ha'_lt : a' < a := by
        have hp2 : 2 ≤ p := hp.two_le
        have ha'pos : 0 < a' := Nat.pos_of_ne_zero ha'0
        nlinarith
      have hvp_a : padicValNat p a = 1 + padicValNat p a' := by
        rw [ha', padicValNat.mul hp.ne_zero ha'0, padicValNat.self hp.one_lt]
      have hvp_b : 1 ≤ padicValNat p b := by
        have := hle p hp
        omega
      have hpb : p ∣ b := by
        have hpow : p ^ 1 ∣ b := (padicValNat_dvd_iff_le hb).mpr hvp_b
        simpa using hpow
      obtain ⟨b', hb'⟩ := hpb
      have hb'0 : b' ≠ 0 := by intro h0; rw [h0, mul_zero] at hb'; exact hb hb'
      have hle' : ∀ q : ℕ, q.Prime → padicValNat q a' ≤ padicValNat q b' := by
        intro q hq
        have : Fact q.Prime := ⟨hq⟩
        have hqle := hle q hq
        rw [ha', hb', padicValNat.mul hp.ne_zero ha'0, padicValNat.mul hp.ne_zero hb'0] at hqle
        omega
      have hdvd' : a' ∣ b' := ih a' ha'_lt b' ha'0 hb'0 hle'
      rw [ha', hb']
      exact mul_dvd_mul_left p hdvd'

private lemma prime_dvd_finset_prod_exists {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp at hdvd
    exact absurd hdvd hp.ne_one
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a t, h⟩
    · rcases ih h with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma not_dvd_denProd_of_gt {n p : ℕ} (hp : p.Prime) (hnp : n < p) :
    ¬ (p ∣ denProd n) := by
  intro hdvd
  unfold denProd at hdvd
  rcases prime_dvd_finset_prod_exists hp (Finset.Icc 1 n) Nat.totient hdvd with ⟨k, hk, hpk⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
  have hphi_pos : 0 < Nat.totient k := Nat.totient_pos.mpr hk1
  have hphi_le : Nat.totient k ≤ k := Nat.totient_le k
  have hp_le : p ≤ Nat.totient k := Nat.le_of_dvd hphi_pos hpk
  omega

private def vpFuel (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x ≠ 0 ∧ x % p = 0 then 1 + vpFuel p fuel (x / p) else 0

private lemma vpFuel_eq_padicValNat (p : ℕ) (hp : p.Prime) :
    ∀ (fuel x : ℕ), x < 2 ^ fuel → vpFuel p fuel x = padicValNat p x
  | 0, x, hx => by
    have hx0 : x = 0 := by omega
    simp [vpFuel, hx0]
  | fuel + 1, x, hx => by
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 ≤ p := hp.two_le
    by_cases h : x ≠ 0 ∧ x % p = 0
    · rcases h with ⟨hx0, hmod⟩
      have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
      have hmul : p * (x / p) = x := Nat.mul_div_cancel' hdvd
      have hdiv_ne : x / p ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hx0 hmul.symm
      have hdiv_lt : x / p < 2 ^ fuel := by
        have hle2 : 2 * (x / p) ≤ p * (x / p) := Nat.mul_le_mul_right _ hp2
        rw [pow_succ'] at hx
        omega
      calc
        vpFuel p (fuel + 1) x = 1 + vpFuel p fuel (x / p) := by simp [vpFuel, hx0, hmod]
        _ = 1 + padicValNat p (x / p) := by rw [vpFuel_eq_padicValNat p hp fuel (x / p) hdiv_lt]
        _ = padicValNat p (p * (x / p)) := by
          rw [padicValNat.mul hp.ne_zero hdiv_ne, padicValNat.self hp.one_lt]
        _ = padicValNat p x := by rw [hmul]
    · simp only [vpFuel, if_neg h]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hndvd : ¬ (p ∣ x) := by
          intro hdvd
          exact h ⟨hx0, Nat.mod_eq_zero_of_dvd hdvd⟩
        exact (padicValNat.eq_zero_of_not_dvd hndvd).symm

private def phi84List : List ℕ :=
  [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42, 20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70, 24, 72, 36, 40, 36, 60, 24, 78, 32, 54, 40, 82, 24]

private def phi84 (k : ℕ) : ℕ := phi84List.getD k 0

private lemma phi_val_1 : Nat.totient 1 = 1 := Nat.totient_one
private lemma phi_val_2 : Nat.totient 2 = 1 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]
private lemma phi_val_3 : Nat.totient 3 = 2 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
private lemma phi_val_4 : Nat.totient 4 = 2 := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide)]; rfl
private lemma phi_val_5 : Nat.totient 5 = 4 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
private lemma phi_val_6 : Nat.totient 6 = 2 := by rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.totient_mul (coprime_of_bezout (x := 1) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_3]
private lemma phi_val_7 : Nat.totient 7 = 6 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
private lemma phi_val_8 : Nat.totient 8 = 4 := by rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide)]; rfl
private lemma phi_val_9 : Nat.totient 9 = 6 := by rw [show (9 : ℕ) = 3 ^ 2 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by decide)]; rfl
private lemma phi_val_10 : Nat.totient 10 = 4 := by rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.totient_mul (coprime_of_bezout (x := 2) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_5]
private lemma phi_val_11 : Nat.totient 11 = 10 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
private lemma phi_val_12 : Nat.totient 12 = 4 := by rw [show (12 : ℕ) = 4 * 3 from rfl, Nat.totient_mul (coprime_of_bezout (x := 1) (y := 1) (Or.inr rfl)), phi_val_4, phi_val_3]
private lemma phi_val_13 : Nat.totient 13 = 12 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
private lemma phi_val_14 : Nat.totient 14 = 6 := by rw [show (14 : ℕ) = 2 * 7 from rfl, Nat.totient_mul (coprime_of_bezout (x := 3) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_7]
private lemma phi_val_15 : Nat.totient 15 = 8 := by rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.totient_mul (coprime_of_bezout (a := 3) (b := 5) (x := 2) (y := 1) (Or.inr rfl)), phi_val_3, phi_val_5]
private lemma phi_val_16 : Nat.totient 16 = 8 := by rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide)]; rfl
private lemma phi_val_17 : Nat.totient 17 = 16 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]
private lemma phi_val_18 : Nat.totient 18 = 6 := by rw [show (18 : ℕ) = 2 * 9 from rfl, Nat.totient_mul (coprime_of_bezout (x := 4) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_9]
private lemma phi_val_19 : Nat.totient 19 = 18 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
private lemma phi_val_20 : Nat.totient 20 = 8 := by rw [show (20 : ℕ) = 4 * 5 from rfl, Nat.totient_mul (coprime_of_bezout (x := 1) (y := 1) (Or.inl rfl)), phi_val_4, phi_val_5]
private lemma phi_val_21 : Nat.totient 21 = 12 := by rw [show (21 : ℕ) = 3 * 7 from rfl, Nat.totient_mul (coprime_of_bezout (x := 2) (y := 1) (Or.inl rfl)), phi_val_3, phi_val_7]
private lemma phi_val_22 : Nat.totient 22 = 10 := by rw [show (22 : ℕ) = 2 * 11 from rfl, Nat.totient_mul (coprime_of_bezout (x := 5) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_11]
private lemma phi_val_23 : Nat.totient 23 = 22 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 23)]
private lemma phi_val_24 : Nat.totient 24 = 8 := by rw [show (24 : ℕ) = 8 * 3 from rfl, Nat.totient_mul (coprime_of_bezout (x := 1) (y := 3) (Or.inl rfl)), phi_val_8, phi_val_3]
private lemma phi_val_25 : Nat.totient 25 = 20 := by rw [show (25 : ℕ) = 5 ^ 2 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by decide)]; rfl
private lemma phi_val_26 : Nat.totient 26 = 12 := by rw [show (26 : ℕ) = 2 * 13 from rfl, Nat.totient_mul (coprime_of_bezout (x := 6) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_13]
private lemma phi_val_27 : Nat.totient 27 = 18 := by rw [show (27 : ℕ) = 3 ^ 3 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by decide)]; rfl
private lemma phi_val_28 : Nat.totient 28 = 12 := by rw [show (28 : ℕ) = 4 * 7 from rfl, Nat.totient_mul (coprime_of_bezout (a := 4) (b := 7) (x := 2) (y := 1) (Or.inr rfl)), phi_val_4, phi_val_7]
private lemma phi_val_29 : Nat.totient 29 = 28 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 29)]
private lemma phi_val_30 : Nat.totient 30 = 8 := by rw [show (30 : ℕ) = 2 * 15 from rfl, Nat.totient_mul (coprime_of_bezout (x := 7) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_15]
private lemma phi_val_31 : Nat.totient 31 = 30 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 31)]
private lemma phi_val_32 : Nat.totient 32 = 16 := by rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide)]; rfl
private lemma phi_val_33 : Nat.totient 33 = 20 := by rw [show (33 : ℕ) = 3 * 11 from rfl, Nat.totient_mul (coprime_of_bezout (x := 4) (y := 1) (Or.inr rfl)), phi_val_3, phi_val_11]
private lemma phi_val_34 : Nat.totient 34 = 16 := by rw [show (34 : ℕ) = 2 * 17 from rfl, Nat.totient_mul (coprime_of_bezout (x := 8) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_17]
private lemma phi_val_35 : Nat.totient 35 = 24 := by rw [show (35 : ℕ) = 5 * 7 from rfl, Nat.totient_mul (coprime_of_bezout (a := 5) (b := 7) (x := 3) (y := 2) (Or.inr rfl)), phi_val_5, phi_val_7]
private lemma phi_val_36 : Nat.totient 36 = 12 := by rw [show (36 : ℕ) = 4 * 9 from rfl, Nat.totient_mul (coprime_of_bezout (x := 2) (y := 1) (Or.inl rfl)), phi_val_4, phi_val_9]
private lemma phi_val_37 : Nat.totient 37 = 36 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]
private lemma phi_val_38 : Nat.totient 38 = 18 := by rw [show (38 : ℕ) = 2 * 19 from rfl, Nat.totient_mul (coprime_of_bezout (x := 9) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_19]
private lemma phi_val_39 : Nat.totient 39 = 24 := by rw [show (39 : ℕ) = 3 * 13 from rfl, Nat.totient_mul (coprime_of_bezout (x := 4) (y := 1) (Or.inl rfl)), phi_val_3, phi_val_13]
private lemma phi_val_40 : Nat.totient 40 = 16 := by rw [show (40 : ℕ) = 8 * 5 from rfl, Nat.totient_mul (coprime_of_bezout (x := 2) (y := 3) (Or.inr rfl)), phi_val_8, phi_val_5]
private lemma phi_val_41 : Nat.totient 41 = 40 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 41)]
private lemma phi_val_42 : Nat.totient 42 = 12 := by rw [show (42 : ℕ) = 2 * 21 from rfl, Nat.totient_mul (coprime_of_bezout (x := 10) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_21]
private lemma phi_val_43 : Nat.totient 43 = 42 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 43)]
private lemma phi_val_44 : Nat.totient 44 = 20 := by rw [show (44 : ℕ) = 4 * 11 from rfl, Nat.totient_mul (coprime_of_bezout (x := 3) (y := 1) (Or.inr rfl)), phi_val_4, phi_val_11]
private lemma phi_val_45 : Nat.totient 45 = 24 := by rw [show (45 : ℕ) = 9 * 5 from rfl, Nat.totient_mul (coprime_of_bezout (a := 9) (b := 5) (x := 1) (y := 2) (Or.inl rfl)), phi_val_9, phi_val_5]
private lemma phi_val_46 : Nat.totient 46 = 22 := by rw [show (46 : ℕ) = 2 * 23 from rfl, Nat.totient_mul (coprime_of_bezout (x := 11) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_23]
private lemma phi_val_47 : Nat.totient 47 = 46 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 47)]
private lemma phi_val_48 : Nat.totient 48 = 16 := by rw [show (48 : ℕ) = 16 * 3 from rfl, Nat.totient_mul (coprime_of_bezout (x := 1) (y := 5) (Or.inr rfl)), phi_val_16, phi_val_3]
private lemma phi_val_49 : Nat.totient 49 = 42 := by rw [show (49 : ℕ) = 7 ^ 2 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by decide)]; rfl
private lemma phi_val_50 : Nat.totient 50 = 20 := by rw [show (50 : ℕ) = 2 * 25 from rfl, Nat.totient_mul (coprime_of_bezout (x := 12) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_25]
private lemma phi_val_51 : Nat.totient 51 = 32 := by rw [show (51 : ℕ) = 3 * 17 from rfl, Nat.totient_mul (coprime_of_bezout (x := 6) (y := 1) (Or.inr rfl)), phi_val_3, phi_val_17]
private lemma phi_val_52 : Nat.totient 52 = 24 := by rw [show (52 : ℕ) = 4 * 13 from rfl, Nat.totient_mul (coprime_of_bezout (x := 3) (y := 1) (Or.inl rfl)), phi_val_4, phi_val_13]
private lemma phi_val_53 : Nat.totient 53 = 52 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 53)]
private lemma phi_val_54 : Nat.totient 54 = 18 := by rw [show (54 : ℕ) = 2 * 27 from rfl, Nat.totient_mul (coprime_of_bezout (x := 13) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_27]
private lemma phi_val_55 : Nat.totient 55 = 40 := by rw [show (55 : ℕ) = 5 * 11 from rfl, Nat.totient_mul (coprime_of_bezout (x := 2) (y := 1) (Or.inl rfl)), phi_val_5, phi_val_11]
private lemma phi_val_56 : Nat.totient 56 = 24 := by rw [show (56 : ℕ) = 8 * 7 from rfl, Nat.totient_mul (coprime_of_bezout (x := 1) (y := 1) (Or.inr rfl)), phi_val_8, phi_val_7]
private lemma phi_val_57 : Nat.totient 57 = 36 := by rw [show (57 : ℕ) = 3 * 19 from rfl, Nat.totient_mul (coprime_of_bezout (x := 6) (y := 1) (Or.inl rfl)), phi_val_3, phi_val_19]
private lemma phi_val_58 : Nat.totient 58 = 28 := by rw [show (58 : ℕ) = 2 * 29 from rfl, Nat.totient_mul (coprime_of_bezout (x := 14) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_29]
private lemma phi_val_59 : Nat.totient 59 = 58 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 59)]
private lemma phi_val_60 : Nat.totient 60 = 16 := by rw [show (60 : ℕ) = 4 * 15 from rfl, Nat.totient_mul (coprime_of_bezout (x := 4) (y := 1) (Or.inr rfl)), phi_val_4, phi_val_15]
private lemma phi_val_61 : Nat.totient 61 = 60 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 61)]
private lemma phi_val_62 : Nat.totient 62 = 30 := by rw [show (62 : ℕ) = 2 * 31 from rfl, Nat.totient_mul (coprime_of_bezout (x := 15) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_31]
private lemma phi_val_63 : Nat.totient 63 = 36 := by rw [show (63 : ℕ) = 9 * 7 from rfl, Nat.totient_mul (coprime_of_bezout (a := 9) (b := 7) (x := 3) (y := 4) (Or.inl rfl)), phi_val_9, phi_val_7]
private lemma phi_val_64 : Nat.totient 64 = 32 := by rw [show (64 : ℕ) = 2 ^ 6 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide)]; rfl
private lemma phi_val_65 : Nat.totient 65 = 48 := by rw [show (65 : ℕ) = 5 * 13 from rfl, Nat.totient_mul (coprime_of_bezout (x := 5) (y := 2) (Or.inl rfl)), phi_val_5, phi_val_13]
private lemma phi_val_66 : Nat.totient 66 = 20 := by rw [show (66 : ℕ) = 2 * 33 from rfl, Nat.totient_mul (coprime_of_bezout (x := 16) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_33]
private lemma phi_val_67 : Nat.totient 67 = 66 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 67)]
private lemma phi_val_68 : Nat.totient 68 = 32 := by rw [show (68 : ℕ) = 4 * 17 from rfl, Nat.totient_mul (coprime_of_bezout (x := 4) (y := 1) (Or.inl rfl)), phi_val_4, phi_val_17]
private lemma phi_val_69 : Nat.totient 69 = 44 := by rw [show (69 : ℕ) = 3 * 23 from rfl, Nat.totient_mul (coprime_of_bezout (x := 8) (y := 1) (Or.inr rfl)), phi_val_3, phi_val_23]
private lemma phi_val_70 : Nat.totient 70 = 24 := by rw [show (70 : ℕ) = 2 * 35 from rfl, Nat.totient_mul (coprime_of_bezout (x := 17) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_35]
private lemma phi_val_71 : Nat.totient 71 = 70 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 71)]
private lemma phi_val_72 : Nat.totient 72 = 24 := by rw [show (72 : ℕ) = 8 * 9 from rfl, Nat.totient_mul (coprime_of_bezout (x := 1) (y := 1) (Or.inl rfl)), phi_val_8, phi_val_9]
private lemma phi_val_73 : Nat.totient 73 = 72 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 73)]
private lemma phi_val_74 : Nat.totient 74 = 36 := by rw [show (74 : ℕ) = 2 * 37 from rfl, Nat.totient_mul (coprime_of_bezout (x := 18) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_37]
private lemma phi_val_75 : Nat.totient 75 = 40 := by rw [show (75 : ℕ) = 3 * 25 from rfl, Nat.totient_mul (coprime_of_bezout (x := 8) (y := 1) (Or.inl rfl)), phi_val_3, phi_val_25]
private lemma phi_val_76 : Nat.totient 76 = 36 := by rw [show (76 : ℕ) = 4 * 19 from rfl, Nat.totient_mul (coprime_of_bezout (x := 5) (y := 1) (Or.inr rfl)), phi_val_4, phi_val_19]
private lemma phi_val_77 : Nat.totient 77 = 60 := by rw [show (77 : ℕ) = 7 * 11 from rfl, Nat.totient_mul (coprime_of_bezout (x := 3) (y := 2) (Or.inl rfl)), phi_val_7, phi_val_11]
private lemma phi_val_78 : Nat.totient 78 = 24 := by rw [show (78 : ℕ) = 2 * 39 from rfl, Nat.totient_mul (coprime_of_bezout (x := 19) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_39]
private lemma phi_val_79 : Nat.totient 79 = 78 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 79)]
private lemma phi_val_80 : Nat.totient 80 = 32 := by rw [show (80 : ℕ) = 16 * 5 from rfl, Nat.totient_mul (coprime_of_bezout (x := 1) (y := 3) (Or.inr rfl)), phi_val_16, phi_val_5]
private lemma phi_val_81 : Nat.totient 81 = 54 := by rw [show (81 : ℕ) = 3 ^ 4 from rfl, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by decide)]; rfl
private lemma phi_val_82 : Nat.totient 82 = 40 := by rw [show (82 : ℕ) = 2 * 41 from rfl, Nat.totient_mul (coprime_of_bezout (x := 20) (y := 1) (Or.inl rfl)), phi_val_2, phi_val_41]
private lemma phi_val_83 : Nat.totient 83 = 82 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 83)]
private lemma phi_val_84 : Nat.totient 84 = 24 := by rw [show (84 : ℕ) = 4 * 21 from rfl, Nat.totient_mul (coprime_of_bezout (x := 5) (y := 1) (Or.inl rfl)), phi_val_4, phi_val_21]

private lemma phi84_eq_b0 (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 9) : Nat.totient k = phi84 k := by
  by_cases h_1 : k = 1
  · subst h_1; exact phi_val_1
  by_cases h_2 : k = 2
  · subst h_2; exact phi_val_2
  by_cases h_3 : k = 3
  · subst h_3; exact phi_val_3
  by_cases h_4 : k = 4
  · subst h_4; exact phi_val_4
  by_cases h_5 : k = 5
  · subst h_5; exact phi_val_5
  by_cases h_6 : k = 6
  · subst h_6; exact phi_val_6
  by_cases h_7 : k = 7
  · subst h_7; exact phi_val_7
  by_cases h_8 : k = 8
  · subst h_8; exact phi_val_8
  have h_9 : k = 9 := by omega
  subst h_9; exact phi_val_9

private lemma phi84_eq_b1 (k : ℕ) (h1 : 10 ≤ k) (h2 : k ≤ 19) : Nat.totient k = phi84 k := by
  by_cases h_10 : k = 10
  · subst h_10; exact phi_val_10
  by_cases h_11 : k = 11
  · subst h_11; exact phi_val_11
  by_cases h_12 : k = 12
  · subst h_12; exact phi_val_12
  by_cases h_13 : k = 13
  · subst h_13; exact phi_val_13
  by_cases h_14 : k = 14
  · subst h_14; exact phi_val_14
  by_cases h_15 : k = 15
  · subst h_15; exact phi_val_15
  by_cases h_16 : k = 16
  · subst h_16; exact phi_val_16
  by_cases h_17 : k = 17
  · subst h_17; exact phi_val_17
  by_cases h_18 : k = 18
  · subst h_18; exact phi_val_18
  have h_19 : k = 19 := by omega
  subst h_19; exact phi_val_19

private lemma phi84_eq_b2 (k : ℕ) (h1 : 20 ≤ k) (h2 : k ≤ 29) : Nat.totient k = phi84 k := by
  by_cases h_20 : k = 20
  · subst h_20; exact phi_val_20
  by_cases h_21 : k = 21
  · subst h_21; exact phi_val_21
  by_cases h_22 : k = 22
  · subst h_22; exact phi_val_22
  by_cases h_23 : k = 23
  · subst h_23; exact phi_val_23
  by_cases h_24 : k = 24
  · subst h_24; exact phi_val_24
  by_cases h_25 : k = 25
  · subst h_25; exact phi_val_25
  by_cases h_26 : k = 26
  · subst h_26; exact phi_val_26
  by_cases h_27 : k = 27
  · subst h_27; exact phi_val_27
  by_cases h_28 : k = 28
  · subst h_28; exact phi_val_28
  have h_29 : k = 29 := by omega
  subst h_29; exact phi_val_29

private lemma phi84_eq_b3 (k : ℕ) (h1 : 30 ≤ k) (h2 : k ≤ 39) : Nat.totient k = phi84 k := by
  by_cases h_30 : k = 30
  · subst h_30; exact phi_val_30
  by_cases h_31 : k = 31
  · subst h_31; exact phi_val_31
  by_cases h_32 : k = 32
  · subst h_32; exact phi_val_32
  by_cases h_33 : k = 33
  · subst h_33; exact phi_val_33
  by_cases h_34 : k = 34
  · subst h_34; exact phi_val_34
  by_cases h_35 : k = 35
  · subst h_35; exact phi_val_35
  by_cases h_36 : k = 36
  · subst h_36; exact phi_val_36
  by_cases h_37 : k = 37
  · subst h_37; exact phi_val_37
  by_cases h_38 : k = 38
  · subst h_38; exact phi_val_38
  have h_39 : k = 39 := by omega
  subst h_39; exact phi_val_39

private lemma phi84_eq_b4 (k : ℕ) (h1 : 40 ≤ k) (h2 : k ≤ 49) : Nat.totient k = phi84 k := by
  by_cases h_40 : k = 40
  · subst h_40; exact phi_val_40
  by_cases h_41 : k = 41
  · subst h_41; exact phi_val_41
  by_cases h_42 : k = 42
  · subst h_42; exact phi_val_42
  by_cases h_43 : k = 43
  · subst h_43; exact phi_val_43
  by_cases h_44 : k = 44
  · subst h_44; exact phi_val_44
  by_cases h_45 : k = 45
  · subst h_45; exact phi_val_45
  by_cases h_46 : k = 46
  · subst h_46; exact phi_val_46
  by_cases h_47 : k = 47
  · subst h_47; exact phi_val_47
  by_cases h_48 : k = 48
  · subst h_48; exact phi_val_48
  have h_49 : k = 49 := by omega
  subst h_49; exact phi_val_49

private lemma phi84_eq_b5 (k : ℕ) (h1 : 50 ≤ k) (h2 : k ≤ 59) : Nat.totient k = phi84 k := by
  by_cases h_50 : k = 50
  · subst h_50; exact phi_val_50
  by_cases h_51 : k = 51
  · subst h_51; exact phi_val_51
  by_cases h_52 : k = 52
  · subst h_52; exact phi_val_52
  by_cases h_53 : k = 53
  · subst h_53; exact phi_val_53
  by_cases h_54 : k = 54
  · subst h_54; exact phi_val_54
  by_cases h_55 : k = 55
  · subst h_55; exact phi_val_55
  by_cases h_56 : k = 56
  · subst h_56; exact phi_val_56
  by_cases h_57 : k = 57
  · subst h_57; exact phi_val_57
  by_cases h_58 : k = 58
  · subst h_58; exact phi_val_58
  have h_59 : k = 59 := by omega
  subst h_59; exact phi_val_59

private lemma phi84_eq_b6 (k : ℕ) (h1 : 60 ≤ k) (h2 : k ≤ 69) : Nat.totient k = phi84 k := by
  by_cases h_60 : k = 60
  · subst h_60; exact phi_val_60
  by_cases h_61 : k = 61
  · subst h_61; exact phi_val_61
  by_cases h_62 : k = 62
  · subst h_62; exact phi_val_62
  by_cases h_63 : k = 63
  · subst h_63; exact phi_val_63
  by_cases h_64 : k = 64
  · subst h_64; exact phi_val_64
  by_cases h_65 : k = 65
  · subst h_65; exact phi_val_65
  by_cases h_66 : k = 66
  · subst h_66; exact phi_val_66
  by_cases h_67 : k = 67
  · subst h_67; exact phi_val_67
  by_cases h_68 : k = 68
  · subst h_68; exact phi_val_68
  have h_69 : k = 69 := by omega
  subst h_69; exact phi_val_69

private lemma phi84_eq_b7 (k : ℕ) (h1 : 70 ≤ k) (h2 : k ≤ 79) : Nat.totient k = phi84 k := by
  by_cases h_70 : k = 70
  · subst h_70; exact phi_val_70
  by_cases h_71 : k = 71
  · subst h_71; exact phi_val_71
  by_cases h_72 : k = 72
  · subst h_72; exact phi_val_72
  by_cases h_73 : k = 73
  · subst h_73; exact phi_val_73
  by_cases h_74 : k = 74
  · subst h_74; exact phi_val_74
  by_cases h_75 : k = 75
  · subst h_75; exact phi_val_75
  by_cases h_76 : k = 76
  · subst h_76; exact phi_val_76
  by_cases h_77 : k = 77
  · subst h_77; exact phi_val_77
  by_cases h_78 : k = 78
  · subst h_78; exact phi_val_78
  have h_79 : k = 79 := by omega
  subst h_79; exact phi_val_79

private lemma phi84_eq_b8 (k : ℕ) (h1 : 80 ≤ k) (h2 : k ≤ 84) : Nat.totient k = phi84 k := by
  by_cases h_80 : k = 80
  · subst h_80; exact phi_val_80
  by_cases h_81 : k = 81
  · subst h_81; exact phi_val_81
  by_cases h_82 : k = 82
  · subst h_82; exact phi_val_82
  by_cases h_83 : k = 83
  · subst h_83; exact phi_val_83
  have h_84 : k = 84 := by omega
  subst h_84; exact phi_val_84

private lemma phi84_eq (k : ℕ) (hk1 : 1 ≤ k) (hk84 : k ≤ 84) : Nat.totient k = phi84 k := by
  by_cases hb0 : k ≤ 9
  · exact phi84_eq_b0 k (by omega) hb0
  by_cases hb1 : k ≤ 19
  · exact phi84_eq_b1 k (by omega) hb1
  by_cases hb2 : k ≤ 29
  · exact phi84_eq_b2 k (by omega) hb2
  by_cases hb3 : k ≤ 39
  · exact phi84_eq_b3 k (by omega) hb3
  by_cases hb4 : k ≤ 49
  · exact phi84_eq_b4 k (by omega) hb4
  by_cases hb5 : k ≤ 59
  · exact phi84_eq_b5 k (by omega) hb5
  by_cases hb6 : k ≤ 69
  · exact phi84_eq_b6 k (by omega) hb6
  by_cases hb7 : k ≤ 79
  · exact phi84_eq_b7 k (by omega) hb7
  exact phi84_eq_b8 k (by omega) hk84

private def vpNumRec (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => vpNumRec p n + 2 * vpFuel p 7 (n + 1)

private def vpDenRec (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => vpDenRec p n + vpFuel p 7 (phi84 (n + 1))

private lemma vpNumRec_eq (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : n ≤ 84) :
    vpNumRec p n = padicValNat p (numProd n) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp [vpNumRec, numProd]
  | succ m ih =>
    simp only [vpNumRec, numProd] at ih ⊢
    rw [ih (by omega), Finset.prod_Icc_succ_top (Nat.succ_pos m)]
    have h1 : (∏ k ∈ Finset.Icc 1 m, k ^ 2) ≠ 0 := Nat.ne_of_gt (numProd_pos m)
    have h2 : (m + 1) ^ 2 ≠ 0 := by positivity
    rw [padicValNat.mul h1 h2, pow_two, padicValNat.mul (by omega) (by omega),
      vpFuel_eq_padicValNat p hp 7 (m + 1) (by omega)]
    ring

private lemma vpDenRec_eq (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : n ≤ 84) :
    vpDenRec p n = padicValNat p (denProd n) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp [vpDenRec, denProd]
  | succ m ih =>
    simp only [vpDenRec, denProd] at ih ⊢
    rw [ih (by omega), Finset.prod_Icc_succ_top (Nat.succ_pos m)]
    have h1 : (∏ k ∈ Finset.Icc 1 m, Nat.totient k) ≠ 0 := Nat.ne_of_gt (denProd_pos m)
    have h2 : Nat.totient (m + 1) ≠ 0 := Nat.ne_of_gt (Nat.totient_pos.mpr (Nat.succ_pos m))
    have hphi_le : Nat.totient (m + 1) ≤ m + 1 := Nat.totient_le (m + 1)
    rw [padicValNat.mul h1 h2, ← phi84_eq (m + 1) (by omega) hn,
      vpFuel_eq_padicValNat p hp 7 (Nat.totient (m + 1)) (by omega)]

private def isIntTarget (n : ℕ) : Bool :=
  (1 ≤ n && n ≤ 34) || n == 36 || n == 38

private def checkPrimeIntUpTo (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, cur, accVNum, accVDen =>
    let n := cur + 1
    let nVNum := accVNum + 2 * vpFuel p 7 n
    let nVDen := accVDen + vpFuel p 7 (phi84 n)
    let ok := if isIntTarget n then decide (nVDen ≤ nVNum) else true
    ok && checkPrimeIntUpTo p rem n nVNum nVDen

private def primes38 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private lemma checkIntPrimes_ok :
    primes38.all (fun p => checkPrimeIntUpTo p 38 0 0 0) = true := by decide

private lemma checkPrimeIntUpTo_sound (p : ℕ) :
    ∀ (rem cur : ℕ), checkPrimeIntUpTo p rem cur (vpNumRec p cur) (vpDenRec p cur) = true →
      ∀ n : ℕ, cur < n → n ≤ cur + rem → isIntTarget n = true →
        vpDenRec p n ≤ vpNumRec p n
  | 0, _, _, _, h1, h2, _ => by omega
  | rem + 1, cur, hchk, n, h1, h2, ht => by
    simp only [checkPrimeIntUpTo, Bool.and_eq_true] at hchk
    have hstepNum : vpNumRec p cur + 2 * vpFuel p 7 (cur + 1) = vpNumRec p (cur + 1) := rfl
    have hstepDen : vpDenRec p cur + vpFuel p 7 (phi84 (cur + 1)) = vpDenRec p (cur + 1) := rfl
    by_cases hnc : n = cur + 1
    · subst hnc
      have hok := hchk.1
      simp only [ht, ↓reduceIte, decide_eq_true_eq] at hok
      exact hok
    · rw [hstepNum, hstepDen] at hchk
      exact checkPrimeIntUpTo_sound p rem (cur + 1) hchk.2 n (by omega) (by omega) ht

private lemma prime_le_38_mem (p : ℕ) (hp : p.Prime) (h38 : p ≤ 38) : p ∈ primes38 := by
  have hdec : ∀ k ∈ Finset.Icc 2 38,
      (k = 2 ∨ k % 2 ≠ 0) → (k = 3 ∨ k % 3 ≠ 0) → (k = 5 ∨ k % 5 ≠ 0) → k ∈ primes38 := by
    decide
  have h2 : p = 2 ∨ p % 2 ≠ 0 := by
    by_cases h : p % 2 = 0
    · left; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
    · right; exact h
  have h3 : p = 3 ∨ p % 3 ≠ 0 := by
    by_cases h : p % 3 = 0
    · left; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
    · right; exact h
  have h5 : p = 5 ∨ p % 5 ≠ 0 := by
    by_cases h : p % 5 = 0
    · left; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
    · right; exact h
  exact hdec p (Finset.mem_Icc.mpr ⟨hp.two_le, h38⟩) h2 h3 h5

private def checkNonIntUpTo : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, cur, accVNum, accVDen =>
    let n := cur + 1
    let nVNum := accVNum + 2 * vpFuel 2 7 n
    let nVDen := accVDen + vpFuel 2 7 (phi84 n)
    let ok := if isIntTarget n then true else decide (nVNum < nVDen)
    ok && checkNonIntUpTo rem n nVNum nVDen

private lemma checkNonIntUpTo_ok : checkNonIntUpTo 84 0 0 0 = true := by decide

private lemma checkNonIntUpTo_sound :
    ∀ (rem cur : ℕ), checkNonIntUpTo rem cur (vpNumRec 2 cur) (vpDenRec 2 cur) = true →
      ∀ n : ℕ, cur < n → n ≤ cur + rem → isIntTarget n = false →
        vpNumRec 2 n < vpDenRec 2 n
  | 0, _, _, _, h1, h2, _ => by omega
  | rem + 1, cur, hchk, n, h1, h2, ht => by
    simp only [checkNonIntUpTo, Bool.and_eq_true] at hchk
    have hstepNum : vpNumRec 2 cur + 2 * vpFuel 2 7 (cur + 1) = vpNumRec 2 (cur + 1) := rfl
    have hstepDen : vpDenRec 2 cur + vpFuel 2 7 (phi84 (cur + 1)) = vpDenRec 2 (cur + 1) := rfl
    by_cases hnc : n = cur + 1
    · subst hnc
      have hok := hchk.1
      simp only [ht, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
      exact hok
    · rw [hstepNum, hstepDen] at hchk
      exact checkNonIntUpTo_sound rem (cur + 1) hchk.2 n (by omega) (by omega) ht

private lemma main_theorem :
    ∀ n : ℕ, 1 ≤ n → (((OeisA60841.lcmMatrix n).det)⁻¹.den = 1 ↔ n ∈ OeisA60841.integerDetN) := by
  intro n hn
  rw [det_inv_den_eq_one_iff]
  by_cases hmem : n ∈ OeisA60841.integerDetN
  · simp only [hmem, iff_true]
    have hmem' : (1 ≤ n ∧ n ≤ 34) ∨ n = 36 ∨ n = 38 := by
      simp only [OeisA60841.integerDetN, Set.mem_union, Set.mem_Icc,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      exact hmem
    have ht : isIntTarget n = true := by
      simp only [isIntTarget, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega
    refine dvd_of_prime_padicVal_le (denProd n) (numProd n)
      (Nat.ne_of_gt (denProd_pos n)) (Nat.ne_of_gt (numProd_pos n)) fun p hp => ?_
    by_cases hp38 : p ≤ 38
    · have hpmem : p ∈ primes38 := prime_le_38_mem p hp hp38
      have hchk : checkPrimeIntUpTo p 38 0 0 0 = true :=
        (List.all_eq_true.mp checkIntPrimes_ok) p hpmem
      have hvle := checkPrimeIntUpTo_sound p 38 0 hchk n (by omega) (by omega) ht
      rwa [vpDenRec_eq p hp n (by omega), vpNumRec_eq p hp n (by omega)] at hvle
    · have hndvd : ¬ (p ∣ denProd n) := not_dvd_denProd_of_gt hp (by omega)
      rw [padicValNat.eq_zero_of_not_dvd hndvd]
      exact Nat.zero_le _
  · simp only [hmem, iff_false]
    by_cases h85 : 85 ≤ n
    · exact not_dvd_of_ge_85 n h85
    · have hle84 : n ≤ 84 := by omega
      have hnot' : ¬ ((1 ≤ n ∧ n ≤ 34) ∨ n = 36 ∨ n = 38) := by
        simp only [OeisA60841.integerDetN, Set.mem_union, Set.mem_Icc,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        exact hmem
      have ht : isIntTarget n = false := by
        cases h : isIntTarget n
        · rfl
        · exfalso
          simp only [isIntTarget, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          omega
      have hv_lt := checkNonIntUpTo_sound 84 0 checkNonIntUpTo_ok n (by omega) (by omega) ht
      rw [vpNumRec_eq 2 Nat.prime_two n hle84, vpDenRec_eq 2 Nat.prime_two n hle84] at hv_lt
      intro hdvd
      have hle := padicValNat_le_of_dvd (Nat.ne_of_gt (numProd_pos n)) hdvd
      omega

end OeisA60841Proof

theorem OeisA60841.conjecture1 :
    ∀ n : ℕ, 1 ≤ n → (((OeisA60841.lcmMatrix n).det)⁻¹.den = 1 ↔ n ∈ OeisA60841.integerDetN) :=
  OeisA60841Proof.main_theorem

#print axioms OeisA60841.conjecture1
