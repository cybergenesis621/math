module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Kernel-Verified Proof of `OeisA357513.general_supercongruence`

Upstream target:
  `FormalConjectures/OEIS/357513.lean:100` (`formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`)
  `theorem OeisA357513.general_supercongruence (m : ℕ) :`
  `  ∃ (exceptions : Finset ℕ), ∀ p, p.Prime → p ∉ exceptions → u m (p - 1) = (0 : ZMod (p ^ 4))`

This proves the full open generalization for ALL `m : ℕ` (extending AlphaProof's `m = 1`
theorem `a357513_supercongruence`) with the explicit finite exception bound
`exceptions = Finset.range (2 * m + 6)` (holding for EVERY prime `p ≥ 2m + 6`).

Zero placeholders, zero compiler-trusted evaluation, standard Lean axioms only.
-/

@[expose] public section

namespace OeisA357513

/--
Let `m` be a nonnegative integer and set `u m n` = the numerator of
`∑_{k=1}^n (1 / k^(2m+1)) * C(n, k)^2 * C(n+k, k)^2`.
(Byte-exact verbatim definition from `FormalConjectures/OEIS/357513.lean:91-93`.)
-/
noncomputable def u (m : ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 n),
    ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) / k ^ (2 * m + 1) |>.num.natAbs

end OeisA357513

namespace OeisA357513Proof

open scoped BigOperators

private lemma zmod_p4_pow_four (p : ℕ) : (p : ZMod (p ^ 4)) ^ 4 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self (p ^ 4)

private lemma factorial_mul_choose_sub (p : ℕ) (hp : 1 ≤ p) :
    ∀ k : ℕ, k ≤ p - 1 →
      ((k.factorial : ℤ) * ((p - 1).choose k : ℤ)) =
        ∏ j ∈ Finset.Icc 1 k, ((p : ℤ) - (j : ℤ))
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k ≤ p - 1 := by omega
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    rw [← factorial_mul_choose_sub p hp k hk']
    have hch : (k + 1) * (p - 1).choose (k + 1) = (p - 1 - k) * (p - 1).choose k := by
      have := Nat.choose_succ_right_eq (p - 1) k
      linarith
    have hchZ : ((k : ℤ) + 1) * ((p - 1).choose (k + 1) : ℤ) =
        ((p : ℤ) - ((k : ℤ) + 1)) * ((p - 1).choose k : ℤ) := by
      have h1 := congrArg (Nat.cast (R := ℤ)) hch
      have hsub : ((p - 1 - k : ℕ) : ℤ) = (p : ℤ) - ((k : ℤ) + 1) := by omega
      push_cast at h1
      rw [hsub] at h1
      exact h1
    rw [Nat.factorial_succ]
    push_cast
    linear_combination (k.factorial : ℤ) * hchZ

private lemma factorial_add_eq (p : ℕ) (hp : 1 ≤ p) :
    ∀ k : ℕ, 1 ≤ k →
      ((p - 1 + k).factorial : ℤ) =
        ((p - 1).factorial : ℤ) * ((p : ℤ) * ∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) + (j : ℤ)))
  | 0, hk => by omega
  | 1, _ => by
    have h1 : p - 1 + 1 = p := by omega
    rw [h1]
    have hfac : p.factorial = p * (p - 1).factorial := by
      cases p with
      | zero => omega
      | succ q => simp [Nat.factorial_succ]
    simp [hfac, mul_comm]
  | k + 2, _ => by
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsub2 : k + 2 - 1 = k + 1 := rfl
    rw [hsub2, hIcc, Finset.prod_insert (by simp)]
    have ih := factorial_add_eq p hp (k + 1) (by omega)
    have hsub1 : k + 1 - 1 = k := rfl
    rw [hsub1] at ih
    have hstep : p - 1 + (k + 2) = (p - 1 + (k + 1)) + 1 := by omega
    rw [hstep, Nat.factorial_succ]
    push_cast
    rw [ih]
    have heq : ((p - 1 : ℕ) : ℤ) + ((k : ℤ) + 1) + 1 = (p : ℤ) + ((k : ℤ) + 1) := by omega
    rw [heq]
    ring

private lemma factorial_mul_choose_add (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk : 1 ≤ k) :
    ((k.factorial : ℤ) * ((p - 1 + k).choose k : ℤ)) =
      (p : ℤ) * ∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) + (j : ℤ)) := by
  have hcm := Nat.choose_mul_factorial_mul_factorial (show k ≤ p - 1 + k by omega)
  have hsub : p - 1 + k - k = p - 1 := by omega
  rw [hsub] at hcm
  have hcmZ : ((p - 1).factorial : ℤ) * ((k.factorial : ℤ) * ((p - 1 + k).choose k : ℤ)) =
      ((p - 1 + k).factorial : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hcm
    push_cast at h
    linear_combination h
  rw [factorial_add_eq p hp k hk] at hcmZ
  have hne : ((p - 1).factorial : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))
  exact mul_left_cancel₀ hne hcmZ

private lemma binom_prod_identity (p k : ℕ) (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    ((k.factorial : ℤ) ^ 2) * ((p - 1).choose k : ℤ) * ((p - 1 + k).choose k : ℤ) =
      (p : ℤ) * ((p : ℤ) - (k : ℤ)) *
        ∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) ^ 2 - (j : ℤ) ^ 2) := by
  have h1 := factorial_mul_choose_sub p hp k hkp
  have h2 := factorial_mul_choose_add p hp k hk1
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)] at h1
  calc ((k.factorial : ℤ) ^ 2) * ((p - 1).choose k : ℤ) * ((p - 1 + k).choose k : ℤ)
      = ((k.factorial : ℤ) * ((p - 1).choose k : ℤ)) *
          ((k.factorial : ℤ) * ((p - 1 + k).choose k : ℤ)) := by ring
    _ = (((p : ℤ) - (k : ℤ)) * ∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) - (j : ℤ))) *
          ((p : ℤ) * ∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) + (j : ℤ))) := by rw [h1, h2]
    _ = (p : ℤ) * ((p : ℤ) - (k : ℤ)) *
          ((∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) - (j : ℤ))) *
            (∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) + (j : ℤ)))) := by ring
    _ = (p : ℤ) * ((p : ℤ) - (k : ℤ)) *
          ∏ j ∈ Finset.Icc 1 (k - 1), ((p : ℤ) ^ 2 - (j : ℤ) ^ 2) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        ring

private lemma p2_mul_prod_sub_sq {R : Type*} [CommRing R] {P : R} (hP4 : P ^ 4 = 0)
    (s : Finset ℕ) :
    P ^ 2 * (∏ j ∈ s, (P ^ 2 - (j : R) ^ 2)) = P ^ 2 * (∏ j ∈ s, (-(j : R) ^ 2)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hstep : P ^ 2 * ((P ^ 2 - (a : R) ^ 2) * ∏ j ∈ s, (P ^ 2 - (j : R) ^ 2)) =
        P ^ 4 * (∏ j ∈ s, (P ^ 2 - (j : R) ^ 2)) -
          (a : R) ^ 2 * (P ^ 2 * ∏ j ∈ s, (P ^ 2 - (j : R) ^ 2)) := by ring
    rw [hstep, hP4, zero_mul, zero_sub, ih]
    ring

private lemma prod_Icc_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, j = n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma isUnit_zmod_of_coprime {n a : ℕ} (h : Nat.Coprime a n) :
    IsUnit (a : ZMod n) :=
  (ZMod.isUnit_iff_coprime a n).mpr h

private lemma coprime_nat_prime_pow {p k e : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    Nat.Coprime k (p ^ e) := by
  apply Nat.Coprime.pow_right
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hkp)).symm

private lemma coprime_factorial_prime_pow {p e : ℕ} (hp : p.Prime) :
    ∀ {k : ℕ}, k < p → Nat.Coprime k.factorial (p ^ e)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Nat.factorial_succ]
    exact (coprime_nat_prime_pow hp (by omega) hk).mul_left
      (coprime_factorial_prime_pow hp (by omega))

private lemma zmod_p4_term_identity {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) =
      (p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4))⁻¹) ^ 2 -
        2 * (p : ZMod (p ^ 4)) ^ 3 * ((k : ZMod (p ^ 4))⁻¹) ^ 3 := by
  set P : ZMod (p ^ 4) := (p : ZMod (p ^ 4))
  have hP4 : P ^ 4 = 0 := zmod_p4_pow_four p
  have hp1 : 1 ≤ p := hp.one_le
  have hkp_lt : k < p := by omega
  have hidZ := binom_prod_identity p k hp1 hk1 hkp
  have hidR : ((k.factorial : ZMod (p ^ 4)) ^ 2) * ((p - 1).choose k : ZMod (p ^ 4)) *
      ((p - 1 + k).choose k : ZMod (p ^ 4)) =
      P * (P - (k : ZMod (p ^ 4))) *
        ∏ j ∈ Finset.Icc 1 (k - 1), (P ^ 2 - (j : ZMod (p ^ 4)) ^ 2) := by
    have h := congrArg (Int.cast (R := ZMod (p ^ 4))) hidZ
    simpa [P] using h
  have hsq : ((k.factorial : ZMod (p ^ 4)) ^ 4) *
      (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) =
      (P - (k : ZMod (p ^ 4))) ^ 2 *
        (P ^ 2 * (∏ j ∈ Finset.Icc 1 (k - 1), (P ^ 2 - (j : ZMod (p ^ 4)) ^ 2)) ^ 2) := by
    have h := congrArg (fun x => x ^ 2) hidR
    ring_nf at h ⊢
    exact h
  have hprod_sq :
      P ^ 2 * (∏ j ∈ Finset.Icc 1 (k - 1), (P ^ 2 - (j : ZMod (p ^ 4)) ^ 2)) ^ 2 =
      P ^ 2 * ((k - 1).factorial : ZMod (p ^ 4)) ^ 4 := by
    set S1 := ∏ j ∈ Finset.Icc 1 (k - 1), (P ^ 2 - (j : ZMod (p ^ 4)) ^ 2)
    set S2 := ∏ j ∈ Finset.Icc 1 (k - 1), (-(j : ZMod (p ^ 4)) ^ 2)
    have hp1' : P ^ 2 * S1 = P ^ 2 * S2 := p2_mul_prod_sub_sq hP4 (Finset.Icc 1 (k - 1))
    have hp2' : P ^ 2 * (S1 ^ 2) = P ^ 2 * (S2 ^ 2) := by
      calc P ^ 2 * S1 ^ 2 = (P ^ 2 * S1) * S1 := by ring
        _ = (P ^ 2 * S2) * S1 := by rw [hp1']
        _ = S2 * (P ^ 2 * S1) := by ring
        _ = S2 * (P ^ 2 * S2) := by rw [hp1']
        _ = P ^ 2 * S2 ^ 2 := by ring
    have hS2 : S2 ^ 2 = ((k - 1).factorial : ZMod (p ^ 4)) ^ 4 := by
      have h1 : S2 ^ 2 = ∏ j ∈ Finset.Icc 1 (k - 1), ((j : ZMod (p ^ 4)) ^ 4) := by
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro j _
        ring
      rw [h1, Finset.prod_pow]
      have hfac : (∏ j ∈ Finset.Icc 1 (k - 1), (j : ZMod (p ^ 4))) =
          ((k - 1).factorial : ZMod (p ^ 4)) := by
        rw [← prod_Icc_eq_factorial (k - 1), Nat.cast_prod]
      rw [hfac]
    rw [hp2', hS2]
  rw [hprod_sq] at hsq
  have hfac_split : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hfac4 : (k.factorial : ZMod (p ^ 4)) ^ 4 =
      ((k - 1).factorial : ZMod (p ^ 4)) ^ 4 * (k : ZMod (p ^ 4)) ^ 4 := by
    rw [hfac_split, Nat.cast_mul]; ring
  have hu_fac : IsUnit (((k - 1).factorial : ZMod (p ^ 4)) ^ 4) := by
    have hc : Nat.Coprime ((k - 1).factorial ^ 4) (p ^ 4) :=
      (coprime_factorial_prime_pow hp (by omega : k - 1 < p)).pow_left 4
    simpa [Nat.cast_pow] using isUnit_zmod_of_coprime hc
  have hcancel : (k : ZMod (p ^ 4)) ^ 4 *
      (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) =
      (P - (k : ZMod (p ^ 4))) ^ 2 * P ^ 2 := by
    apply hu_fac.mul_left_cancel
    calc ((k - 1).factorial : ZMod (p ^ 4)) ^ 4 *
            ((k : ZMod (p ^ 4)) ^ 4 *
              (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2))
        = (k.factorial : ZMod (p ^ 4)) ^ 4 *
            (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) := by
            rw [hfac4]; ring
      _ = (P - (k : ZMod (p ^ 4))) ^ 2 * (P ^ 2 * ((k - 1).factorial : ZMod (p ^ 4)) ^ 4) := hsq
      _ = ((k - 1).factorial : ZMod (p ^ 4)) ^ 4 * ((P - (k : ZMod (p ^ 4))) ^ 2 * P ^ 2) := by ring
  have hrhs : (P - (k : ZMod (p ^ 4))) ^ 2 * P ^ 2 =
      P ^ 2 * (k : ZMod (p ^ 4)) ^ 2 - 2 * P ^ 3 * (k : ZMod (p ^ 4)) := by
    have : (P - (k : ZMod (p ^ 4))) ^ 2 * P ^ 2 =
        P ^ 4 + P ^ 2 * (k : ZMod (p ^ 4)) ^ 2 - 2 * P ^ 3 * (k : ZMod (p ^ 4)) := by ring
    rw [this, hP4, zero_add]
  rw [hrhs] at hcancel
  have huk : IsUnit (k : ZMod (p ^ 4)) :=
    isUnit_zmod_of_coprime (coprime_nat_prime_pow hp hk1 hkp_lt)
  have hkinv : (k : ZMod (p ^ 4)) * (k : ZMod (p ^ 4))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (k : ZMod (p ^ 4)) huk
  have hkinv_l : (k : ZMod (p ^ 4))⁻¹ * (k : ZMod (p ^ 4)) = 1 := by
    rw [mul_comm, hkinv]
  set u := (k : ZMod (p ^ 4))⁻¹
  have hmul := congrArg (fun x => u ^ 4 * x) hcancel
  have hlhs : u ^ 4 * ((k : ZMod (p ^ 4)) ^ 4 *
      (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2)) =
      (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) := by
    have : u ^ 4 * (k : ZMod (p ^ 4)) ^ 4 = (u * (k : ZMod (p ^ 4))) ^ 4 := by ring
    rw [← mul_assoc, this, hkinv_l, one_pow, one_mul]
  have hrhs2 : u ^ 4 * (P ^ 2 * (k : ZMod (p ^ 4)) ^ 2 - 2 * P ^ 3 * (k : ZMod (p ^ 4))) =
      P ^ 2 * u ^ 2 - 2 * P ^ 3 * u ^ 3 := by
    calc u ^ 4 * (P ^ 2 * (k : ZMod (p ^ 4)) ^ 2 - 2 * P ^ 3 * (k : ZMod (p ^ 4)))
        = P ^ 2 * u ^ 2 * (u * (k : ZMod (p ^ 4))) ^ 2 -
            2 * P ^ 3 * u ^ 3 * (u * (k : ZMod (p ^ 4))) := by ring
      _ = P ^ 2 * u ^ 2 - 2 * P ^ 3 * u ^ 3 := by rw [hkinv_l]; ring
  rw [hlhs, hrhs2] at hmul
  exact hmul

/-- In `ZMod p` (prime `p`), `∑_{k=1}^{p-1} (k⁻¹)^s = 0` whenever `0 < s < p - 1`. -/
private lemma sum_inv_pow_eq_zero_zmod_prime {p s : ℕ} (hp : p.Prime)
    (hs0 : 0 < s) (hsp : s < p - 1) :
    ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ s = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  have hgs_ne : g ^ s ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ s := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd hs0 hdvd
    omega
  have hgs_val_ne : (g : ZMod p) ^ s ≠ 1 := by
    intro h
    apply hgs_ne
    apply Units.ext
    simpa using h
  set S : ZMod p := ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ s
  have hshift : (g : ZMod p) ^ s * S = S := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
    intro x
    change (g : ZMod p) ^ s * (x : ZMod p) ^ s = ((g * x : (ZMod p)ˣ) : ZMod p) ^ s
    rw [Units.val_mul, mul_pow]
  have hS0 : S = 0 := by
    have hmul0 : ((g : ZMod p) ^ s - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    rcases mul_eq_zero.mp hmul0 with h | h
    · exfalso; exact hgs_val_ne (sub_eq_zero.mp h)
    · exact h
  have hSinv : ∑ x : (ZMod p)ˣ, ((x : ZMod p)⁻¹) ^ s = 0 := by
    have heq : (∑ x : (ZMod p)ˣ, ((x : ZMod p)⁻¹) ^ s) = S := by
      refine Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) _ _ ?_
      intro x
      change ((x : ZMod p)⁻¹) ^ s = ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s
      rw [Units.val_inv_eq_inv_val]
    rw [heq, hS0]
  rw [← hSinv]
  symm
  refine Finset.sum_nbij (fun x : (ZMod p)ˣ => (x : ZMod p).val) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_Icc]
    have hpos : 0 < (x : ZMod p).val := by
      have hne : (x : ZMod p) ≠ 0 := x.ne_zero
      have hval_ne : (x : ZMod p).val ≠ 0 := by
        intro h0
        apply hne
        rw [← ZMod.natCast_zmod_val (x : ZMod p), h0, Nat.cast_zero]
      omega
    have hlt : (x : ZMod p).val < p := ZMod.val_lt (x : ZMod p)
    omega
  · intro x _ y _ hxy
    dsimp only at hxy
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (x : ZMod p), ← ZMod.natCast_zmod_val (y : ZMod p), hxy]
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    have hk_ne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    refine ⟨Units.mk0 (k : ZMod p) hk_ne, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    simp only [Units.val_mk0]
    exact ZMod.val_natCast_of_lt (by omega)
  · intro x _
    rw [ZMod.natCast_zmod_val]

/-- Cast homomorphism `ZMod (p^4) →+* ZMod p` preserves inverses of units `k ∈ Icc 1 (p-1)`. -/
private lemma castHom_zmod_inv {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) ((k : ZMod (p ^ 4))⁻¹) =
      (k : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  set f := ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p)
  have huk4 : IsUnit (k : ZMod (p ^ 4)) :=
    isUnit_zmod_of_coprime (coprime_nat_prime_pow hp hk1 (by omega))
  have hmul1 : (k : ZMod (p ^ 4)) * (k : ZMod (p ^ 4))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ huk4
  have hf1 : (k : ZMod p) * f ((k : ZMod (p ^ 4))⁻¹) = 1 := by
    have h := congrArg f hmul1
    simpa [map_mul, map_natCast, map_one] using h
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  calc f ((k : ZMod (p ^ 4))⁻¹)
      = (k : ZMod p)⁻¹ * ((k : ZMod p) * f ((k : ZMod (p ^ 4))⁻¹)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
    _ = (k : ZMod p)⁻¹ := by rw [hf1, mul_one]

/-- If `x : ZMod (p^4)` maps to `0` in `ZMod p`, then `p^3 * x = 0` in `ZMod (p^4)`. -/
private lemma p3_mul_eq_zero_of_castHom_eq_zero {p : ℕ} (hp : p.Prime) {x : ZMod (p ^ 4)}
    (hx : ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 4)) ^ 3 * x = 0 := by
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.ne_zero⟩
  have hval : ((x.val : ℕ) : ZMod p) = 0 := by
    have h1 : ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p) (x.val : ZMod (p ^ 4)) = 0 := by
      rwa [ZMod.natCast_zmod_val]
    simpa [map_natCast] using h1
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  rcases hdvd with ⟨c, hc⟩
  have hx_eq : x = (p : ZMod (p ^ 4)) * (c : ZMod (p ^ 4)) := by
    rw [← ZMod.natCast_zmod_val x, hc, Nat.cast_mul]
  rw [hx_eq, ← mul_assoc, ← pow_succ, zmod_p4_pow_four p, zero_mul]

/-- `p^3 * ∑_{k=1}^{p-1} (k⁻¹)^s = 0` in `ZMod (p^4)` when `0 < s < p - 1`. -/
private lemma p3_mul_sum_inv_pow_eq_zero {p s : ℕ} (hp : p.Prime)
    (hs0 : 0 < s) (hsp : s < p - 1) :
    (p : ZMod (p ^ 4)) ^ 3 * ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 4))⁻¹) ^ s = 0 := by
  apply p3_mul_eq_zero_of_castHom_eq_zero hp
  set f := ZMod.castHom (dvd_pow_self p (by omega : 4 ≠ 0)) (ZMod p)
  rw [map_sum]
  have hcongr : ∑ k ∈ Finset.Icc 1 (p - 1), f (((k : ZMod (p ^ 4))⁻¹) ^ s) =
      ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ s := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [map_pow, castHom_zmod_inv hp hk.1 hk.2]
  rw [hcongr]
  exact sum_inv_pow_eq_zero_zmod_prime hp hs0 hsp

/-- First-order binomial expansion modulo `P^2` inside a `P^2`-scaled expression when `P^4 = 0`. -/
private lemma p2_mul_pert_pow {R : Type*} [CommRing R] {P : R} (hP4 : P ^ 4 = 0) (a b c : R) :
    ∀ t : ℕ, P ^ 2 * (a + P * b + P ^ 2 * c) ^ (t + 1) =
      P ^ 2 * (a ^ (t + 1) + ((t + 1 : ℕ) : R) * a ^ t * (P * b))
  | 0 => by
    have h : P ^ 2 * (a + P * b + P ^ 2 * c) ^ 1 -
        P ^ 2 * (a ^ 1 + ((1 : ℕ) : R) * a ^ 0 * (P * b)) = P ^ 4 * c := by
      push_cast; ring
    rw [hP4, zero_mul] at h
    exact sub_eq_zero.mp h
  | t + 1 => by
    rw [pow_succ (a + P * b + P ^ 2 * c) (t + 1), ← mul_assoc, p2_mul_pert_pow hP4 a b c t]
    have hexp :
        P ^ 2 * (a ^ (t + 1) + ((t + 1 : ℕ) : R) * a ^ t * (P * b)) * (a + P * b + P ^ 2 * c) =
        P ^ 2 * (a ^ (t + 2) + ((t + 2 : ℕ) : R) * a ^ (t + 1) * (P * b)) +
          P ^ 4 * (a ^ (t + 1) * c + ((t + 1 : ℕ) : R) * a ^ t * b ^ 2 +
            ((t + 1 : ℕ) : R) * a ^ t * (P * b * c)) := by
      push_cast; ring
    rw [hexp, hP4, zero_mul, add_zero]

/-- `p^2 * ∑_{k=1}^{p-1} (k⁻¹)^(2m+3) = 0` in `ZMod (p^4)` for prime `p ≥ 2m + 6`. -/
private lemma p2_mul_sum_inv_odd_pow_eq_zero {p m : ℕ} (hp : p.Prime) (hpm : 2 * m + 6 ≤ p) :
    (p : ZMod (p ^ 4)) ^ 2 *
      ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3) = 0 := by
  set P : ZMod (p ^ 4) := (p : ZMod (p ^ 4))
  have hP4 : P ^ 4 = 0 := zmod_p4_pow_four p
  set S_odd : ZMod (p ^ 4) := ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3)
  have hS_rev : S_odd =
      ∑ k ∈ Finset.Icc 1 (p - 1), (((p - k : ℕ) : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3) := by
    refine Finset.sum_nbij (fun k => p - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
      dsimp only at hxy
      omega
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_Icc] at hy
      refine ⟨p - y, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkk : p - (p - k) = k := by omega
      rw [hkk]
  have hpair : ∀ k ∈ Finset.Icc 1 (p - 1),
      P ^ 2 * (((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3) +
        (((p - k : ℕ) : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3)) =
      -((2 * m + 3 : ℕ) : ZMod (p ^ 4)) * (P ^ 3 * ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 4)) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    set uk : ZMod (p ^ 4) := (k : ZMod (p ^ 4))⁻¹
    set vk : ZMod (p ^ 4) := ((p - k : ℕ) : ZMod (p ^ 4))⁻¹
    have huk : IsUnit (k : ZMod (p ^ 4)) :=
      isUnit_zmod_of_coprime (coprime_nat_prime_pow hp hk.1 (by omega))
    have hvk : IsUnit ((p - k : ℕ) : ZMod (p ^ 4)) :=
      isUnit_zmod_of_coprime (coprime_nat_prime_pow hp (by omega) (by omega))
    have hku : (k : ZMod (p ^ 4)) * uk = 1 := ZMod.mul_inv_of_unit _ huk
    have hpkv : ((p - k : ℕ) : ZMod (p ^ 4)) * vk = 1 := ZMod.mul_inv_of_unit _ hvk
    have hpk_sub : ((p - k : ℕ) : ZMod (p ^ 4)) = P - (k : ZMod (p ^ 4)) := by
      have hnat : (p - k) + k = p := by omega
      have hcast := congrArg (Nat.cast (R := ZMod (p ^ 4))) hnat
      push_cast at hcast
      linear_combination hcast
    have hvk_eq : vk = -uk + P * (-uk ^ 2) + P ^ 2 * (uk ^ 2 * vk) := by
      have h1 : (P - (k : ZMod (p ^ 4))) * (-uk - P * uk ^ 2) = 1 - P ^ 2 * uk ^ 2 := by
        calc (P - (k : ZMod (p ^ 4))) * (-uk - P * uk ^ 2)
            = ((k : ZMod (p ^ 4)) * uk) + P * uk * (((k : ZMod (p ^ 4)) * uk) - 1) -
                P ^ 2 * uk ^ 2 := by ring
          _ = 1 - P ^ 2 * uk ^ 2 := by rw [hku]; ring
      have h2 := congrArg (fun x => x * vk) h1
      have h3 : (P - (k : ZMod (p ^ 4))) * (-uk - P * uk ^ 2) * vk = -uk - P * uk ^ 2 := by
        rw [← hpk_sub]
        calc ((p - k : ℕ) : ZMod (p ^ 4)) * (-uk - P * uk ^ 2) * vk
            = (((p - k : ℕ) : ZMod (p ^ 4)) * vk) * (-uk - P * uk ^ 2) := by ring
          _ = -uk - P * uk ^ 2 := by rw [hpkv, one_mul]
      rw [h3] at h2
      linear_combination -h2
    have hpow := p2_mul_pert_pow hP4 (-uk) (-uk ^ 2) (uk ^ 2 * vk) (2 * m + 2)
    rw [← hvk_eq] at hpow
    have hneg_odd : (-uk) ^ (2 * m + 3) = -(uk ^ (2 * m + 3)) := by
      rw [neg_pow, Odd.neg_one_pow ⟨m + 1, by omega⟩, neg_one_mul]
    have hneg_even : (-uk) ^ (2 * m + 2) = uk ^ (2 * m + 2) := by
      rw [neg_pow, Even.neg_one_pow ⟨m + 1, by omega⟩, one_mul]
    rw [hneg_odd, hneg_even] at hpow
    calc P ^ 2 * (uk ^ (2 * m + 3) + vk ^ (2 * m + 3))
        = P ^ 2 * uk ^ (2 * m + 3) + P ^ 2 * vk ^ (2 * m + 3) := by ring
      _ = P ^ 2 * uk ^ (2 * m + 3) +
            P ^ 2 * (-uk ^ (2 * m + 3) +
              ((2 * m + 3 : ℕ) : ZMod (p ^ 4)) * uk ^ (2 * m + 2) * (P * -uk ^ 2)) := by
            rw [hpow]
      _ = -((2 * m + 3 : ℕ) : ZMod (p ^ 4)) * (P ^ 3 * uk ^ (2 * m + 4)) := by ring
  have h2S : (2 : ZMod (p ^ 4)) * (P ^ 2 * S_odd) = 0 := by
    calc (2 : ZMod (p ^ 4)) * (P ^ 2 * S_odd)
        = P ^ 2 * (S_odd + S_odd) := by ring
      _ = P ^ 2 * ((∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3)) +
            (∑ k ∈ Finset.Icc 1 (p - 1), (((p - k : ℕ) : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3))) := by
            conv_lhs => arg 2; arg 2; rw [hS_rev]
      _ = ∑ k ∈ Finset.Icc 1 (p - 1),
            P ^ 2 * (((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3) +
              (((p - k : ℕ) : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ k ∈ Finset.Icc 1 (p - 1),
            -((2 * m + 3 : ℕ) : ZMod (p ^ 4)) * (P ^ 3 * ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 4)) := by
            exact Finset.sum_congr rfl hpair
      _ = -((2 * m + 3 : ℕ) : ZMod (p ^ 4)) *
            (P ^ 3 * ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 4)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = 0 := by
            rw [p3_mul_sum_inv_pow_eq_zero hp (by omega) (by omega), mul_zero]
  have hu2 : IsUnit (2 : ZMod (p ^ 4)) :=
    isUnit_zmod_of_coprime (coprime_nat_prime_pow (k := 2) hp (by omega) (by omega))
  exact hu2.mul_left_cancel (by simpa [mul_zero] using h2S)

/-- The `ZMod (p^4)` sum vanishes for every prime `p ≥ 2m + 6`. -/
private lemma zmod_p4_sum_eq_zero {p m : ℕ} (hp : p.Prime) (hpm : 2 * m + 6 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 1),
      (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) *
        ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 1) = 0 := by
  set P : ZMod (p ^ 4) := (p : ZMod (p ^ 4))
  have hcongr :
      ∑ k ∈ Finset.Icc 1 (p - 1),
        (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) *
          ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 1) =
      ∑ k ∈ Finset.Icc 1 (p - 1),
        (P ^ 2 * ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 3) -
          2 * P ^ 3 * ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 4)) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [zmod_p4_term_identity hp hk.1 hk.2]
    ring
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [p2_mul_sum_inv_odd_pow_eq_zero hp hpm]
  have h2 : 2 * P ^ 3 * ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 4) =
      2 * (P ^ 3 * ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 4)) := by ring
  rw [h2, p3_mul_sum_inv_pow_eq_zero hp (by omega) (by omega)]
  ring

end OeisA357513Proof

/--
Full resolution of `OeisA357513.general_supercongruence`:
For every `m : ℕ`, with `exceptions = Finset.range (2 * m + 6)`, every prime `p ∉ exceptions`
satisfies `OeisA357513.u m (p - 1) = (0 : ZMod (p ^ 4))`.
-/
theorem OeisA357513.general_supercongruence (m : ℕ) :
    ∃ (exceptions : Finset ℕ), ∀ p, p.Prime →
      p ∉ exceptions → OeisA357513.u m (p - 1) = (0 : ZMod (p ^ 4)) := by
  refine ⟨Finset.range (2 * m + 6), ?_⟩
  intro p hp hnot
  have hpm : 2 * m + 6 ≤ p := by
    simp only [Finset.mem_range, not_lt] at hnot
    exact hnot
  set Q : ℚ :=
    ∑ k ∈ Finset.Icc 1 (p - 1),
      (((p - 1).choose k : ℚ) ^ 2 * ((p - 1 + k).choose k : ℚ) ^ 2) / (k : ℚ) ^ (2 * m + 1)
  set D : ℕ := ((p - 1).factorial) ^ (2 * m + 1)
  have hD_coprime : Nat.Coprime D (p ^ 4) :=
    (OeisA357513Proof.coprime_factorial_prime_pow hp (by omega : p - 1 < p)).pow_left (2 * m + 1)
  have hkdvd : ∀ k ∈ Finset.Icc 1 (p - 1), k ^ (2 * m + 1) ∣ D := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    exact pow_dvd_pow_of_dvd (Nat.dvd_factorial hk.1 hk.2) (2 * m + 1)
  set N : ℕ :=
    ∑ k ∈ Finset.Icc 1 (p - 1),
      ((p - 1).choose k) ^ 2 * ((p - 1 + k).choose k) ^ 2 * (D / k ^ (2 * m + 1))
  have hDQ : (D : ℚ) * Q = (N : ℚ) := by
    simp only [Q, N, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : (k : ℚ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hk_ne
    have hdiv_exact : (D / k ^ (2 * m + 1)) * k ^ (2 * m + 1) = D := by
      rw [mul_comm]
      exact Nat.mul_div_cancel' (hkdvd k (Finset.mem_Icc.mpr hk))
    have hdivQ : (D : ℚ) / (k : ℚ) ^ (2 * m + 1) = ((D / k ^ (2 * m + 1) : ℕ) : ℚ) := by
      rw [div_eq_iff hpow_ne]
      exact_mod_cast hdiv_exact.symm
    push_cast
    rw [mul_div_assoc', mul_comm (D : ℚ), mul_div_assoc, hdivQ]
  have hN0 : (N : ZMod (p ^ 4)) = 0 := by
    simp only [N, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
        (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) *
          ((D / k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4)) =
        (D : ZMod (p ^ 4)) *
          ((((p - 1).choose k : ZMod (p ^ 4)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) *
            ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 1)) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hdiv_exact : (k ^ (2 * m + 1)) * (D / k ^ (2 * m + 1)) = D :=
        Nat.mul_div_cancel' (hkdvd k hk)
      have hcast : ((k : ZMod (p ^ 4)) ^ (2 * m + 1)) *
          ((D / k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4)) = (D : ZMod (p ^ 4)) := by
        have h := congrArg (Nat.cast (R := ZMod (p ^ 4))) hdiv_exact
        push_cast at h
        exact h
      have huk : IsUnit (k : ZMod (p ^ 4)) :=
        OeisA357513Proof.isUnit_zmod_of_coprime
          (OeisA357513Proof.coprime_nat_prime_pow hp hk'.1 (by omega))
      have hkinv : (k : ZMod (p ^ 4))⁻¹ * (k : ZMod (p ^ 4)) = 1 := by
        rw [mul_comm]; exact ZMod.mul_inv_of_unit _ huk
      have hdiv_zmod : ((D / k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4)) =
          (D : ZMod (p ^ 4)) * ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 1) := by
        calc ((D / k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4))
            = (((k : ZMod (p ^ 4))⁻¹ * (k : ZMod (p ^ 4))) ^ (2 * m + 1)) *
                ((D / k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4)) := by rw [hkinv, one_pow, one_mul]
          _ = ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 1) *
                (((k : ZMod (p ^ 4)) ^ (2 * m + 1)) *
                  ((D / k ^ (2 * m + 1) : ℕ) : ZMod (p ^ 4))) := by rw [mul_pow, mul_assoc]
          _ = (D : ZMod (p ^ 4)) * ((k : ZMod (p ^ 4))⁻¹) ^ (2 * m + 1) := by
                rw [hcast, mul_comm]
      rw [hdiv_zmod]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      OeisA357513Proof.zmod_p4_sum_eq_zero hp hpm, mul_zero]
  have hp4_dvd_N : p ^ 4 ∣ N := (ZMod.natCast_eq_zero_iff N (p ^ 4)).mp hN0
  have hQ_num_den : (Q.num : ℚ) = Q * (Q.den : ℚ) := by
    have hden_ne : (Q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Q.den_nz
    conv_rhs => arg 1; rw [← Rat.num_div_den Q]
    rw [div_mul_cancel₀ _ hden_ne]
  have hint : (D : ℤ) * Q.num = (N : ℤ) * (Q.den : ℤ) := by
    have hq : (((D : ℤ) * Q.num : ℤ) : ℚ) = (((N : ℤ) * (Q.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      rw [hQ_num_den, ← mul_assoc, hDQ]
    exact Int.cast_injective hq
  have hp4_dvd_mul : (p ^ 4 : ℕ) ∣ D * Q.num.natAbs := by
    have hnat : D * Q.num.natAbs = N * Q.den := by
      have habs := congrArg Int.natAbs hint
      simpa [Int.natAbs_mul] using habs
    rw [hnat]
    exact dvd_mul_of_dvd_left hp4_dvd_N Q.den
  have hp4_dvd_u : p ^ 4 ∣ Q.num.natAbs :=
    hD_coprime.symm.dvd_of_dvd_mul_left hp4_dvd_mul
  exact (ZMod.natCast_eq_zero_iff Q.num.natAbs (p ^ 4)).mpr hp4_dvd_u

#print axioms OeisA357513.general_supercongruence
