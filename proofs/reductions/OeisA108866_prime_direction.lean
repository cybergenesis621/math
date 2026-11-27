module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Kernel-Verified Proof of the Prime Direction (`←`) of `OeisA108866.conjecture`

Inlined byte-exact definition from `FormalConjectures/OEIS/108866.lean`:
- `OeisA108866.ratExpression`

Main kernel-verified theorem (partial structural direction):
- `prime_implies_num_mod_sq`: For every prime `p > 3`,
  `(OeisA108866.ratExpression p).num ≡ 0 [ZMOD (p ^ 2 : ℤ)]`.

Proof outline (100% elementary):
1. Exact rational hockey-stick identity for every `n ≥ 1`:
   `ratExpression n = (∑ k ∈ Ico 1 n, 1 / k) + n * (∑ j ∈ Ico 1 n, C(n - 1, j - 1) / j^2)`.
2. For prime `p > 3`, clear denominators by `M = ((p - 1)!)^2` (coprime to `p`):
   - First sum `2 * H_{p-1} = p * ∑_{k=1}^{p-1} 1 / (k * (p - k))`, and in `ZMod p` this sum
     equals `- ∑_{x ≠ 0} x^{-2} = 0` (Wolstenholme's theorem, proved directly via scaling by `2`
     since `4 - 1 = 3 ≠ 0` in `ZMod p`).
   - Second sum: `C(p - 1, j - 1) ≡ (-1)^(j - 1) (mod p)` via Pascal's rule, and pairing `j` with
     `p - j` cancels `∑_{j=1}^{p-1} (-1)^(j - 1) / j^2 = 0` in `ZMod p` since `p` is odd.
3. Combine in `ℤ` and cancel `Nat.Coprime (2 * ((p - 1)!)^2) (p^2)`.
-/

@[expose] public section

namespace OeisA108866

/--
The rational number inside the numerator function in the conjecture.
$$ -\frac{2}{n} + \sum_{k=1}^n \frac{2^k}{k} $$
-/
noncomputable def ratExpression (n : ℕ) : ℚ :=
  if n > 0 then
    (-2 : ℚ) / (n : ℚ) + ∑ i ∈ (Finset.range n), (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ)
  else
    0

end OeisA108866

namespace OeisA108866Prime

open OeisA108866

/-! ### Part 1: Exact rational hockey-stick identity -/

private lemma hockey_stick_nat (j m : ℕ) :
    ∑ k ∈ Finset.Ico j m, Nat.choose k j = Nat.choose m (j + 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    by_cases hjr : j ≤ r
    · rw [Finset.sum_Ico_succ_top hjr, ih, add_comm, ← Nat.choose_succ_succ]
    · have h1 : Finset.Ico j (r + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [h1, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

private lemma add_one_mul_choose (k j : ℕ) :
    (k + 1) * Nat.choose k j = Nat.choose (k + 1) (j + 1) * (j + 1) := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ m =>
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 2)]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ m =>
      have h1 := ih (m + 1)
      have h2 := ih m
      have h3 : (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) :=
        Nat.choose_succ_succ n m
      have h4 : (n + 1 + 1).choose (m + 1 + 1) =
          (n + 1).choose (m + 1) + (n + 1).choose (m + 1 + 1) :=
        Nat.choose_succ_succ (n + 1) (m + 1)
      nlinarith

private lemma choose_div_eq_rat {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    (Nat.choose k j : ℚ) / (k : ℚ) = (Nat.choose (k - 1) (j - 1) : ℚ) / (j : ℚ) := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [div_eq_div_iff hk0 hj0]
  have hnat : Nat.choose k j * j = Nat.choose (k - 1) (j - 1) * k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simpa [mul_comm] using (add_one_mul_choose k' j').symm
  exact_mod_cast hnat

private lemma two_pow_sub_one_eq_sum_choose (k : ℕ) :
    (2 : ℚ) ^ k - 1 = ∑ j ∈ Finset.Ico 1 (k + 1), (Nat.choose k j : ℚ) := by
  have hbin : (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ)) = (2 : ℚ) ^ k := by
    have hnat : ∑ j ∈ Finset.range (k + 1), Nat.choose k j = 2 ^ k := Nat.sum_range_choose k
    exact_mod_cast hnat
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hbin
  simp only [Nat.choose_zero_right, Nat.cast_one] at hbin
  linarith

private lemma ratExpression_eq_harmonic_add_binom {n : ℕ} (hn : 1 ≤ n) :
    ratExpression n =
      (∑ k ∈ Finset.Ico 1 n, (1 : ℚ) / (k : ℚ)) +
        (n : ℚ) * ∑ j ∈ Finset.Ico 1 n, (Nat.choose (n - 1) (j - 1) : ℚ) / ((j : ℚ) ^ 2) := by
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  -- Step 1: rewrite ratExpression n splitting out the top term k = n
  have hre : ratExpression n =
      ((2 : ℚ) ^ n - 2) / (n : ℚ) + ∑ k ∈ Finset.Ico 1 n, (2 : ℚ) ^ k / (k : ℚ) := by
    rw [ratExpression, if_pos hn_pos]
    have hrange : ∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / ((i + 1) : ℚ) =
        ∑ k ∈ Finset.Ico 1 (n + 1), (2 : ℚ) ^ k / (k : ℚ) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro i _ j _ hij; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; push_cast; rfl
    rw [hrange, Finset.sum_Ico_succ_top hn]
    ring
  -- Step 2: expand (2^n - 2)/n = ∑_{j=1}^{n-1} C(n-1, j-1) / j
  have htop : ((2 : ℚ) ^ n - 2) / (n : ℚ) =
      ∑ j ∈ Finset.Ico 1 n, (Nat.choose (n - 1) (j - 1) : ℚ) / (j : ℚ) := by
    have h2n := two_pow_sub_one_eq_sum_choose n
    rw [Finset.sum_Ico_succ_top hn, Nat.choose_self, Nat.cast_one] at h2n
    have hnum : (2 : ℚ) ^ n - 2 = ∑ j ∈ Finset.Ico 1 n, (Nat.choose n j : ℚ) := by linarith
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_pos : 0 < j := (Finset.mem_Ico.mp hj).1
    exact choose_div_eq_rat hn_pos hj_pos
  -- Step 3: expand ∑_{k=1}^{n-1} 2^k/k = H_{n-1} + ∑_{j=1}^{n-1} C(n-1, j) / j
  have hbody : ∑ k ∈ Finset.Ico 1 n, (2 : ℚ) ^ k / (k : ℚ) =
      (∑ k ∈ Finset.Ico 1 n, (1 : ℚ) / (k : ℚ)) +
        ∑ j ∈ Finset.Ico 1 n, (Nat.choose (n - 1) j : ℚ) / (j : ℚ) := by
    have hsplit_k : ∑ k ∈ Finset.Ico 1 n, (2 : ℚ) ^ k / (k : ℚ) =
        (∑ k ∈ Finset.Ico 1 n, (1 : ℚ) / (k : ℚ)) +
          ∑ k ∈ Finset.Ico 1 n, ((2 : ℚ) ^ k - 1) / (k : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsplit_k]
    congr 1
    have hdouble : ∑ k ∈ Finset.Ico 1 n, ((2 : ℚ) ^ k - 1) / (k : ℚ) =
        ∑ k ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 (k + 1), (Nat.choose (k - 1) (j - 1) : ℚ) / (j : ℚ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_pos : 0 < k := (Finset.mem_Ico.mp hk).1
      rw [two_pow_sub_one_eq_sum_choose k, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact choose_div_eq_rat hk_pos (Finset.mem_Ico.mp hj).1
    rw [hdouble]
    -- Swap summation over 1 ≤ j ≤ k < n using Finset.sum_comm on indicator
    have hswap :
        (∑ k ∈ Finset.Ico 1 n, ∑ j ∈ Finset.Ico 1 (k + 1), (Nat.choose (k - 1) (j - 1) : ℚ) / (j : ℚ)) =
        ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico j n, (Nat.choose (k - 1) (j - 1) : ℚ) / (j : ℚ) := by
      have h1 : ∀ k ∈ Finset.Ico 1 n,
          ∑ j ∈ Finset.Ico 1 (k + 1), (Nat.choose (k - 1) (j - 1) : ℚ) / (j : ℚ) =
          ∑ j ∈ Finset.Ico 1 n, if j ≤ k then (Nat.choose (k - 1) (j - 1) : ℚ) / (j : ℚ) else 0 := by
        intro k hk
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_Ico, Finset.mem_filter]
        have hklt : k < n := (Finset.mem_Ico.mp hk).2
        omega
      have h2 : ∀ j ∈ Finset.Ico 1 n,
          ∑ k ∈ Finset.Ico j n, (Nat.choose (k - 1) (j - 1) : ℚ) / (j : ℚ) =
          ∑ k ∈ Finset.Ico 1 n, if j ≤ k then (Nat.choose (k - 1) (j - 1) : ℚ) / (j : ℚ) else 0 := by
        intro j hj
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k
        simp only [Finset.mem_Ico, Finset.mem_filter]
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun j hj => (h2 j hj).symm]
    rw [hswap]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_div]
    congr 1
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hshift : ∑ k ∈ Finset.Ico j n, (Nat.choose (k - 1) (j - 1) : ℚ) =
        ∑ r ∈ Finset.Ico (j - 1) (n - 1), (Nat.choose r (j - 1) : ℚ) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro r hr; rw [Finset.mem_Ico] at hr
        exact ⟨r + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hshift]
    have hh : (∑ r ∈ Finset.Ico (j - 1) (n - 1), Nat.choose r (j - 1)) = Nat.choose (n - 1) j := by
      simpa [show j - 1 + 1 = j by omega] using hockey_stick_nat (j - 1) (n - 1)
    exact_mod_cast hh
  -- Step 4: combine htop + hbody using Pascal's rule C(n-1, j-1) + C(n-1, j) = C(n, j)
  rw [hre, htop, hbody]
  have hcomb :
      (∑ j ∈ Finset.Ico 1 n, (Nat.choose (n - 1) (j - 1) : ℚ) / (j : ℚ)) +
        (∑ j ∈ Finset.Ico 1 n, (Nat.choose (n - 1) j : ℚ) / (j : ℚ)) =
      (n : ℚ) * ∑ j ∈ Finset.Ico 1 n, (Nat.choose (n - 1) (j - 1) : ℚ) / ((j : ℚ) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_pos : 0 < j := (Finset.mem_Ico.mp hj).1
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast hj_pos.ne'
    have hpascal : (Nat.choose (n - 1) (j - 1) : ℚ) + (Nat.choose (n - 1) j : ℚ) =
        (Nat.choose n j : ℚ) := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact_mod_cast (Nat.choose_succ_succ n' j').symm
    have hch := choose_div_eq_rat hn_pos hj_pos
    have hmul : (Nat.choose n j : ℚ) = (n : ℚ) * (Nat.choose (n - 1) (j - 1) : ℚ) / (j : ℚ) := by
      have := congrArg (· * (n : ℚ)) hch
      field_simp [hn0, hj0] at this ⊢
      linarith
    calc (Nat.choose (n - 1) (j - 1) : ℚ) / (j : ℚ) + (Nat.choose (n - 1) j : ℚ) / (j : ℚ)
        = ((Nat.choose (n - 1) (j - 1) : ℚ) + (Nat.choose (n - 1) j : ℚ)) / (j : ℚ) := by ring
      _ = (Nat.choose n j : ℚ) / (j : ℚ) := by rw [hpascal]
      _ = ((n : ℚ) * (Nat.choose (n - 1) (j - 1) : ℚ) / (j : ℚ)) / (j : ℚ) := by rw [hmul]
      _ = (n : ℚ) * ((Nat.choose (n - 1) (j - 1) : ℚ) / ((j : ℚ) ^ 2)) := by ring
  linarith

/-! ### Part 2: `ZMod p` identities (Wolstenholme + alternating inverse squares) -/

private lemma choose_pred_zmod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((Nat.choose (p - 1) k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hr : r < p := by omega
    have hpascal : Nat.choose (p - 1) r + Nat.choose (p - 1) (r + 1) = Nat.choose p (r + 1) := by
      obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
      rw [hm]; exact (Nat.choose_succ_succ m r).symm
    have hdvd : p ∣ Nat.choose p (r + 1) :=
      Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (by omega) hk
    have hzero : ((Nat.choose p (r + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hcast : ((Nat.choose (p - 1) r : ℕ) : ZMod p) +
        ((Nat.choose (p - 1) (r + 1) : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, hpascal, hzero]
    rw [ih hr] at hcast
    calc ((Nat.choose (p - 1) (r + 1) : ℕ) : ZMod p)
        = -((-1 : ZMod p) ^ r) := eq_neg_of_add_eq_zero_right hcast
      _ = (-1 : ZMod p) ^ (r + 1) := by rw [pow_succ]; ring

private lemma sum_inv_sq_zmod_eq_zero {p : ℕ} (hp3 : 3 < p) [Fact p.Prime] :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  have hp : p.Prime := Fact.out
  -- Rewrite as sum over all x : ZMod p (since 0⁻¹ = 0)
  have hfull : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 =
      ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    have hrange : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ k ∈ Finset.range p, ((k : ZMod p)⁻¹) ^ 2 := by
      rw [← Finset.sum_bij (fun k (hk : k ∈ Finset.range p) => (k : ZMod p))]
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have h1 : a % p = b % p := by
          simpa [ZMod.val_natCast] using congrArg ZMod.val hab
        rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
      · intro x _
        exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
      · intro _ _; rfl
    rw [hrange]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  rw [hfull]
  -- Bijection x ↦ 2 * x on ZMod p scales ∑ x, (x⁻¹)^2 by (2⁻¹)^2 = 1/4
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h3
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ ((2 : ZMod p)⁻¹) (inv_ne_zero h2ne)
  have hscale : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, (((2 : ZMod p)⁻¹ * x)⁻¹) ^ 2 :=
    (Equiv.sum_comp e (fun x : ZMod p => (x⁻¹) ^ 2)).symm
  have h4 : ∑ x : ZMod p, (x⁻¹) ^ 2 = (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    conv_lhs => rw [hscale]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_inv, inv_inv, mul_pow]
    have h2sq : (2 : ZMod p) ^ 2 = 4 := by norm_num
    rw [h2sq]
  have h3mul : (3 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := by
    have h4sub : (4 : ZMod p) - 1 = 3 := by norm_num
    calc (3 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2
        = ((4 : ZMod p) - 1) * ∑ x : ZMod p, (x⁻¹) ^ 2 := by rw [h4sub]
      _ = (4 : ZMod p) * ∑ x : ZMod p, (x⁻¹) ^ 2 - ∑ x : ZMod p, (x⁻¹) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h4.symm
  exact (mul_eq_zero.mp h3mul).resolve_left h3ne

private lemma sum_alt_inv_sq_zmod_eq_zero {p : ℕ} (hp3 : 3 < p) [Fact p.Prime] :
    ∑ j ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ (j - 1) * ((j : ZMod p)⁻¹) ^ 2 = 0 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  set T : ZMod p := ∑ j ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ (j - 1) * ((j : ZMod p)⁻¹) ^ 2
  have hrev : T = ∑ j ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ (p - j - 1) * (((p - j : ℕ) : ZMod p)⁻¹) ^ 2 := by
    dsimp [T]
    refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
    · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨p - b, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjp : j < p := (Finset.mem_Ico.mp hj).2
      have hsub : p - (p - j) = j := by omega
      rw [hsub]
  have hneg : T = -T := by
    conv_lhs => rw [hrev]
    dsimp only [T]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjp : j < p := (Finset.mem_Ico.mp hj).2
    have hcast_sub : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
      rw [Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub]
    have hinv_sq : (((p - j : ℕ) : ZMod p)⁻¹) ^ 2 = ((j : ZMod p)⁻¹) ^ 2 := by
      rw [hcast_sub, inv_neg, neg_sq]
    have hsign : (-1 : ZMod p) ^ (p - j - 1) = -((-1 : ZMod p) ^ (j - 1)) := by
      have hsum_exp : (p - j - 1) + (j - 1) = p - 2 := by omega
      have hodd_p2 : Odd (p - 2) := by
        rcases hp_odd with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      have hmul_neg1 : (-1 : ZMod p) ^ (p - j - 1) * (-1 : ZMod p) ^ (j - 1) = -1 := by
        rw [← pow_add, hsum_exp, hodd_p2.neg_one_pow]
      have hsq1 : (-1 : ZMod p) ^ (j - 1) * (-1 : ZMod p) ^ (j - 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ZMod p) ^ (p - j - 1)
          = (-1 : ZMod p) ^ (p - j - 1) * ((-1 : ZMod p) ^ (j - 1) * (-1 : ZMod p) ^ (j - 1)) := by
            rw [hsq1, mul_one]
        _ = ((-1 : ZMod p) ^ (p - j - 1) * (-1 : ZMod p) ^ (j - 1)) * (-1 : ZMod p) ^ (j - 1) := by
            ring
        _ = -1 * (-1 : ZMod p) ^ (j - 1) := by rw [hmul_neg1]
        _ = -((-1 : ZMod p) ^ (j - 1)) := by ring
    rw [hinv_sq, hsign]
    ring
  have h2T : (2 : ZMod p) * T = 0 := by
    calc (2 : ZMod p) * T = T + T := by ring
      _ = -T + T := congrArg (· + T) hneg
      _ = 0 := neg_add_cancel T
  exact (mul_eq_zero.mp h2T).resolve_left h2ne

/-! ### Part 3: Clearing denominators and proving `(ratExpression p).num ≡ 0 [ZMOD p^2]` -/

/--
**Main Theorem (`[CLASS-B]` Prime Direction of `OeisA108866.conjecture`):**
For every prime `p > 3`, `p^2` divides the numerator of `OeisA108866.ratExpression p`.
-/
theorem prime_implies_num_mod_sq {p : ℕ} (hp3 : p > 3) (hp : p.Prime) :
    (ratExpression p).num ≡ 0 [ZMOD (p ^ 2 : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.modEq_zero_iff_dvd]
  let f := Nat.factorial (p - 1)
  have hf_cop : Nat.Coprime f p :=
    (hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp (by omega))).symm
  have h2_cop : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
  have hM_cop : Nat.Coprime (2 * f ^ 2) (p ^ 2) :=
    ((h2_cop.mul_left (hf_cop.pow_left 2)).pow_right 2)
  let q : ℕ → ℕ := fun k => f / k
  have hkq : ∀ k ∈ Finset.Ico 1 p, k * q k = f := fun k hk => by
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkp : k ≤ p - 1 := by have := (Finset.mem_Ico.mp hk).2; omega
    exact Nat.mul_div_cancel' (Nat.dvd_factorial hk1 hkp)
  have hqk_rat : ∀ k ∈ Finset.Ico 1 p, (q k : ℚ) = (f : ℚ) / (k : ℚ) := fun k hk => by
    have hk0 : (k : ℚ) ≠ 0 := by
      have := (Finset.mem_Ico.mp hk).1
      exact_mod_cast (show k ≠ 0 by omega)
    have hmul : (k : ℚ) * (q k : ℚ) = (f : ℚ) := by exact_mod_cast hkq k hk
    field_simp [hk0]
    linarith
  have hqk_zmod : ∀ k ∈ Finset.Ico 1 p, (q k : ZMod p) = (f : ZMod p) * (k : ZMod p)⁻¹ := fun k hk => by
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    have hkne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hmul : (k : ZMod p) * (q k : ZMod p) = (f : ZMod p) := by
      rw [← Nat.cast_mul, hkq k hk]
    calc (q k : ZMod p)
        = (k : ZMod p)⁻¹ * ((k : ZMod p) * (q k : ZMod p)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
      _ = (k : ZMod p)⁻¹ * (f : ZMod p) := by rw [hmul]
      _ = (f : ZMod p) * (k : ZMod p)⁻¹ := mul_comm _ _
  -- Step 1: 2 * H_{p-1} = p * ∑_{k=1}^{p-1} 1 / (k * (p - k))
  have hharm : (2 : ℚ) * (∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / (k : ℚ)) =
      (p : ℚ) * ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)) := by
    have hrev : ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / (k : ℚ) =
        ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / ((p - k : ℕ) : ℚ) := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨p - b, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro k hk
        have hkp : k < p := (Finset.mem_Ico.mp hk).2
        have hsub : p - (p - k) = k := by omega
        rw [hsub]
    calc (2 : ℚ) * ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / (k : ℚ)
        = (∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / (k : ℚ)) +
            (∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / ((p - k : ℕ) : ℚ)) := by
          conv_rhs => rw [← hrev]
          ring
      _ = ∑ k ∈ Finset.Ico 1 p, ((1 : ℚ) / (k : ℚ) + (1 : ℚ) / ((p - k : ℕ) : ℚ)) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.Ico 1 p, (p : ℚ) * ((1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ))) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkp : k < p := (Finset.mem_Ico.mp hk).2
          have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
          have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - k ≠ 0 by omega)
          have hadd : (k : ℚ) + ((p - k : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast (show k + (p - k) = p by omega)
          field_simp [hk0, hpk0]
          linarith
      _ = (p : ℚ) * ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)) :=
          (Finset.mul_sum _ _ _).symm
  -- Step 2: define integer sums A1 and A2
  let A1 : ℕ := ∑ k ∈ Finset.Ico 1 p, q k * q (p - k)
  let A2 : ℕ := ∑ j ∈ Finset.Ico 1 p, Nat.choose (p - 1) (j - 1) * (q j) ^ 2
  have hclear : ((2 * f ^ 2 : ℕ) : ℚ) * ratExpression p = ((p * (A1 + 2 * A2) : ℕ) : ℚ) := by
    rw [ratExpression_eq_harmonic_add_binom (by omega)]
    have h1 : (f : ℚ) ^ 2 * ((2 : ℚ) * ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / (k : ℚ)) =
        (p : ℚ) * (A1 : ℚ) := by
      rw [hharm]
      have hsum1 : (f : ℚ) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)) =
          (A1 : ℚ) := by
        dsimp [A1]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hpk_mem : p - k ∈ Finset.Ico 1 p := by
          rw [Finset.mem_Ico] at hk ⊢; omega
        rw [hqk_rat k hk, hqk_rat (p - k) hpk_mem]
        ring
      calc (f : ℚ) ^ 2 * ((p : ℚ) * ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)))
          = (p : ℚ) * ((f : ℚ) ^ 2 * ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ))) := by
            ring
        _ = (p : ℚ) * (A1 : ℚ) := by rw [hsum1]
    have h2 : (f : ℚ) ^ 2 * ∑ j ∈ Finset.Ico 1 p, (Nat.choose (p - 1) (j - 1) : ℚ) / ((j : ℚ) ^ 2) =
        (A2 : ℚ) := by
      dsimp [A2]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hqk_rat j hj]
      ring
    push_cast
    calc (2 : ℚ) * (f : ℚ) ^ 2 *
          ((∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / (k : ℚ)) +
            (p : ℚ) * ∑ j ∈ Finset.Ico 1 p, (Nat.choose (p - 1) (j - 1) : ℚ) / ((j : ℚ) ^ 2))
        = (f : ℚ) ^ 2 * ((2 : ℚ) * ∑ k ∈ Finset.Ico 1 p, (1 : ℚ) / (k : ℚ)) +
            (2 : ℚ) * (p : ℚ) * ((f : ℚ) ^ 2 * ∑ j ∈ Finset.Ico 1 p,
              (Nat.choose (p - 1) (j - 1) : ℚ) / ((j : ℚ) ^ 2)) := by ring
      _ = (p : ℚ) * (A1 : ℚ) + (2 : ℚ) * (p : ℚ) * (A2 : ℚ) := by rw [h1, h2]
      _ = (p : ℚ) * ((A1 : ℚ) + 2 * (A2 : ℚ)) := by ring
  -- Step 3: show p ∣ A1 and p ∣ A2 via ZMod p
  have hp_dvd_A1 : p ∣ A1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    dsimp [A1]
    push_cast
    have hterm : ∑ k ∈ Finset.Ico 1 p, (q k : ZMod p) * (q (p - k) : ZMod p) =
        -((f : ZMod p) ^ 2) * ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpk_mem : p - k ∈ Finset.Ico 1 p := by
        rw [Finset.mem_Ico] at hk ⊢; omega
      have hkp : k ≤ p := by have := (Finset.mem_Ico.mp hk).2; omega
      have hcast_sub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub hkp, ZMod.natCast_self, zero_sub]
      rw [hqk_zmod k hk, hqk_zmod (p - k) hpk_mem, hcast_sub, inv_neg]
      ring
    rw [hterm, sum_inv_sq_zmod_eq_zero hp3, mul_zero]
  have hp_dvd_A2 : p ∣ A2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    dsimp [A2]
    push_cast
    have hterm : ∑ j ∈ Finset.Ico 1 p, ((Nat.choose (p - 1) (j - 1) : ℕ) : ZMod p) * (q j : ZMod p) ^ 2 =
        (f : ZMod p) ^ 2 * ∑ j ∈ Finset.Ico 1 p, (-1 : ZMod p) ^ (j - 1) * ((j : ZMod p)⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjp : j - 1 < p := by have := (Finset.mem_Ico.mp hj).2; omega
      rw [choose_pred_zmod hjp, hqk_zmod j hj]
      ring
    rw [hterm, sum_alt_inv_sq_zmod_eq_zero hp3, mul_zero]
  -- Step 4: conclude p^2 ∣ (ratExpression p).num
  have hp2_dvd_rhs : (p ^ 2 : ℤ) ∣ ((p * (A1 + 2 * A2) : ℕ) : ℤ) := by
    rcases hp_dvd_A1 with ⟨u, hu⟩
    rcases hp_dvd_A2 with ⟨v, hv⟩
    refine ⟨(u + 2 * v : ℕ), ?_⟩
    have hnat : p * (A1 + 2 * A2) = p ^ 2 * (u + 2 * v) := by
      rw [hu, hv]; ring
    exact_mod_cast hnat
  have hrat_eq : (((2 * f ^ 2 : ℕ) : ℤ) * (ratExpression p).num : ℚ) =
      (((p * (A1 + 2 * A2) : ℕ) : ℤ) * ((ratExpression p).den : ℤ) : ℚ) := by
    have hden0 : ((ratExpression p).den : ℚ) ≠ 0 := by exact_mod_cast (ratExpression p).den_nz
    have hnum_div : ((ratExpression p).num : ℚ) / ((ratExpression p).den : ℚ) = ratExpression p :=
      Rat.num_div_den (ratExpression p)
    have hmul := congrArg (· * ((ratExpression p).den : ℚ)) hclear
    push_cast at hmul ⊢
    rw [← hnum_div] at hmul
    field_simp [hden0] at hmul
    linarith
  have hint_eq : ((2 * f ^ 2 : ℕ) : ℤ) * (ratExpression p).num =
      ((p * (A1 + 2 * A2) : ℕ) : ℤ) * ((ratExpression p).den : ℤ) := by
    exact_mod_cast hrat_eq
  have hp2_dvd_mul : (p ^ 2 : ℤ) ∣ ((2 * f ^ 2 : ℕ) : ℤ) * (ratExpression p).num := by
    rw [hint_eq]
    exact dvd_mul_of_dvd_left hp2_dvd_rhs _
  have hp2_dvd_nat : p ^ 2 ∣ (2 * f ^ 2) * (ratExpression p).num.natAbs := by
    have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (((2 * f ^ 2 : ℕ) * (ratExpression p).num.natAbs : ℕ) : ℤ) := by
      have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (((2 * f ^ 2 : ℕ) : ℤ) * (ratExpression p).num).natAbs := by
        exact_mod_cast Int.ofNat_dvd_left.mp (by simpa using hp2_dvd_mul)
      simpa [Int.natAbs_mul] using h2
    exact Int.ofNat_dvd.mp h1
  have hp2_dvd_abs : p ^ 2 ∣ (ratExpression p).num.natAbs :=
    hM_cop.symm.dvd_of_dvd_mul_left hp2_dvd_nat
  simpa using Int.ofNat_dvd_left.mpr hp2_dvd_abs

end OeisA108866Prime

#print axioms OeisA108866Prime.prime_implies_num_mod_sq
