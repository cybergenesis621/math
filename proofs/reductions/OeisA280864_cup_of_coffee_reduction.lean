module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Structural Theory and Exact Reductions for the Cup-of-Coffee Sequence (`OeisA280864.conjecture`)

Inlined byte-exact definitions from `FormalConjectures/OEIS/280864.lean`:
- `requiredFactors`, `forbiddenFactors`, `Eligible`, `UnusedBefore`, `GreedyAt`, `FollowsRule`.

Main kernel-verified theorems:
1. `existsUnique_followsRule`: Existence and uniqueness of the infinite Cup-of-Coffee sequence
   (`∃! a : ℕ → ℕ, FollowsRule a`).
2. `forbiddenFactors_eq_requiredFactors_prev`: Exact 2-run state invariant `F_{n+1} = R_n`.
3. `exists_prime_dvd_infinitely_often`: Every prime divides infinitely many terms of `a`.
4. `exists_prime_appears`: Every prime number appears in `a`.
5. `exists_even_appears`: Every positive even integer appears in `a`.
6. `conjecture_of_infinitely_many_pow2_after_even` & `conjecture_of_infinitely_many_case1_primes`:
   Two sharp sufficient reductions for `OeisA280864.conjecture`.
-/

@[expose] public section

namespace OeisA280864

/-- Prime factors whose run began at `previous` and must continue at the next term. -/
def requiredFactors (previousPrevious previous : ℕ) : Finset ℕ :=
  previous.primeFactors \ previousPrevious.primeFactors

/-- Prime factors whose run has length two and must end before the next term. -/
def forbiddenFactors (previousPrevious previous : ℕ) : Finset ℕ :=
  previous.primeFactors ∩ previousPrevious.primeFactors

/-- Whether `candidate` obeys the prime-factor run rule after the two preceding values. -/
def Eligible (previousPrevious previous candidate : ℕ) : Prop :=
  0 < candidate ∧
    (∀ p ∈ requiredFactors previousPrevious previous, p ∣ candidate) ∧
    (∀ p ∈ forbiddenFactors previousPrevious previous, ¬p ∣ candidate)

/-- The value `candidate` has not appeared before index `n`. -/
def UnusedBefore (a : ℕ → ℕ) (n candidate : ℕ) : Prop :=
  ∀ i < n, a i ≠ candidate

/-- At index `n`, the sequence takes the least unused eligible positive value. -/
def GreedyAt (a : ℕ → ℕ) (n : ℕ) : Prop :=
  Eligible (a (n - 2)) (a (n - 1)) (a n) ∧
    UnusedBefore a n (a n) ∧
    ∀ candidate,
      Eligible (a (n - 2)) (a (n - 1)) candidate →
      UnusedBefore a n candidate →
      a n ≤ candidate

/-- A total sequence obeys the initial conditions and every subsequent greedy step. -/
def FollowsRule (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ ∀ n, 2 ≤ n → GreedyAt a n

end OeisA280864

namespace OeisA280864Theory

open OeisA280864

/-! ### Part 1: Prime-factor and finset-product helper lemmas -/

private lemma requiredFactors_prime {x y p : ℕ} (hp : p ∈ requiredFactors x y) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1

private lemma forbiddenFactors_prime {x y p : ℕ} (hp : p ∈ forbiddenFactors x y) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1

private lemma disjoint_required_forbidden (x y : ℕ) :
    Disjoint (requiredFactors x y) (forbiddenFactors x y) := by
  rw [Finset.disjoint_left]
  intro p hreq hforb
  exact (Finset.mem_sdiff.mp hreq).2 (Finset.mem_inter.mp hforb).2

private lemma prod_primes_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hS a (Finset.mem_insert_self a t)).pos
      (ih fun p hp => hS p (Finset.mem_insert_of_mem hp))

private lemma prime_dvd_prod_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime) :
    q ∣ ∏ p ∈ S, p ↔ q ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [hq.not_dvd_one]
  | @insert a t ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a t)
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, hq.dvd_mul, ih ht_prime, Finset.mem_insert,
      Nat.prime_dvd_prime_iff_eq hq ha_prime]

private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ}
    (hdvd : ∀ p ∈ S, p ∣ n) :
    (∏ p ∈ S, p) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a t)
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine ha_prime.coprime_iff_not_dvd.mpr ?_
      rw [prime_dvd_prod_iff ht_prime ha_prime]
      exact ha
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih ht_prime fun p hp => hdvd p (Finset.mem_insert_of_mem hp))

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    exact (prime_dvd_prod_iff hS hq).mp hdvd
  · intro hq
    exact ⟨hS q hq, Finset.dvd_prod_of_mem _ hq, (prod_primes_pos S hS).ne'⟩

private lemma exists_eligible_gt (prevPrev prev bound : ℕ) :
    ∃ c, bound < c ∧ Eligible prevPrev prev c := by
  let R := requiredFactors prevPrev prev
  let F := forbiddenFactors prevPrev prev
  have hR : ∀ p ∈ R, p.Prime := fun p hp => requiredFactors_prime hp
  let r := ∏ p ∈ R, p
  have hr_pos : 0 < r := prod_primes_pos R hR
  let M := max bound (F.sup id)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (M + 1)
  have hq_gt_bound : bound < q := by omega
  have hq_not_F : q ∉ F := by
    intro hqF
    have hle : q ≤ F.sup id := Finset.le_sup (f := id) hqF
    omega
  refine ⟨r * q, ?_, ?_, ?_, ?_⟩
  · have : 1 * q ≤ r * q := Nat.mul_le_mul_right q hr_pos
    omega
  · exact Nat.mul_pos hr_pos hq_prime.pos
  · intro p hp
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hp) q
  · intro p hp
    have hp_prime : p.Prime := forbiddenFactors_prime hp
    rw [hp_prime.dvd_mul]
    push Not
    refine ⟨?_, ?_⟩
    · rw [prime_dvd_prod_iff hR hp_prime]
      exact Finset.disjoint_right.mp (disjoint_required_forbidden prevPrev prev) hp
    · rw [Nat.prime_dvd_prime_iff_eq hp_prime hq_prime]
      intro hEq
      exact hq_not_F (hEq ▸ hp)

/-! ### Part 2: Existence and uniqueness of the Cup-of-Coffee sequence -/

private noncomputable def nextCoffee (xs : List ℕ) : ℕ :=
  let n := xs.length
  let pp := (xs[n - 2]?).getD 0
  let p := (xs[n - 1]?).getD 0
  sInf {c : ℕ | Eligible pp p c ∧ c ∉ xs}

private noncomputable def coffeePrefix : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1, 2]
  | n + 2 =>
      let prev := coffeePrefix (n + 1)
      prev ++ [nextCoffee prev]

private lemma coffeePrefix_length (n : ℕ) : (coffeePrefix n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      simp [coffeePrefix, ih]

private lemma coffeePrefix_getElem_of_le {m n : ℕ} (hmn : m ≤ n) (i : ℕ) (hi : i < m + 1) :
    (coffeePrefix m)[i]'(by rw [coffeePrefix_length]; exact hi) =
      (coffeePrefix n)[i]'(by rw [coffeePrefix_length]; omega) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmk : m ≤ k := by omega
      have h1 := ih hmk
      cases k with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0
        have hi0 : i = 0 := by omega
        subst hi0
        rfl
      | succ r =>
        rw [h1]
        have hi_lt : i < (coffeePrefix (r + 1)).length := by
          rw [coffeePrefix_length]; omega
        simp [coffeePrefix, List.getElem_append_left hi_lt]

/-- The canonical Cup-of-Coffee sequence constructed by greedy recursion. -/
private noncomputable def coffeeSeq (n : ℕ) : ℕ :=
  (coffeePrefix n)[n]'(by rw [coffeePrefix_length]; omega)

private lemma coffeePrefix_getElem_eq (n i : ℕ) (hi : i < n + 1) :
    (coffeePrefix n)[i]'(by rw [coffeePrefix_length]; exact hi) = coffeeSeq i := by
  rw [coffeeSeq]
  exact (coffeePrefix_getElem_of_le (by omega) i (by omega)).symm

private lemma mem_coffeePrefix_iff (n c : ℕ) :
    c ∈ coffeePrefix n ↔ ∃ i < n + 1, coffeeSeq i = c := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < n + 1 := by simpa [coffeePrefix_length] using hi
    exact ⟨i, hi', (coffeePrefix_getElem_eq n i hi').symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by rw [coffeePrefix_length]; exact hi, coffeePrefix_getElem_eq n i hi⟩

private lemma coffeeSeq_followsRule : FollowsRule coffeeSeq := by
  refine ⟨rfl, rfl, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hlen : (coffeePrefix (m + 1)).length = m + 2 := coffeePrefix_length (m + 1)
  have hpp : ((coffeePrefix (m + 1))[(coffeePrefix (m + 1)).length - 2]?).getD 0 = coffeeSeq m := by
    have hlt : (coffeePrefix (m + 1)).length - 2 < (coffeePrefix (m + 1)).length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hidx : (coffeePrefix (m + 1)).length - 2 = m := by omega
    simpa [hidx] using coffeePrefix_getElem_eq (m + 1) m (by omega)
  have hp : ((coffeePrefix (m + 1))[(coffeePrefix (m + 1)).length - 1]?).getD 0 = coffeeSeq (m + 1) := by
    have hlt : (coffeePrefix (m + 1)).length - 1 < (coffeePrefix (m + 1)).length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hidx : (coffeePrefix (m + 1)).length - 1 = m + 1 := by omega
    simpa [hidx] using coffeePrefix_getElem_eq (m + 1) (m + 1) (by omega)
  have hval : coffeeSeq (m + 2) = nextCoffee (coffeePrefix (m + 1)) := by
    unfold coffeeSeq
    have hge : (coffeePrefix (m + 1)).length ≤ m + 2 := by omega
    have hsub : m + 2 - (coffeePrefix (m + 1)).length = 0 := by omega
    simp only [coffeePrefix]
    rw [List.getElem_append_right hge]
    simp [hsub]
  have hset_eq : {c : ℕ | Eligible (((coffeePrefix (m + 1))[(coffeePrefix (m + 1)).length - 2]?).getD 0)
      (((coffeePrefix (m + 1))[(coffeePrefix (m + 1)).length - 1]?).getD 0) c ∧
      c ∉ coffeePrefix (m + 1)} =
      {c : ℕ | Eligible (coffeeSeq m) (coffeeSeq (m + 1)) c ∧ UnusedBefore coffeeSeq (m + 2) c} := by
    ext c
    simp only [Set.mem_ofPred_eq, hpp, hp, mem_coffeePrefix_iff, UnusedBefore]
    push Not
    rfl
  have hnonempty : {c : ℕ | Eligible (coffeeSeq m) (coffeeSeq (m + 1)) c ∧
      UnusedBefore coffeeSeq (m + 2) c}.Nonempty := by
    let B := (Finset.range (m + 2)).sup coffeeSeq
    obtain ⟨c, hc_gt, hc_elig⟩ := exists_eligible_gt (coffeeSeq m) (coffeeSeq (m + 1)) B
    refine ⟨c, hc_elig, fun i hi => ?_⟩
    have hle : coffeeSeq i ≤ B := Finset.le_sup (f := coffeeSeq) (Finset.mem_range.mpr hi)
    omega
  have hmem : coffeeSeq (m + 2) ∈ {c : ℕ | Eligible (coffeeSeq m) (coffeeSeq (m + 1)) c ∧
      UnusedBefore coffeeSeq (m + 2) c} := by
    rw [hval, nextCoffee, hset_eq]
    exact Nat.sInf_mem hnonempty
  refine ⟨by simpa using hmem.1, by simpa using hmem.2, ?_⟩
  intro cand hcelig hcunused
  rw [hval, nextCoffee, hset_eq]
  exact Nat.sInf_le ⟨by simpa using hcelig, by simpa using hcunused⟩

/-- The Cup-of-Coffee sequence exists and is unique. -/
theorem existsUnique_followsRule : ∃! a : ℕ → ℕ, FollowsRule a := by
  refine ⟨coffeeSeq, coffeeSeq_followsRule, ?_⟩
  intro b hb
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [hb.1, coffeeSeq_followsRule.1]
    | 1 => rw [hb.2.1, coffeeSeq_followsRule.2.1]
    | k + 2 =>
      have hk0 : b k = coffeeSeq k := ih k (by omega)
      have hk1 : b (k + 1) = coffeeSeq (k + 1) := ih (k + 1) (by omega)
      have hb_g := hb.2.2 (k + 2) (by omega)
      have hc_g := coffeeSeq_followsRule.2.2 (k + 2) (by omega)
      have hle1 : b (k + 2) ≤ coffeeSeq (k + 2) := by
        apply hb_g.2.2
        · simpa [hk0, hk1] using hc_g.1
        · intro i hi
          rw [ih i hi]
          exact hc_g.2.1 i hi
      have hle2 : coffeeSeq (k + 2) ≤ b (k + 2) := by
        apply hc_g.2.2
        · simpa [hk0, hk1] using hb_g.1
        · intro i hi
          rw [← ih i hi]
          exact hb_g.2.1 i hi
      omega

/-! ### Part 3: Basic invariants (positivity, injectivity, 2-run state transition) -/

theorem followsRule_pos {a : ℕ → ℕ} (ha : FollowsRule a) (n : ℕ) : 0 < a n := by
  match n with
  | 0 => rw [ha.1]; decide
  | 1 => rw [ha.2.1]; decide
  | k + 2 => exact (ha.2.2 (k + 2) (by omega)).1.1

theorem followsRule_injective {a : ℕ → ℕ} (ha : FollowsRule a) : Function.Injective a := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · match j with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0; rw [ha.1, ha.2.1] at hij; omega
    | k + 2 => exact (ha.2.2 (k + 2) (by omega)).2.1 i hlt hij
  · match i with
    | 0 => omega
    | 1 =>
      have hj0 : j = 0 := by omega
      subst hj0; rw [ha.1, ha.2.1] at hij; omega
    | k + 2 => exact (ha.2.2 (k + 2) (by omega)).2.1 j hgt hij.symm

/-- Exact 2-run state invariant: forbidden factors at step `n + 1` equal required factors at `n`. -/
theorem forbiddenFactors_eq_requiredFactors_prev {a : ℕ → ℕ} (ha : FollowsRule a)
    {n : ℕ} (hn : 2 ≤ n) :
    forbiddenFactors (a (n - 1)) (a n) = requiredFactors (a (n - 2)) (a (n - 1)) := by
  have hg := ha.2.2 n hn
  have hpos := followsRule_pos ha n
  ext p
  simp only [forbiddenFactors, requiredFactors, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hpn, hpn1⟩
    refine ⟨hpn1, ?_⟩
    intro hpn2
    have hforb : p ∈ forbiddenFactors (a (n - 2)) (a (n - 1)) :=
      Finset.mem_inter.mpr ⟨hpn1, hpn2⟩
    exact hg.1.2.2 p hforb (Nat.dvd_of_mem_primeFactors hpn)
  · rintro ⟨hpn1, hnpn2⟩
    have hreq : p ∈ requiredFactors (a (n - 2)) (a (n - 1)) :=
      Finset.mem_sdiff.mpr ⟨hpn1, hnpn2⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpn1
    have hdvd : p ∣ a n := hg.1.2.1 p hreq
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hpos.ne'⟩, hpn1⟩

/-! ### Part 4: Every prime divides infinitely many terms -/

private lemma exists_index_gt_bound {a : ℕ → ℕ} (hinj : Function.Injective a) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, K < a n := by
  classical
  let s : Finset ℕ := Finset.range (K + 1)
  have hfin : {n : ℕ | a n ≤ K}.Finite := by
    have hsub : {n : ℕ | a n ≤ K} ⊆ a ⁻¹' (s : Set ℕ) := by
      intro n hn
      have hn' : a n ≤ K := hn
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    exact (s.finite_toSet.preimage (hinj.injOn)).subset hsub
  let t : Finset ℕ := hfin.toFinset
  refine ⟨t.sup id + 1, fun n hn => ?_⟩
  by_contra hle
  push Not at hle
  have hmem : n ∈ t := hfin.mem_toFinset.mpr hle
  have hsup : n ≤ t.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Every prime divides infinitely many terms of the Cup-of-Coffee sequence. -/
theorem exists_prime_dvd_infinitely_often {a : ℕ → ℕ} (ha : FollowsRule a)
    {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n ≥ N, p ∣ a n := by
  by_contra hno
  push Not at hno
  let M := max N 2
  let B := (Finset.range M).sup a
  let e := B + 1
  have hpe_gt_B : B < p ^ e := by
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    have hpow : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
    omega
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  -- For every n ≥ M + 2, a n ≤ p^e * r_n where r_n = ∏ R_n
  have hbound : ∀ n ≥ M + 2, a n ≤ p ^ e * ∏ q ∈ requiredFactors (a (n - 2)) (a (n - 1)), q := by
    intro n hn
    let R := requiredFactors (a (n - 2)) (a (n - 1))
    let F := forbiddenFactors (a (n - 2)) (a (n - 1))
    have hR : ∀ q ∈ R, q.Prime := fun q hq => requiredFactors_prime hq
    let r := ∏ q ∈ R, q
    have hr_pos : 0 < r := prod_primes_pos R hR
    have hnot_F : p ∉ F := by
      intro hpF
      have hdvd : p ∣ a (n - 1) := Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hpF).1
      exact hno (n - 1) (by omega) hdvd
    have helig : Eligible (a (n - 2)) (a (n - 1)) (p ^ e * r) := by
      refine ⟨Nat.mul_pos hpe_pos hr_pos, ?_, ?_⟩
      · intro q hq
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) (p ^ e)
      · intro q hq
        have hq_prime : q.Prime := forbiddenFactors_prime hq
        rw [hq_prime.dvd_mul]
        push Not
        refine ⟨?_, ?_⟩
        · intro hq_pe
          have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hq_pe)
          exact hnot_F (hqp ▸ hq)
        · rw [prime_dvd_prod_iff hR hq_prime]
          exact Finset.disjoint_right.mp (disjoint_required_forbidden (a (n - 2)) (a (n - 1))) hq
    have hunused : UnusedBefore a n (p ^ e * r) := by
      intro i hi heq
      by_cases hiM : i < M
      · have hleB : a i ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr hiM)
        have hge : p ^ e ≤ p ^ e * r := Nat.le_mul_of_pos_right _ hr_pos
        omega
      · have hp_dvd : p ∣ a i := by
          rw [heq]
          exact dvd_mul_of_dvd_left hp_dvd_pe r
        exact hno i (by omega) hp_dvd
    exact (ha.2.2 n (by omega)).2.2 (p ^ e * r) helig hunused
  -- For every n ≥ M + 2, every prime in R_{n+1} is ≤ p^e
  let Pset := (Finset.range (p ^ e + 1)).filter Nat.Prime
  have hR_sub : ∀ n ≥ M + 2, requiredFactors (a (n - 1)) (a n) ⊆ Pset := by
    intro n hn q hq
    have hq_prime : q.Prime := requiredFactors_prime hq
    have hq_dvd_an : q ∣ a n := Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hq_not_an1 : q ∉ (a (n - 1)).primeFactors := (Finset.mem_sdiff.mp hq).2
    let R := requiredFactors (a (n - 2)) (a (n - 1))
    have hR : ∀ x ∈ R, x.Prime := fun x hx => requiredFactors_prime hx
    let r := ∏ x ∈ R, x
    have hr_pos : 0 < r := prod_primes_pos R hR
    have hr_dvd_an : r ∣ a n := prod_primes_dvd_of_forall_dvd hR (ha.2.2 n (by omega)).1.2.1
    rcases hr_dvd_an with ⟨m, hm⟩
    have hq_not_R : q ∉ R := fun hqR => hq_not_an1 (Finset.mem_sdiff.mp hqR).1
    have hq_not_r : ¬ q ∣ r := by
      rw [prime_dvd_prod_iff hR hq_prime]
      exact hq_not_R
    have hq_dvd_m : q ∣ m := by
      rw [hm, hq_prime.dvd_mul] at hq_dvd_an
      exact hq_dvd_an.resolve_left hq_not_r
    have hm_pos : 0 < m := by
      have han_pos := followsRule_pos ha n
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm; omega
      · exact hpos
    have hq_le_m : q ≤ m := Nat.le_of_dvd hm_pos hq_dvd_m
    have hle := hbound n hn
    have hm_le_pe : m ≤ p ^ e := by
      have : r * m ≤ r * p ^ e := by rw [← hm, mul_comm]; exact hle
      exact Nat.le_of_mul_le_mul_left this hr_pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_prime⟩
  -- Therefore a n ≤ p^e * ∏ Pset for all n ≥ M + 3, contradicting injectivity!
  let K := p ^ e * ∏ q ∈ Pset, q
  obtain ⟨N1, hN1⟩ := exists_index_gt_bound (followsRule_injective ha) K
  let n0 := max (M + 3) N1
  have hgt : K < a n0 := hN1 n0 (le_max_right _ _)
  have hsub : requiredFactors (a (n0 - 2)) (a (n0 - 1)) ⊆ Pset := by
    have := hR_sub (n0 - 1) (by omega)
    have h1 : n0 - 1 - 1 = n0 - 2 := by omega
    simpa [h1] using this
  have hprod_le : (∏ q ∈ requiredFactors (a (n0 - 2)) (a (n0 - 1)), q) ≤ ∏ q ∈ Pset, q :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub fun q hq _ => (Finset.mem_filter.mp hq).2.one_le
  have hle_K : a n0 ≤ K := le_trans (hbound n0 (by omega)) (Nat.mul_le_mul_left _ hprod_le)
  omega

/-! ### Part 5: First-appearance dichotomy, every prime appears, every even integer appears -/

private lemma first_multiple_exact {a : ℕ → ℕ} (ha : FollowsRule a)
    {p n0 : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ a n0) (hmin : ∀ i < n0, ¬ p ∣ a i) :
    2 ≤ n0 ∧
      a n0 = (∏ q ∈ requiredFactors (a (n0 - 2)) (a (n0 - 1)), q) * p ∧
      requiredFactors (a (n0 - 1)) (a n0) = {p} ∧
      forbiddenFactors (a (n0 - 1)) (a n0) = requiredFactors (a (n0 - 2)) (a (n0 - 1)) := by
  have hn0_ge2 : 2 ≤ n0 := by
    by_contra hlt
    have : n0 = 0 ∨ n0 = 1 := by omega
    rcases this with rfl | rfl
    · rw [ha.1] at hdvd; exact hp.not_dvd_one hdvd
    · rw [ha.2.1] at hdvd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  let R0 := requiredFactors (a (n0 - 2)) (a (n0 - 1))
  let F0 := forbiddenFactors (a (n0 - 2)) (a (n0 - 1))
  have hR0 : ∀ q ∈ R0, q.Prime := fun q hq => requiredFactors_prime hq
  let r0 := ∏ q ∈ R0, q
  have hr0_pos : 0 < r0 := prod_primes_pos R0 hR0
  have hp_not_an1 : p ∉ (a (n0 - 1)).primeFactors := by
    intro hmem
    exact hmin (n0 - 1) (by omega) (Nat.dvd_of_mem_primeFactors hmem)
  have hp_not_R0 : p ∉ R0 := fun h => hp_not_an1 (Finset.mem_sdiff.mp h).1
  have hp_not_F0 : p ∉ F0 := fun h => hp_not_an1 (Finset.mem_inter.mp h).1
  have helig : Eligible (a (n0 - 2)) (a (n0 - 1)) (r0 * p) := by
    refine ⟨Nat.mul_pos hr0_pos hp.pos, ?_, ?_⟩
    · intro q hq
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hq) p
    · intro q hq
      have hq_prime : q.Prime := forbiddenFactors_prime hq
      rw [hq_prime.dvd_mul]
      push Not
      refine ⟨?_, ?_⟩
      · rw [prime_dvd_prod_iff hR0 hq_prime]
        exact Finset.disjoint_right.mp (disjoint_required_forbidden (a (n0 - 2)) (a (n0 - 1))) hq
      · rw [Nat.prime_dvd_prime_iff_eq hq_prime hp]
        intro hEq; exact hp_not_F0 (hEq ▸ hq)
  have hunused : UnusedBefore a n0 (r0 * p) := by
    intro i hi heq
    exact hmin i hi (by rw [heq]; exact dvd_mul_left p r0)
  have hle : a n0 ≤ r0 * p := (ha.2.2 n0 hn0_ge2).2.2 (r0 * p) helig hunused
  have hr0_dvd : r0 ∣ a n0 := prod_primes_dvd_of_forall_dvd hR0 (ha.2.2 n0 hn0_ge2).1.2.1
  have hcop : Nat.Coprime r0 p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    rw [prime_dvd_prod_iff hR0 hp]
    exact hp_not_R0
  have hmul_dvd : r0 * p ∣ a n0 := hcop.mul_dvd_of_dvd_of_dvd hr0_dvd hdvd
  have hge : r0 * p ≤ a n0 := Nat.le_of_dvd (followsRule_pos ha n0) hmul_dvd
  have han0_eq : a n0 = r0 * p := le_antisymm hle hge
  have hpf_an0 : (a n0).primeFactors = insert p R0 := by
    rw [han0_eq, Nat.primeFactors_mul hr0_pos.ne' hp.ne_zero,
      primeFactors_prod_primes hR0, hp.primeFactors]
    ext q; simp
  have hreq_next : requiredFactors (a (n0 - 1)) (a n0) = {p} := by
    rw [requiredFactors, hpf_an0]
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hqR0, hqnot⟩
      · rfl
      · exact absurd (Finset.mem_sdiff.mp hqR0).1 hqnot
    · rintro rfl
      exact ⟨Or.inl rfl, hp_not_an1⟩
  have hforb_next : forbiddenFactors (a (n0 - 1)) (a n0) = R0 :=
    forbiddenFactors_eq_requiredFactors_prev ha hn0_ge2
  exact ⟨hn0_ge2, han0_eq, hreq_next, hforb_next⟩

/--
**First-Appearance Dichotomy for Odd Primes:**
At the first index `n0` where an odd prime `p` divides `a n0`, either:
- Case 1 (`a n0 > p`): `a (n0 + 1) = p`, `R_{n0 + 2} = ∅`, `F_{n0 + 2} = {p}`; or
- Case 2 (`a n0 = p`): `a (n0 + 1) = 2 * p`, `R_{n0 + 2} = {2}`, `F_{n0 + 2} = {p}`.
-/
theorem first_appearance_dichotomy {a : ℕ → ℕ} (ha : FollowsRule a)
    {p n0 : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ a n0) (hmin : ∀ i < n0, ¬ p ∣ a i) :
    (a (n0 + 1) = p ∧
      requiredFactors (a n0) (a (n0 + 1)) = ∅ ∧
      forbiddenFactors (a n0) (a (n0 + 1)) = {p}) ∨
    (a n0 = p ∧ a (n0 + 1) = 2 * p ∧
      requiredFactors (a n0) (a (n0 + 1)) = {2} ∧
      forbiddenFactors (a n0) (a (n0 + 1)) = {p}) := by
  obtain ⟨hn0_ge2, han0_eq, hreq_next, hforb_next⟩ := first_multiple_exact ha hp hp2 hdvd hmin
  let R0 := requiredFactors (a (n0 - 2)) (a (n0 - 1))
  have hR0 : ∀ q ∈ R0, q.Prime := fun q hq => requiredFactors_prime hq
  let r0 := ∏ q ∈ R0, q
  have hr0_pos : 0 < r0 := prod_primes_pos R0 hR0
  have hp_not_R0 : p ∉ R0 := by
    intro h
    exact hmin (n0 - 1) (by omega) (Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp h).1)
  by_cases hR0_empty : R0 = ∅
  · -- Case 2: R0 = ∅, so a n0 = p and a (n0 + 1) = 2 * p
    right
    have han0_p : a n0 = p := by
      have hR0' : requiredFactors (a (n0 - 2)) (a (n0 - 1)) = ∅ := hR0_empty
      rw [hR0'] at han0_eq
      simpa using han0_eq
    have hforb_empty : forbiddenFactors (a (n0 - 1)) (a n0) = ∅ := by
      simpa [R0, hR0_empty] using hforb_next
    have hg1 := ha.2.2 (n0 + 1) (by omega)
    have hsub1 : n0 + 1 - 2 = n0 - 1 := by omega
    have hsub2 : n0 + 1 - 1 = n0 := by omega
    have hp_pos : 0 < p := hp.pos
    have helig2p : Eligible (a (n0 - 1)) (a n0) (2 * p) := by
      refine ⟨by omega, ?_, ?_⟩
      · intro q hq
        rw [hreq_next, Finset.mem_singleton] at hq
        subst hq; exact dvd_mul_left q 2
      · intro q hq
        rw [hforb_empty] at hq
        exact absurd hq (Finset.notMem_empty q)
    have hunused2p : UnusedBefore a (n0 + 1) (2 * p) := by
      intro i hi heq
      rcases lt_or_eq_of_le (show i ≤ n0 by omega) with hlt | rfl
      · exact hmin i hlt (by rw [heq]; exact dvd_mul_left p 2)
      · rw [han0_p] at heq; omega
    have hle2p : a (n0 + 1) ≤ 2 * p := by
      have := hg1.2.2 (2 * p) (by simpa [hsub1, hsub2] using helig2p) hunused2p
      exact this
    have hp_dvd_next : p ∣ a (n0 + 1) := by
      have hreq_mem : p ∈ requiredFactors (a (n0 + 1 - 2)) (a (n0 + 1 - 1)) := by
        rw [hsub1, hsub2, hreq_next]; exact Finset.mem_singleton_self p
      exact hg1.1.2.1 p hreq_mem
    have hne_p : a (n0 + 1) ≠ p := by
      intro heq
      have := hg1.2.1 n0 (by omega)
      exact this (han0_p.trans heq.symm)
    rcases hp_dvd_next with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      have hpos := followsRule_pos ha (n0 + 1)
      rcases Nat.eq_zero_or_pos k with rfl | hposk
      · simp at hk; omega
      · exact hposk
    have hk_ne1 : k ≠ 1 := by
      intro hk1; rw [hk1, mul_one] at hk; exact hne_p hk
    have ha_next_eq : a (n0 + 1) = 2 * p := by
      have hk2 : 2 ≤ k := by omega
      have hge : 2 * p ≤ a (n0 + 1) := by
        rw [hk, mul_comm 2 p]
        exact Nat.mul_le_mul_left p hk2
      omega
    have hpf_2p : (2 * p).primeFactors = {2, p} := by
      rw [Nat.primeFactors_mul (by decide) hp.ne_zero, Nat.prime_two.primeFactors, hp.primeFactors]
      ext q; simp
    have hreq2 : requiredFactors (a n0) (a (n0 + 1)) = {2} := by
      rw [requiredFactors, han0_p, ha_next_eq, hpf_2p, hp.primeFactors]
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · rfl
        · exact absurd rfl hne
      · rintro rfl
        exact ⟨Or.inl rfl, hp2.symm⟩
    have hforb2 : forbiddenFactors (a n0) (a (n0 + 1)) = {p} := by
      have h := forbiddenFactors_eq_requiredFactors_prev ha (show 2 ≤ n0 + 1 by omega)
      simpa [hsub1, hsub2, hreq_next] using h
    exact ⟨han0_p, ha_next_eq, hreq2, hforb2⟩
  · -- Case 1: R0 nonempty, so r0 ≥ 2, a n0 = r0 * p > p, a (n0 + 1) = p
    left
    obtain ⟨q0, hq0⟩ := Finset.nonempty_iff_ne_empty.mpr hR0_empty
    have hr0_ge2 : 2 ≤ r0 := by
      have hq0_ge2 : 2 ≤ q0 := (hR0 q0 hq0).two_le
      exact le_trans hq0_ge2 (Nat.le_of_dvd hr0_pos (Finset.dvd_prod_of_mem _ hq0))
    have hg1 := ha.2.2 (n0 + 1) (by omega)
    have hsub1 : n0 + 1 - 2 = n0 - 1 := by omega
    have hsub2 : n0 + 1 - 1 = n0 := by omega
    have helig_p : Eligible (a (n0 - 1)) (a n0) p := by
      refine ⟨hp.pos, ?_, ?_⟩
      · intro q hq
        rw [hreq_next, Finset.mem_singleton] at hq
        subst hq; exact dvd_refl q
      · intro q hq
        rw [hforb_next] at hq
        rw [Nat.prime_dvd_prime_iff_eq (hR0 q hq) hp]
        intro hEq; exact hp_not_R0 (hEq ▸ hq)
    have hunused_p : UnusedBefore a (n0 + 1) p := by
      intro i hi heq
      rcases lt_or_eq_of_le (show i ≤ n0 by omega) with hlt | rfl
      · exact hmin i hlt (by rw [heq])
      · have han0_r0 : a i = r0 * p := han0_eq
        have h2p : 2 * p ≤ r0 * p := Nat.mul_le_mul_right p hr0_ge2
        have hp_pos : 0 < p := hp.pos
        omega
    have hle_p : a (n0 + 1) ≤ p :=
      hg1.2.2 p (by simpa [hsub1, hsub2] using helig_p) hunused_p
    have hp_dvd_next : p ∣ a (n0 + 1) := by
      have hreq_mem : p ∈ requiredFactors (a (n0 + 1 - 2)) (a (n0 + 1 - 1)) := by
        rw [hsub1, hsub2, hreq_next]; exact Finset.mem_singleton_self p
      exact hg1.1.2.1 p hreq_mem
    have hge_p : p ≤ a (n0 + 1) := Nat.le_of_dvd (followsRule_pos ha (n0 + 1)) hp_dvd_next
    have ha_next_p : a (n0 + 1) = p := le_antisymm hle_p hge_p
    have hreq2 : requiredFactors (a n0) (a (n0 + 1)) = ∅ := by
      rw [requiredFactors, ha_next_p, hp.primeFactors]
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hnot⟩
      exact hnot (Nat.mem_primeFactors.mpr ⟨hp, hdvd, (followsRule_pos ha n0).ne'⟩)
    have hforb2 : forbiddenFactors (a n0) (a (n0 + 1)) = {p} := by
      have h := forbiddenFactors_eq_requiredFactors_prev ha (show 2 ≤ n0 + 1 by omega)
      simpa [hsub1, hsub2, hreq_next] using h
    exact ⟨ha_next_p, hreq2, hforb2⟩

/-- Every prime number appears in the Cup-of-Coffee sequence. -/
theorem exists_prime_appears {a : ℕ → ℕ} (ha : FollowsRule a) {p : ℕ} (hp : p.Prime) :
    ∃ n : ℕ, a n = p := by
  classical
  by_cases hp2 : p = 2
  · exact ⟨1, by rw [ha.2.1, hp2]⟩
  · have hex : ∃ n, p ∣ a n := by
      obtain ⟨n, _, hdvd⟩ := exists_prime_dvd_infinitely_often ha hp 0
      exact ⟨n, hdvd⟩
    let n0 := Nat.find hex
    have hdvd : p ∣ a n0 := Nat.find_spec hex
    have hmin : ∀ i < n0, ¬ p ∣ a i := fun i hi => Nat.find_min hex hi
    rcases first_appearance_dichotomy ha hp hp2 hdvd hmin with ⟨h1, _, _⟩ | ⟨h2, _, _, _⟩
    · exact ⟨n0 + 1, h1⟩
    · exact ⟨n0, h2⟩

/-- Every positive even integer appears in the Cup-of-Coffee sequence. -/
theorem exists_even_appears {a : ℕ → ℕ} (ha : FollowsRule a) {m : ℕ} (hm : 0 < m) :
    ∃ n : ℕ, a n = 2 * m := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨N1, hN1⟩ := exists_index_gt_bound (followsRule_injective ha) (2 * m)
  -- Pick a prime p > max (2*m) ((range N1).sup a), so its first multiple index n0 ≥ N1!
  let B := max (2 * m) ((Finset.range N1).sup a)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (B + 1)
  have hp_gt_2m : 2 * m < p := by omega
  have hp2 : p ≠ 2 := by omega
  have hex : ∃ n, p ∣ a n := by
    obtain ⟨n, _, hdvd⟩ := exists_prime_dvd_infinitely_often ha hp_prime 0
    exact ⟨n, hdvd⟩
  let n0 := Nat.find hex
  have hdvd : p ∣ a n0 := Nat.find_spec hex
  have hmin : ∀ i < n0, ¬ p ∣ a i := fun i hi => Nat.find_min hex hi
  have hn0_ge_N1 : N1 ≤ n0 := by
    by_contra hlt
    have hleB : a n0 ≤ B := le_trans (Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega)))
      (le_max_right _ _)
    have hp_le : p ≤ a n0 := Nat.le_of_dvd (followsRule_pos ha n0) hdvd
    omega
  have hsub1 : n0 + 2 - 2 = n0 := by omega
  have hsub2 : n0 + 2 - 1 = n0 + 1 := by omega
  have hnot_p_dvd : ¬ p ∣ 2 * m := by
    intro hdiv
    have := Nat.le_of_dvd (by omega : 0 < 2 * m) hdiv
    omega
  have helig : Eligible (a n0) (a (n0 + 1)) (2 * m) := by
    rcases first_appearance_dichotomy ha hp_prime hp2 hdvd hmin with ⟨_, hreq, hforb⟩ | ⟨_, _, hreq, hforb⟩
    · refine ⟨by omega, ?_, ?_⟩
      · intro q hq; rw [hreq] at hq; exact absurd hq (Finset.notMem_empty q)
      · intro q hq; rw [hforb, Finset.mem_singleton] at hq; subst hq; exact hnot_p_dvd
    · refine ⟨by omega, ?_, ?_⟩
      · intro q hq; rw [hreq, Finset.mem_singleton] at hq; subst hq; exact dvd_mul_right 2 m
      · intro q hq; rw [hforb, Finset.mem_singleton] at hq; subst hq; exact hnot_p_dvd
  have hunused : UnusedBefore a (n0 + 2) (2 * m) := fun i _ => hno i
  have hle : a (n0 + 2) ≤ 2 * m :=
    (ha.2.2 (n0 + 2) (by omega)).2.2 (2 * m) (by simpa [hsub1, hsub2] using helig) hunused
  have hgt : 2 * m < a (n0 + 2) := hN1 (n0 + 2) (by omega)
  omega

/-! ### Part 6: Sharp Sufficient Reductions for `OeisA280864.conjecture` (`[CLASS-B]`) -/

/--
**Reduction 1 (`[CLASS-B]`):** If infinitely many powers of `2` appear immediately after an even
term (`2 ∣ a (n - 1)` and `a n = 2^c`), then `OeisA280864.conjecture` holds!
-/
theorem conjecture_of_infinitely_many_pow2_after_even
    (hpow2 : ∀ a : ℕ → ℕ, FollowsRule a →
      ∀ N : ℕ, ∃ n ≥ N, 2 ≤ n ∧ 2 ∣ a (n - 1) ∧ ∃ c ≥ 1, a n = 2 ^ c) :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ ∀ k > 0, ∃ n, a n = k := by
  refine ⟨coffeeSeq, coffeeSeq_followsRule, ?_⟩
  intro k hk
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · have hm : 0 < m := by omega
    simpa [two_mul] using exists_even_appears coffeeSeq_followsRule hm
  · by_contra hno
    push Not at hno
    obtain ⟨N1, hN1⟩ := exists_index_gt_bound (followsRule_injective coffeeSeq_followsRule) k
    obtain ⟨n, hnN, hn2, h2prev, c, hc1, hanc⟩ := hpow2 coffeeSeq coffeeSeq_followsRule N1
    have hpf_an : (coffeeSeq n).primeFactors = {2} := by
      rw [hanc, Nat.primeFactors_pow _ (by omega : c ≠ 0), Nat.prime_two.primeFactors]
    have h2_mem_prev : 2 ∈ (coffeeSeq (n - 1)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2prev, (followsRule_pos coffeeSeq_followsRule (n - 1)).ne'⟩
    have hreq : requiredFactors (coffeeSeq (n - 1)) (coffeeSeq n) = ∅ := by
      rw [requiredFactors, hpf_an]
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hnot⟩
      exact hnot h2_mem_prev
    have hforb : forbiddenFactors (coffeeSeq (n - 1)) (coffeeSeq n) = {2} := by
      rw [forbiddenFactors, hpf_an]
      ext q
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ h2_mem_prev⟩⟩
    have h2_not_dvd_k : ¬ 2 ∣ k := by
      rintro ⟨s, hs⟩
      rcases hodd with ⟨r, hr⟩
      omega
    have helig : Eligible (coffeeSeq (n - 1)) (coffeeSeq n) k := by
      refine ⟨hk, ?_, ?_⟩
      · intro q hq; rw [hreq] at hq; exact absurd hq (Finset.notMem_empty q)
      · intro q hq; rw [hforb, Finset.mem_singleton] at hq; subst hq; exact h2_not_dvd_k
    have hunused : UnusedBefore coffeeSeq (n + 1) k := fun i _ => hno i
    have hsub1 : n + 1 - 2 = n - 1 := by omega
    have hsub2 : n + 1 - 1 = n := by omega
    have hle : coffeeSeq (n + 1) ≤ k :=
      (coffeeSeq_followsRule.2.2 (n + 1) (by omega)).2.2 k
        (by simpa [hsub1, hsub2] using helig) hunused
    have hgt : k < coffeeSeq (n + 1) := hN1 (n + 1) (by omega)
    omega

/--
**Reduction 2 (`[CLASS-B]`):** If infinitely many primes make their first appearance as a composite
multiple (Case 1 primes), then `OeisA280864.conjecture` holds!
-/
theorem conjecture_of_infinitely_many_case1_primes
    (hcase1 : ∀ a : ℕ → ℕ, FollowsRule a →
      ∀ B : ℕ, ∃ p > B, p.Prime ∧ ∃ n, p ∣ a n ∧ (∀ i < n, ¬ p ∣ a i) ∧ a n ≠ p) :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ ∀ k > 0, ∃ n, a n = k := by
  refine ⟨coffeeSeq, coffeeSeq_followsRule, ?_⟩
  intro k hk
  by_contra hno
  push Not at hno
  obtain ⟨N1, hN1⟩ := exists_index_gt_bound (followsRule_injective coffeeSeq_followsRule) k
  let B := max (max k 2) ((Finset.range N1).sup coffeeSeq)
  obtain ⟨p, hp_gt, hp_prime, n0, hdvd, hmin, hne_p⟩ := hcase1 coffeeSeq coffeeSeq_followsRule B
  have hp2 : p ≠ 2 := by omega
  have hp_gt_k : k < p := by omega
  have hn0_ge_N1 : N1 ≤ n0 := by
    by_contra hlt
    have hleB : coffeeSeq n0 ≤ B := le_trans
      (Finset.le_sup (f := coffeeSeq) (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    have hp_le : p ≤ coffeeSeq n0 := Nat.le_of_dvd (followsRule_pos coffeeSeq_followsRule n0) hdvd
    omega
  rcases first_appearance_dichotomy coffeeSeq_followsRule hp_prime hp2 hdvd hmin with
    ⟨_, hreq, hforb⟩ | ⟨han0_p, _, _, _⟩
  · have hnot_p_dvd : ¬ p ∣ k := fun hdiv => by
      have := Nat.le_of_dvd hk hdiv; omega
    have helig : Eligible (coffeeSeq n0) (coffeeSeq (n0 + 1)) k := by
      refine ⟨hk, ?_, ?_⟩
      · intro q hq; rw [hreq] at hq; exact absurd hq (Finset.notMem_empty q)
      · intro q hq; rw [hforb, Finset.mem_singleton] at hq; subst hq; exact hnot_p_dvd
    have hunused : UnusedBefore coffeeSeq (n0 + 2) k := fun i _ => hno i
    have hsub1 : n0 + 2 - 2 = n0 := by omega
    have hsub2 : n0 + 2 - 1 = n0 + 1 := by omega
    have hle : coffeeSeq (n0 + 2) ≤ k :=
      (coffeeSeq_followsRule.2.2 (n0 + 2) (by omega)).2.2 k
        (by simpa [hsub1, hsub2] using helig) hunused
    have hgt : k < coffeeSeq (n0 + 2) := hN1 (n0 + 2) (by omega)
    omega
  · exact hne_p han0_p

end OeisA280864Theory

#print axioms OeisA280864Theory.exists_prime_appears
#print axioms OeisA280864Theory.exists_even_appears
#print axioms OeisA280864Theory.conjecture_of_infinitely_many_pow2_after_even
#print axioms OeisA280864Theory.conjecture_of_infinitely_many_case1_primes
