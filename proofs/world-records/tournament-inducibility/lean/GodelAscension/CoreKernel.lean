/-
  GodelAscension.CoreKernel — Universal Pure Lean 4 Init Formal Verification Kernel
  Zero Mathlib dependency, ZERO sorry, ZERO native_decide, ZERO floating-point trust.

  Provides FOUR universal, domain-agnostic proof-carrying kernel theorem families
  certifying exact mathematical bounds across ALL domains (FMM algebraic complexity,
  Extremal Combinatorics / Flag Algebras, Coding Theory Terwilliger/Delsarte SDPs,
  Additive Combinatorics / Open Erdos problems):

    (a) Exact Integer/Rational Farkas Duality Refutation & Bounds:
          - `farkas_refutation` (exact LP infeasibility refutation)
          - `farkas_nat_refutation` (Nat primal counts convenience wrapper)
          - `farkas_upper_bound` (exact LP upper bound)
          - `checkFarkas` / `checkFarkas_sound` (kernel-decidable certificate checker)

    (b) Exact Integer/Rational LDL^T Positivstellensatz / Flag-Algebra / SDP Kernel:
          - `OrderedCommRing` (pure Init linearly ordered commutative ring class: Z, Q, R)
          - `ldlt_sos_nonneg` & `ldlt_sos_nonneg_ring` (sum_k D_k (L^T x)_k^2 >= 0)
          - `ldlt_gram_trace_eq` & `ldlt_gram_trace_nonneg` (Tr((L D L^T)(V diag(u) V^T)) >= 0)
          - `flag_sdp_upper_bound` & `flag_sdp_upper_bound_int` & `checkFlagSdp_sound`
          - `sdp_gram_upper_bound` & `checkSdpGram_sound` (full multi-block Flag-Algebra / Terwilliger SDP)

    (c) Universal Symmetry-Quotient Orbit-Lifting Theorems:
          - `orbit_cost_lift`, `orbit_cost_lift_equiv`, `orbit_word_lift`, `orbit_reps_lift`

    (d) Exact Finite Branching / Exhaustion Refutation:
          - `BranchTree`, `ValidBranchTree`, `branch_tree_refutation`
          - `checkBranchTree`, `checkBranchTree_sound`
-/

namespace GodelAscension.CoreKernel

-- ============================================================================
-- 0. Pure Init Utilities: Decidable Universal Fin Quantifier & Int Helpers
-- ============================================================================

def allFin : ∀ (k : Nat), (Fin k → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => allFin _ (fun i => p i.castSucc) && p (Fin.last _)

theorem allFin_true_iff : ∀ {k : Nat} {p : Fin k → Bool},
    allFin k p = true ↔ ∀ i : Fin k, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | k + 1, p => by
    constructor
    · intro h i
      simp only [allFin, Bool.and_eq_true] at h
      by_cases hlt : i.val < k
      · have hcast : (⟨i.val, hlt⟩ : Fin k).castSucc = i := by
          apply Fin.ext; rfl
        rw [← hcast]
        exact (allFin_true_iff.mp h.1) ⟨i.val, hlt⟩
      · have hlast : i = Fin.last k := by
          apply Fin.ext; simp only [Fin.val_last]; omega
        rw [hlast]
        exact h.2
    · intro hall
      simp only [allFin, Bool.and_eq_true]
      exact ⟨allFin_true_iff.mpr (fun i => hall i.castSucc), hall (Fin.last k)⟩

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact Int.natCast_nonneg (m * n)
    | negSucc n => omega
  | negSucc m => omega

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat m => exact Int.natCast_nonneg (m * m)
  | negSucc m =>
    have h : Int.negSucc m * Int.negSucc m = Int.ofNat ((m + 1) * (m + 1)) := by
      rw [Int.negSucc_eq, Int.neg_mul, Int.mul_neg, Int.neg_neg]; rfl
    rw [h]
    exact Int.natCast_nonneg _

theorem int_mul_le_mul_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hd : 0 ≤ b - a := by omega
  have hprod : 0 ≤ c * (b - a) := int_mul_nonneg hc hd
  rw [Int.mul_sub] at hprod
  omega

theorem int_mul_le_mul_right {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_le_mul_left hc hab

-- ============================================================================
-- 1. Finite Integer Sums over Fin k
-- ============================================================================

def sumInt : ∀ {k : Nat}, (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumInt (fun i => f i.castSucc) + f (Fin.last _)

theorem sumInt_zero {k : Nat} : sumInt (k := k) (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [sumInt, ih, Int.add_zero]

theorem sumInt_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    sumInt f = sumInt g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem sumInt_add {k : Nat} (f g : Fin k → Int) :
    sumInt (fun i => f i + g i) = sumInt f + sumInt g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_sub {k : Nat} (f g : Fin k → Int) :
    sumInt (fun i => f i - g i) = sumInt f - sumInt g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    sumInt (fun i => c * f i) = c * sumInt f := by
  induction k with
  | zero => simp only [sumInt, Int.mul_zero]
  | succ m ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right {k : Nat} (f : Fin k → Int) (c : Int) :
    sumInt (fun i => f i * c) = sumInt f * c := by
  induction k with
  | zero => simp only [sumInt, Int.zero_mul]
  | succ m ih => simp only [sumInt, ih, Int.add_mul]

theorem sumInt_le {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i ≤ g i) :
    sumInt f ≤ sumInt g := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

theorem sumInt_nonneg {k : Nat} {f : Fin k → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumInt f := by
  rw [← sumInt_zero (k := k)]
  exact sumInt_le h

theorem sumInt_swap {m n : Nat} (M : Fin m → Fin n → Int) :
    sumInt (fun j => sumInt (fun i => M j i)) = sumInt (fun i => sumInt (fun j => M j i)) := by
  induction m with
  | zero => simp only [sumInt, sumInt_zero]
  | succ k ih =>
    simp only [sumInt, ih]
    rw [← sumInt_add]

-- ============================================================================
-- 2. Linearly Ordered Commutative Ring (Pure Init: Z, Q, R, Subfields of R)
-- ============================================================================

class OrderedCommRing (α : Type u) where
  zero : α
  one  : α
  add  : α → α → α
  neg  : α → α
  mul  : α → α → α
  le   : α → α → Prop
  add_assoc    : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b : α, add a b = add b a
  zero_add     : ∀ a : α, add zero a = a
  add_left_neg : ∀ a : α, add (neg a) a = zero
  mul_assoc    : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b : α, mul a b = mul b a
  one_mul      : ∀ a : α, mul one a = a
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  le_refl      : ∀ a : α, le a a
  le_trans     : ∀ {a b c : α}, le a b → le b c → le a c
  le_total     : ∀ a b : α, le a b ∨ le b a
  add_le_add_left : ∀ {a b : α} (c : α), le a b → le (add c a) (add c b)
  mul_nonneg   : ∀ {a b : α}, le zero a → le zero b → le zero (mul a b)
  zero_le_one  : le zero one

section OrderedRingTheory

variable {α : Type u} [OrderedCommRing α]

local infixl:65 " ⊞ " => OrderedCommRing.add
local infixl:70 " ⊠ " => OrderedCommRing.mul
local infix:50 " ≼ " => OrderedCommRing.le

def rSub (a b : α) : α := a ⊞ OrderedCommRing.neg b

theorem rAdd_zero (a : α) : a ⊞ OrderedCommRing.zero = a := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.zero_add]

theorem rAdd_right_neg (a : α) : a ⊞ OrderedCommRing.neg a = OrderedCommRing.zero := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.add_left_neg]

theorem rMul_one (a : α) : a ⊠ OrderedCommRing.one = a := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.one_mul]

theorem rRight_distrib (a b c : α) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.left_distrib,
      OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b]

theorem rAdd_left_cancel {a b c : α} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (OrderedCommRing.add (OrderedCommRing.neg a)) h
  rw [← OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc,
      OrderedCommRing.add_left_neg, OrderedCommRing.zero_add, OrderedCommRing.zero_add] at h1
  exact h1

theorem rMul_zero (a : α) : a ⊠ OrderedCommRing.zero = OrderedCommRing.zero := by
  have h : (a ⊠ OrderedCommRing.zero) ⊞ (a ⊠ OrderedCommRing.zero) =
           (a ⊠ OrderedCommRing.zero) ⊞ OrderedCommRing.zero := by
    rw [← OrderedCommRing.left_distrib, OrderedCommRing.zero_add, rAdd_zero]
  exact rAdd_left_cancel h

theorem rZero_mul (a : α) : OrderedCommRing.zero ⊠ a = OrderedCommRing.zero := by
  rw [OrderedCommRing.mul_comm, rMul_zero]

theorem rNeg_eq_of_add_zero {a b : α} (h : a ⊞ b = OrderedCommRing.zero) :
    OrderedCommRing.neg a = b := by
  apply rAdd_left_cancel (a := a)
  rw [rAdd_right_neg, h]

theorem rNeg_zero : OrderedCommRing.neg (OrderedCommRing.zero : α) = OrderedCommRing.zero :=
  rNeg_eq_of_add_zero (OrderedCommRing.zero_add OrderedCommRing.zero)

theorem rNeg_neg (a : α) : OrderedCommRing.neg (OrderedCommRing.neg a) = a :=
  rNeg_eq_of_add_zero (OrderedCommRing.add_left_neg a)

theorem rNeg_add (a b : α) :
    OrderedCommRing.neg (a ⊞ b) = OrderedCommRing.neg a ⊞ OrderedCommRing.neg b := by
  apply rNeg_eq_of_add_zero
  calc (a ⊞ b) ⊞ (OrderedCommRing.neg a ⊞ OrderedCommRing.neg b)
      = ((a ⊞ b) ⊞ OrderedCommRing.neg a) ⊞ OrderedCommRing.neg b := by rw [← OrderedCommRing.add_assoc]
    _ = ((b ⊞ a) ⊞ OrderedCommRing.neg a) ⊞ OrderedCommRing.neg b := by rw [OrderedCommRing.add_comm a b]
    _ = (b ⊞ (a ⊞ OrderedCommRing.neg a)) ⊞ OrderedCommRing.neg b := by rw [OrderedCommRing.add_assoc b a]
    _ = (b ⊞ OrderedCommRing.zero) ⊞ OrderedCommRing.neg b := by rw [rAdd_right_neg]
    _ = b ⊞ OrderedCommRing.neg b := by rw [rAdd_zero]
    _ = OrderedCommRing.zero := rAdd_right_neg b

theorem rNeg_mul (a b : α) : OrderedCommRing.neg a ⊠ b = OrderedCommRing.neg (a ⊠ b) := by
  symm
  apply rNeg_eq_of_add_zero
  rw [← rRight_distrib, rAdd_right_neg, rZero_mul]

theorem rMul_neg (a b : α) : a ⊠ OrderedCommRing.neg b = OrderedCommRing.neg (a ⊠ b) := by
  rw [OrderedCommRing.mul_comm, rNeg_mul, OrderedCommRing.mul_comm]

theorem rAdd_four (a b c d : α) : (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc b c d,
      OrderedCommRing.add_comm b c, OrderedCommRing.add_assoc c b d, ← OrderedCommRing.add_assoc]

theorem rAdd_le_add_right {a b : α} (c : α) (h : a ≼ b) : (a ⊞ c) ≼ (b ⊞ c) := by
  rw [OrderedCommRing.add_comm a c, OrderedCommRing.add_comm b c]
  exact OrderedCommRing.add_le_add_left c h

theorem rAdd_le_add {a b c d : α} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  OrderedCommRing.le_trans (rAdd_le_add_right c h1) (OrderedCommRing.add_le_add_left b h2)

theorem rAdd_nonneg {a b : α} (ha : OrderedCommRing.zero ≼ a) (hb : OrderedCommRing.zero ≼ b) :
    OrderedCommRing.zero ≼ (a ⊞ b) := by
  have h := rAdd_le_add ha hb
  rw [OrderedCommRing.zero_add] at h
  exact h

theorem rSub_nonneg_of_le {a b : α} (h : a ≼ b) : OrderedCommRing.zero ≼ rSub b a := by
  have h1 := rAdd_le_add_right (OrderedCommRing.neg a) h
  rw [rAdd_right_neg] at h1
  exact h1

theorem rLe_of_sub_nonneg {a b : α} (h : OrderedCommRing.zero ≼ rSub b a) : a ≼ b := by
  have h1 := rAdd_le_add_right a h
  rw [OrderedCommRing.zero_add] at h1
  unfold rSub at h1
  rw [OrderedCommRing.add_assoc, OrderedCommRing.add_left_neg, rAdd_zero] at h1
  exact h1

theorem rMul_le_mul_left {a b c : α} (hc : OrderedCommRing.zero ≼ c) (hab : a ≼ b) :
    (c ⊠ a) ≼ (c ⊠ b) := by
  apply rLe_of_sub_nonneg
  have h1 := OrderedCommRing.mul_nonneg hc (rSub_nonneg_of_le hab)
  unfold rSub at h1 ⊢
  rw [OrderedCommRing.left_distrib, rMul_neg] at h1
  exact h1

theorem rMul_le_mul_right {a b c : α} (hc : OrderedCommRing.zero ≼ c) (hab : a ≼ b) :
    (a ⊠ c) ≼ (b ⊠ c) := by
  rw [OrderedCommRing.mul_comm a c, OrderedCommRing.mul_comm b c]
  exact rMul_le_mul_left hc hab

theorem rSq_nonneg (x : α) : OrderedCommRing.zero ≼ (x ⊠ x) := by
  rcases OrderedCommRing.le_total OrderedCommRing.zero x with h | h
  · exact OrderedCommRing.mul_nonneg h h
  · have hneg : OrderedCommRing.zero ≼ OrderedCommRing.neg x := by
      have h1 := rSub_nonneg_of_le h
      unfold rSub at h1
      rw [OrderedCommRing.zero_add] at h1
      exact h1
    have hmul := OrderedCommRing.mul_nonneg hneg hneg
    rw [rNeg_mul, rMul_neg, rNeg_neg] at hmul
    exact hmul

/-- Canonical ring homomorphism `Nat → α`. -/
def rNatCast : Nat → α
  | 0 => OrderedCommRing.zero
  | n + 1 => rNatCast n ⊞ OrderedCommRing.one

theorem rNatCast_add (m n : Nat) : rNatCast (α := α) (m + n) = rNatCast m ⊞ rNatCast n := by
  induction n with
  | zero => simp [rNatCast, rAdd_zero]
  | succ k ih => rw [Nat.add_succ, rNatCast, ih, rNatCast, OrderedCommRing.add_assoc]

theorem rNatCast_mul (m n : Nat) : rNatCast (α := α) (m * n) = rNatCast m ⊠ rNatCast n := by
  induction n with
  | zero => simp [rNatCast, rMul_zero]
  | succ k ih => rw [Nat.mul_succ, rNatCast_add, ih, rNatCast, OrderedCommRing.left_distrib, rMul_one]

theorem rNatCast_nonneg (n : Nat) : OrderedCommRing.zero ≼ rNatCast (α := α) n := by
  induction n with
  | zero => exact OrderedCommRing.le_refl _
  | succ k ih => exact rAdd_nonneg ih OrderedCommRing.zero_le_one

/-- Canonical ring homomorphism `Int → α`. -/
def rIntCast : Int → α
  | Int.ofNat n => rNatCast n
  | Int.negSucc n => OrderedCommRing.neg (rNatCast (n + 1))

theorem rIntCast_zero : rIntCast (α := α) 0 = OrderedCommRing.zero := rfl

theorem rIntCast_one : rIntCast (α := α) 1 = OrderedCommRing.one :=
  OrderedCommRing.zero_add OrderedCommRing.one

theorem rIntCast_neg (x : Int) : rIntCast (α := α) (-x) = OrderedCommRing.neg (rIntCast x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact rNeg_zero.symm
    | succ k => rfl
  | negSucc k =>
    change rNatCast (k + 1) = OrderedCommRing.neg (OrderedCommRing.neg (rNatCast (k + 1)))
    exact (rNeg_neg _).symm

theorem rIntCast_subNatNat (m n : Nat) :
    rIntCast (α := α) (Int.subNatNat m n) = rNatCast m ⊞ OrderedCommRing.neg (rNatCast n) := by
  unfold Int.subNatNat
  split
  · rename_i h
    have hle : n ≤ m := Nat.le_of_sub_eq_zero h
    have hmn : m = n + (m - n) := (Nat.add_sub_of_le hle).symm
    change rNatCast (m - n) = rNatCast m ⊞ OrderedCommRing.neg (rNatCast n)
    calc rNatCast (α := α) (m - n)
        = rNatCast (m - n) ⊞ OrderedCommRing.zero := (rAdd_zero _).symm
      _ = rNatCast (m - n) ⊞ (rNatCast n ⊞ OrderedCommRing.neg (rNatCast n)) := by rw [rAdd_right_neg]
      _ = (rNatCast (m - n) ⊞ rNatCast n) ⊞ OrderedCommRing.neg (rNatCast n) := by rw [← OrderedCommRing.add_assoc]
      _ = (rNatCast n ⊞ rNatCast (m - n)) ⊞ OrderedCommRing.neg (rNatCast n) := by rw [OrderedCommRing.add_comm (rNatCast (m - n))]
      _ = rNatCast (n + (m - n)) ⊞ OrderedCommRing.neg (rNatCast n) := by rw [← rNatCast_add]
      _ = rNatCast m ⊞ OrderedCommRing.neg (rNatCast n) := by rw [← hmn]
  · rename_i k _
    have hnm : n = m + (k + 1) := by omega
    change OrderedCommRing.neg (rNatCast (k + 1)) = rNatCast m ⊞ OrderedCommRing.neg (rNatCast n)
    calc OrderedCommRing.neg (rNatCast (α := α) (k + 1))
        = OrderedCommRing.zero ⊞ OrderedCommRing.neg (rNatCast (k + 1)) := (OrderedCommRing.zero_add _).symm
      _ = (rNatCast m ⊞ OrderedCommRing.neg (rNatCast m)) ⊞ OrderedCommRing.neg (rNatCast (k + 1)) := by rw [rAdd_right_neg]
      _ = rNatCast m ⊞ (OrderedCommRing.neg (rNatCast m) ⊞ OrderedCommRing.neg (rNatCast (k + 1))) := by rw [OrderedCommRing.add_assoc]
      _ = rNatCast m ⊞ OrderedCommRing.neg (rNatCast m ⊞ rNatCast (k + 1)) := by rw [← rNeg_add]
      _ = rNatCast m ⊞ OrderedCommRing.neg (rNatCast (m + (k + 1))) := by rw [← rNatCast_add]
      _ = rNatCast m ⊞ OrderedCommRing.neg (rNatCast n) := by rw [← hnm]

theorem rIntCast_add (x y : Int) : rIntCast (α := α) (x + y) = rIntCast x ⊞ rIntCast y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact rNatCast_add m n
    | negSucc n => exact rIntCast_subNatNat m (n + 1)
  | negSucc m =>
    cases y with
    | ofNat n =>
      rw [OrderedCommRing.add_comm]
      exact rIntCast_subNatNat n (m + 1)
    | negSucc n =>
      have hsum : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := rfl
      have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hsum]
      change OrderedCommRing.neg (rNatCast (α := α) (m + n + 1 + 1)) =
        OrderedCommRing.neg (rNatCast (m + 1)) ⊞ OrderedCommRing.neg (rNatCast (n + 1))
      rw [hnat, rNatCast_add, rNeg_add]

theorem rIntCast_sub (x y : Int) : rIntCast (α := α) (x - y) = rSub (rIntCast x) (rIntCast y) := by
  rw [Int.sub_eq_add_neg, rIntCast_add, rIntCast_neg]; rfl

theorem rIntCast_mul (x y : Int) : rIntCast (α := α) (x * y) = rIntCast x ⊠ rIntCast y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact rNatCast_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by
        rw [Int.negSucc_eq, Int.mul_neg]; rfl
      rw [h, rIntCast_neg]
      change OrderedCommRing.neg (rNatCast (m * (n + 1))) = rNatCast m ⊠ OrderedCommRing.neg (rNatCast (n + 1))
      rw [rNatCast_mul, rMul_neg]
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
        rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [h, rIntCast_neg]
      change OrderedCommRing.neg (rNatCast ((m + 1) * n)) = OrderedCommRing.neg (rNatCast (m + 1)) ⊠ rNatCast n
      rw [rNatCast_mul, rNeg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul, Int.mul_neg, Int.neg_neg]; rfl
      rw [h]
      change rNatCast ((m + 1) * (n + 1)) = OrderedCommRing.neg (rNatCast (m + 1)) ⊠ OrderedCommRing.neg (rNatCast (n + 1))
      rw [rNatCast_mul, rNeg_mul, rMul_neg, rNeg_neg]

theorem rIntCast_nonneg {x : Int} (hx : 0 ≤ x) : OrderedCommRing.zero ≼ rIntCast (α := α) x := by
  cases x with
  | ofNat n => exact rNatCast_nonneg n
  | negSucc n => omega

theorem rIntCast_le {x y : Int} (h : x ≤ y) : rIntCast (α := α) x ≼ rIntCast (α := α) y := by
  apply rLe_of_sub_nonneg
  rw [← rIntCast_sub]
  exact rIntCast_nonneg (by omega)

/-- Finite sums over `Fin k` in any `OrderedCommRing α`. -/
def sumRing : ∀ {k : Nat}, (Fin k → α) → α
  | 0, _ => OrderedCommRing.zero
  | _ + 1, f => sumRing (fun i => f i.castSucc) ⊞ f (Fin.last _)

theorem sumRing_zero {k : Nat} : sumRing (α := α) (k := k) (fun _ => OrderedCommRing.zero) = OrderedCommRing.zero := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [sumRing, ih, rAdd_zero]

theorem sumRing_congr {k : Nat} {f g : Fin k → α} (h : ∀ i, f i = g i) :
    sumRing f = sumRing g := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [sumRing]; rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem sumRing_add {k : Nat} (f g : Fin k → α) :
    sumRing (fun i => f i ⊞ g i) = sumRing f ⊞ sumRing g := by
  induction k with
  | zero => simp only [sumRing, rAdd_zero]
  | succ m ih => simp only [sumRing, ih]; exact rAdd_four _ _ _ _

theorem sumRing_mul_left {k : Nat} (c : α) (f : Fin k → α) :
    sumRing (fun i => c ⊠ f i) = c ⊠ sumRing f := by
  induction k with
  | zero => simp only [sumRing, rMul_zero]
  | succ m ih => simp only [sumRing, ih, OrderedCommRing.left_distrib]

theorem sumRing_mul_right {k : Nat} (f : Fin k → α) (c : α) :
    sumRing (fun i => f i ⊠ c) = sumRing f ⊠ c := by
  induction k with
  | zero => simp only [sumRing, rZero_mul]
  | succ m ih => simp only [sumRing, ih, rRight_distrib]

theorem sumRing_le {k : Nat} {f g : Fin k → α} (h : ∀ i, f i ≼ g i) :
    sumRing f ≼ sumRing g := by
  induction k with
  | zero => exact OrderedCommRing.le_refl _
  | succ m ih => exact rAdd_le_add (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem sumRing_nonneg {k : Nat} {f : Fin k → α} (h : ∀ i, OrderedCommRing.zero ≼ f i) :
    OrderedCommRing.zero ≼ sumRing f := by
  rw [← sumRing_zero (α := α) (k := k)]
  exact sumRing_le h

theorem sumRing_swap {m n : Nat} (M : Fin m → Fin n → α) :
    sumRing (fun j => sumRing (fun i => M j i)) = sumRing (fun i => sumRing (fun j => M j i)) := by
  induction m with
  | zero => simp only [sumRing, sumRing_zero]
  | succ k ih => simp only [sumRing, ih]; rw [← sumRing_add]

theorem rIntCast_sumInt {k : Nat} (f : Fin k → Int) :
    rIntCast (α := α) (sumInt f) = sumRing (fun i => rIntCast (f i)) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [sumInt, sumRing, rIntCast_add, ih]

end OrderedRingTheory

instance : OrderedCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  le_total := fun a b => by
    by_cases h : a ≤ b
    · exact Or.inl h
    · exact Or.inr (by omega)
  add_le_add_left := fun c h => by omega
  mul_nonneg := fun ha hb => int_mul_nonneg ha hb
  zero_le_one := by decide

theorem rIntCast_Int (x : Int) : rIntCast (α := Int) x = x := by
  have hnat : ∀ n : Nat, rNatCast (α := Int) n = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      change rNatCast (α := Int) k + 1 = ((k + 1 : Nat) : Int)
      rw [ih]; omega
  cases x with
  | ofNat n => exact hnat n
  | negSucc n =>
    change -(rNatCast (α := Int) (n + 1)) = Int.negSucc n
    rw [hnat (n + 1), Int.negSucc_eq]; omega

theorem sumRing_Int {k : Nat} (f : Fin k → Int) : sumRing (α := Int) f = sumInt f := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [sumRing, sumInt, ih]; rfl

-- ============================================================================
-- 3. KERNEL FAMILY (a): EXACT INTEGER / RATIONAL FARKAS DUALITY REFUTATION
-- ============================================================================

/-- Universal Exact Farkas LP Infeasibility Refutation over `Int` (cleared rationals).
    Certifies FMM substitution LP bounds, Delsarte coding LP bounds, and additive LP bounds in O(1). -/
theorem farkas_refutation {m n : Nat}
    (A : Fin m → Fin n → Int) (b : Fin m → Int)
    (w : Fin m → Int) (x : Fin n → Int) (c r : Int)
    (hw : ∀ j : Fin m, 0 ≤ w j)
    (hx : ∀ i : Fin n, 0 ≤ x i)
    (hc : 0 ≤ c)
    (hsum_x : sumInt x ≤ r)
    (hprimal : ∀ j : Fin m, b j ≤ sumInt (fun i => A j i * x i))
    (hdual_col : ∀ i : Fin n, sumInt (fun j => w j * A j i) ≤ c)
    (hstrict : c * r < sumInt (fun j => w j * b j)) :
    False := by
  have h1 : sumInt (fun j => w j * b j) ≤
            sumInt (fun j => sumInt (fun i => w j * (A j i * x i))) := by
    apply sumInt_le; intro j
    have hm := int_mul_le_mul_left (hw j) (hprimal j)
    rw [← sumInt_mul_left] at hm
    exact hm
  have h2 : sumInt (fun j => sumInt (fun i => w j * (A j i * x i))) =
            sumInt (fun i => sumInt (fun j => w j * A j i) * x i) := by
    rw [sumInt_swap]
    apply sumInt_congr; intro i
    rw [← sumInt_mul_right]
    apply sumInt_congr; intro j
    exact (Int.mul_assoc (w j) (A j i) (x i)).symm
  have h3 : sumInt (fun i => sumInt (fun j => w j * A j i) * x i) ≤ c * sumInt x := by
    rw [← sumInt_mul_left]
    apply sumInt_le; intro i
    exact int_mul_le_mul_right (hx i) (hdual_col i)
  have h4 : c * sumInt x ≤ c * r := int_mul_le_mul_left hc hsum_x
  omega

/-- Convenience wrapper for natural-number primal counts `x : Fin n → Nat` (e.g. multiset counts). -/
theorem farkas_nat_refutation {m n : Nat}
    (A : Fin m → Fin n → Int) (b : Fin m → Int)
    (w : Fin m → Int) (x : Fin n → Nat) (c : Int) (r : Nat)
    (hw : ∀ j : Fin m, 0 ≤ w j)
    (hc : 0 ≤ c)
    (hsum_x : sumInt (fun i => (x i : Int)) ≤ (r : Int))
    (hprimal : ∀ j : Fin m, b j ≤ sumInt (fun i => A j i * (x i : Int)))
    (hdual_col : ∀ i : Fin n, sumInt (fun j => w j * A j i) ≤ c)
    (hstrict : c * (r : Int) < sumInt (fun j => w j * b j)) :
    False :=
  farkas_refutation A b w (fun i => (x i : Int)) c (r : Int) hw
    (fun i => Int.natCast_nonneg (x i)) hc hsum_x hprimal hdual_col hstrict

/-- General OrderedCommRing Farkas LP Upper Bound:
    for `x_i >= 0` with `sum_i A_{j,i} x_i <= b_j` and dual `w_j >= 0` with `obj_i <= sum_j w_j A_{j,i}`,
    `sum_i obj_i x_i <= sum_j w_j b_j` over ANY `OrderedCommRing α` (Z, Q, R)! -/
theorem farkas_upper_bound {α : Type u} [OrderedCommRing α] {m n : Nat}
    (A : Fin m → Fin n → Int) (b : Fin m → Int) (obj : Fin n → Int)
    (w : Fin m → Int) (x : Fin n → α)
    (hw : ∀ j : Fin m, 0 ≤ w j)
    (hx : ∀ i : Fin n, OrderedCommRing.le OrderedCommRing.zero (x i))
    (hprimal : ∀ j : Fin m,
      OrderedCommRing.le (sumRing (fun i => OrderedCommRing.mul (rIntCast (A j i)) (x i))) (rIntCast (b j)))
    (hdual : ∀ i : Fin n, obj i ≤ sumInt (fun j => w j * A j i)) :
    OrderedCommRing.le
      (sumRing (fun i => OrderedCommRing.mul (rIntCast (obj i)) (x i)))
      (rIntCast (sumInt (fun j => w j * b j))) := by
  have h1 : OrderedCommRing.le
      (sumRing (fun i => OrderedCommRing.mul (rIntCast (obj i)) (x i)))
      (sumRing (fun i => OrderedCommRing.mul (rIntCast (sumInt (fun j => w j * A j i))) (x i))) := by
    apply sumRing_le; intro i
    exact rMul_le_mul_right (hx i) (rIntCast_le (hdual i))
  have h2 : sumRing (fun i => OrderedCommRing.mul (rIntCast (sumInt (fun j => w j * A j i))) (x i)) =
            sumRing (fun j => OrderedCommRing.mul (rIntCast (w j))
              (sumRing (fun i => OrderedCommRing.mul (rIntCast (A j i)) (x i)))) := by
    have hL : sumRing (fun i => OrderedCommRing.mul (rIntCast (sumInt (fun j => w j * A j i))) (x i)) =
              sumRing (fun i => sumRing (fun j => OrderedCommRing.mul (rIntCast (w j))
                (OrderedCommRing.mul (rIntCast (A j i)) (x i)))) := by
      apply sumRing_congr; intro i
      rw [rIntCast_sumInt, ← sumRing_mul_right]
      apply sumRing_congr; intro j
      rw [rIntCast_mul, OrderedCommRing.mul_assoc]
    rw [hL, sumRing_swap]
    apply sumRing_congr; intro j
    rw [sumRing_mul_left]
  have h3 : OrderedCommRing.le
      (sumRing (fun j => OrderedCommRing.mul (rIntCast (w j))
        (sumRing (fun i => OrderedCommRing.mul (rIntCast (A j i)) (x i)))))
      (rIntCast (sumInt (fun j => w j * b j))) := by
    rw [rIntCast_sumInt]
    apply sumRing_le; intro j
    rw [rIntCast_mul]
    exact rMul_le_mul_left (rIntCast_nonneg (hw j)) (hprimal j)
  rw [h2] at h1
  exact OrderedCommRing.le_trans h1 h3

/-- Kernel-decidable Boolean verifier for exact integer Farkas refutation certificates. -/
def checkFarkas (m n : Nat) (A : Fin m → Fin n → Int) (b : Fin m → Int)
    (w : Fin m → Int) (c r : Int) : Bool :=
  decide (0 ≤ c) &&
  allFin m (fun j => decide (0 ≤ w j)) &&
  allFin n (fun i => decide (sumInt (fun j => w j * A j i) ≤ c)) &&
  decide (c * r < sumInt (fun j => w j * b j))

theorem checkFarkas_sound {m n : Nat}
    (A : Fin m → Fin n → Int) (b : Fin m → Int)
    (w : Fin m → Int) (c r : Int)
    (hchk : checkFarkas m n A b w c r = true)
    (x : Fin n → Int)
    (hx : ∀ i : Fin n, 0 ≤ x i)
    (hsum_x : sumInt x ≤ r)
    (hprimal : ∀ j : Fin m, b j ≤ sumInt (fun i => A j i * x i)) :
    False := by
  simp only [checkFarkas, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hc, hw_b⟩, hcol_b⟩, hstrict⟩
  have hw : ∀ j : Fin m, 0 ≤ w j := fun j =>
    of_decide_eq_true ((allFin_true_iff.mp hw_b) j)
  have hcol : ∀ i : Fin n, sumInt (fun j => w j * A j i) ≤ c := fun i =>
    of_decide_eq_true ((allFin_true_iff.mp hcol_b) i)
  exact farkas_refutation A b w x c r hw hx hc hsum_x hprimal hcol hstrict

-- ============================================================================
-- 4. KERNEL FAMILY (b): EXACT LDL^T POSITIVSTELLENSATZ / FLAG-ALGEBRA / SDP
-- ============================================================================

/-- Exact integer LDL^T quadratic form: `sum_k D_k * (sum_j L_{j,k} * x_j)^2`. -/
def evalLdltInt {d r : Nat} (D : Fin r → Int) (L : Fin d → Fin r → Int) (x : Fin d → Int) : Int :=
  sumInt (fun k => D k * (sumInt (fun j => L j k * x j) * sumInt (fun j => L j k * x j)))

/-- Exact OrderedCommRing LDL^T quadratic form: `sum_k D_k * (sum_j L_{j,k} * x_j)^2`. -/
def evalLdltRing {α : Type u} [OrderedCommRing α] {d r : Nat}
    (D : Fin r → Int) (L : Fin d → Fin r → Int) (x : Fin d → α) : α :=
  sumRing (fun k => OrderedCommRing.mul (rIntCast (D k))
    (OrderedCommRing.mul
      (sumRing (fun j => OrderedCommRing.mul (rIntCast (L j k)) (x j)))
      (sumRing (fun j => OrderedCommRing.mul (rIntCast (L j k)) (x j)))))

/-- Exact LDL^T Sum-of-Squares Nonnegativity over `Int`. -/
theorem ldlt_sos_nonneg {d r : Nat}
    (D : Fin r → Int) (L : Fin d → Fin r → Int) (x : Fin d → Int)
    (hD : ∀ k : Fin r, 0 ≤ D k) :
    0 ≤ evalLdltInt D L x := by
  apply sumInt_nonneg; intro k
  exact int_mul_nonneg (hD k) (int_sq_nonneg _)

/-- Exact LDL^T Sum-of-Squares Nonnegativity over ANY `OrderedCommRing α` (Z, Q, R). -/
theorem ldlt_sos_nonneg_ring {α : Type u} [OrderedCommRing α] {d r : Nat}
    (D : Fin r → Int) (L : Fin d → Fin r → Int) (x : Fin d → α)
    (hD : ∀ k : Fin r, 0 ≤ D k) :
    OrderedCommRing.le OrderedCommRing.zero (evalLdltRing D L x) := by
  apply sumRing_nonneg; intro k
  exact OrderedCommRing.mul_nonneg (rIntCast_nonneg (hD k)) (rSq_nonneg _)

/-- Exact Matrix-Trace LDL^T / Gram Positivstellensatz Identity over ANY `OrderedCommRing α`:
    `Tr((L D L^T) (V diag(u) V^T)) = sum_k D_k * sum_c u_c * (L^T V)_{k,c}^2`. -/
theorem ldlt_gram_trace_eq {α : Type u} [OrderedCommRing α] {d r s : Nat}
    (D : Fin r → Int) (L : Fin d → Fin r → Int)
    (u : Fin s → α) (V : Fin d → Fin s → α) :
    sumRing (fun i : Fin d => sumRing (fun j : Fin d =>
      OrderedCommRing.mul
        (rIntCast (sumInt (fun k : Fin r => D k * L i k * L j k)))
        (sumRing (fun c : Fin s =>
          OrderedCommRing.mul (u c) (OrderedCommRing.mul (V i c) (V j c)))))) =
    sumRing (fun k : Fin r => OrderedCommRing.mul (rIntCast (D k))
      (sumRing (fun c : Fin s => OrderedCommRing.mul (u c)
        (OrderedCommRing.mul
          (sumRing (fun i : Fin d => OrderedCommRing.mul (rIntCast (L i k)) (V i c)))
          (sumRing (fun j : Fin d => OrderedCommRing.mul (rIntCast (L j k)) (V j c))))))) := by
  let M : Fin d → Fin d → Fin r → Fin s → α := fun i j k c =>
    OrderedCommRing.mul (rIntCast (D k))
      (OrderedCommRing.mul (u c)
        (OrderedCommRing.mul
          (OrderedCommRing.mul (rIntCast (L i k)) (V i c))
          (OrderedCommRing.mul (rIntCast (L j k)) (V j c))))
  have hterm : ∀ i j k c,
      OrderedCommRing.mul
        (rIntCast (D k * L i k * L j k))
        (OrderedCommRing.mul (u c) (OrderedCommRing.mul (V i c) (V j c))) = M i j k c := by
    intro i j k c
    simp only [M, rIntCast_mul]
    have h1 : OrderedCommRing.mul
        (OrderedCommRing.mul (OrderedCommRing.mul (rIntCast (α := α) (D k)) (rIntCast (L i k))) (rIntCast (L j k)))
        (OrderedCommRing.mul (u c) (OrderedCommRing.mul (V i c) (V j c))) =
      OrderedCommRing.mul (rIntCast (α := α) (D k))
        (OrderedCommRing.mul (OrderedCommRing.mul (rIntCast (L i k)) (rIntCast (L j k)))
          (OrderedCommRing.mul (u c) (OrderedCommRing.mul (V i c) (V j c)))) := by
      rw [OrderedCommRing.mul_assoc (rIntCast (D k)), OrderedCommRing.mul_assoc (rIntCast (D k))]
    rw [h1]; congr 1
    rw [OrderedCommRing.mul_comm (OrderedCommRing.mul (rIntCast (L i k)) (rIntCast (L j k))),
        OrderedCommRing.mul_assoc (u c)]
    congr 1
    rw [OrderedCommRing.mul_comm (OrderedCommRing.mul (V i c) (V j c)),
        OrderedCommRing.mul_assoc (rIntCast (L i k)),
        ← OrderedCommRing.mul_assoc (rIntCast (L j k)) (V i c),
        OrderedCommRing.mul_comm (rIntCast (L j k)) (V i c),
        OrderedCommRing.mul_assoc (V i c),
        ← OrderedCommRing.mul_assoc (rIntCast (L i k))]
  have hLHS :
      sumRing (fun i : Fin d => sumRing (fun j : Fin d =>
        OrderedCommRing.mul
          (rIntCast (sumInt (fun k : Fin r => D k * L i k * L j k)))
          (sumRing (fun c : Fin s =>
            OrderedCommRing.mul (u c) (OrderedCommRing.mul (V i c) (V j c)))))) =
      sumRing (fun i => sumRing (fun j => sumRing (fun k => sumRing (fun c => M i j k c)))) := by
    apply sumRing_congr; intro i
    apply sumRing_congr; intro j
    rw [rIntCast_sumInt, ← sumRing_mul_right]
    apply sumRing_congr; intro k
    rw [← sumRing_mul_left]
    apply sumRing_congr; intro c
    exact hterm i j k c
  have hRHS :
      sumRing (fun k : Fin r => OrderedCommRing.mul (rIntCast (D k))
        (sumRing (fun c : Fin s => OrderedCommRing.mul (u c)
          (OrderedCommRing.mul
            (sumRing (fun i : Fin d => OrderedCommRing.mul (rIntCast (L i k)) (V i c)))
            (sumRing (fun j : Fin d => OrderedCommRing.mul (rIntCast (L j k)) (V j c))))))) =
      sumRing (fun k => sumRing (fun c => sumRing (fun i => sumRing (fun j => M i j k c)))) := by
    apply sumRing_congr; intro k
    rw [← sumRing_mul_left]
    apply sumRing_congr; intro c
    rw [← sumRing_mul_right (fun i : Fin d => OrderedCommRing.mul (rIntCast (L i k)) (V i c)),
        ← sumRing_mul_left (u c), ← sumRing_mul_left (rIntCast (D k))]
    apply sumRing_congr; intro i
    rw [← sumRing_mul_left (OrderedCommRing.mul (rIntCast (L i k)) (V i c)),
        ← sumRing_mul_left (u c), ← sumRing_mul_left (rIntCast (D k))]
  rw [hLHS, hRHS]
  -- Swap sums (i, j, k, c) -> (k, c, i, j)
  have s1 : sumRing (fun i => sumRing (fun j => sumRing (fun k => sumRing (fun c => M i j k c)))) =
            sumRing (fun i => sumRing (fun k => sumRing (fun j => sumRing (fun c => M i j k c)))) := by
    apply sumRing_congr; intro i; exact sumRing_swap _
  rw [s1, sumRing_swap]
  apply sumRing_congr; intro k
  have s2 : sumRing (fun i => sumRing (fun j => sumRing (fun c => M i j k c))) =
            sumRing (fun i => sumRing (fun c => sumRing (fun j => M i j k c))) := by
    apply sumRing_congr; intro i; exact sumRing_swap _
  rw [s2, sumRing_swap]

/-- Exact Matrix-Trace LDL^T / Gram Positivstellensatz Nonnegativity:
    `Tr((L D L^T) (V diag(u) V^T)) >= 0` whenever `D_k >= 0` and `u_c >= 0`! -/
theorem ldlt_gram_trace_nonneg {α : Type u} [OrderedCommRing α] {d r s : Nat}
    (D : Fin r → Int) (L : Fin d → Fin r → Int)
    (u : Fin s → α) (V : Fin d → Fin s → α)
    (hD : ∀ k : Fin r, 0 ≤ D k)
    (hu : ∀ c : Fin s, OrderedCommRing.le OrderedCommRing.zero (u c)) :
    OrderedCommRing.le OrderedCommRing.zero
      (sumRing (fun i : Fin d => sumRing (fun j : Fin d =>
        OrderedCommRing.mul
          (rIntCast (sumInt (fun k : Fin r => D k * L i k * L j k)))
          (sumRing (fun c : Fin s =>
            OrderedCommRing.mul (u c) (OrderedCommRing.mul (V i c) (V j c))))))) := by
  rw [ldlt_gram_trace_eq]
  apply sumRing_nonneg; intro k
  apply OrderedCommRing.mul_nonneg (rIntCast_nonneg (hD k))
  apply sumRing_nonneg; intro c
  exact OrderedCommRing.mul_nonneg (hu c) (rSq_nonneg _)

/-- Vector-form LDL^T SOS block for Flag-Algebra / SDP certificates. -/
structure LdltVecBlock (G : Nat) where
  dim  : Nat
  rank : Nat
  D    : Fin rank → Int
  L    : Fin dim → Fin rank → Int
  v    : Fin G → Fin dim → Int

def sumBlockVec {G : Nat} : List (LdltVecBlock G) → Fin G → Int
  | [], _ => 0
  | b :: bs, g => evalLdltInt b.D b.L (b.v g) + sumBlockVec bs g

theorem sumBlockVec_nonneg {G : Nat} : ∀ (blocks : List (LdltVecBlock G)) (g : Fin G),
    (∀ b ∈ blocks, ∀ k : Fin b.rank, 0 ≤ b.D k) →
    0 ≤ sumBlockVec blocks g
  | [], _, _ => Int.le_refl 0
  | b :: bs, g, hD => by
    simp only [sumBlockVec]
    have hb : 0 ≤ evalLdltInt b.D b.L (b.v g) :=
      ldlt_sos_nonneg b.D b.L (b.v g) (hD b (List.mem_cons_self ..))
    have hbs : 0 ≤ sumBlockVec bs g :=
      sumBlockVec_nonneg bs g (fun b' hb' => hD b' (List.mem_cons_of_mem _ hb'))
    omega

/-- FLAG-ALGEBRA / SOS UPPER BOUND THEOREM (Any `OrderedCommRing α`: Z, Q, R!):
    For any nonnegative density vector `p : Fin G → α`, if `D_{b,k} >= 0` for every block `b`
    and for EVERY basis element `g : Fin G`,
      `sum_b (sum_k D_{b,k} * (L_b^T v_{b,g})_k^2) <= B * denom - obj_g`,
    then `sum_g p_g * obj_g <= (B * denom) * sum_g p_g`! -/
theorem flag_sdp_upper_bound {α : Type u} [OrderedCommRing α] {G : Nat}
    (B denom : Int) (obj : Fin G → Int)
    (blocks : List (LdltVecBlock G))
    (hD : ∀ b ∈ blocks, ∀ k : Fin b.rank, 0 ≤ b.D k)
    (hslack : ∀ g : Fin G, sumBlockVec blocks g ≤ B * denom - obj g)
    (p : Fin G → α)
    (hp : ∀ g : Fin G, OrderedCommRing.le OrderedCommRing.zero (p g)) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (obj g))))
      (OrderedCommRing.mul (rIntCast (B * denom)) (sumRing p)) := by
  rw [← sumRing_mul_left]
  apply sumRing_le; intro g
  rw [OrderedCommRing.mul_comm (rIntCast (B * denom)) (p g)]
  have hnn := sumBlockVec_nonneg blocks g hD
  have hle : obj g ≤ B * denom := by have := hslack g; omega
  exact rMul_le_mul_left (hp g) (rIntCast_le hle)

/-- Normalized Flag-Algebra corollary when `sum_g p_g = 1`. -/
theorem flag_sdp_upper_bound_unit {α : Type u} [OrderedCommRing α] {G : Nat}
    (B denom : Int) (obj : Fin G → Int)
    (blocks : List (LdltVecBlock G))
    (hD : ∀ b ∈ blocks, ∀ k : Fin b.rank, 0 ≤ b.D k)
    (hslack : ∀ g : Fin G, sumBlockVec blocks g ≤ B * denom - obj g)
    (p : Fin G → α)
    (hp : ∀ g : Fin G, OrderedCommRing.le OrderedCommRing.zero (p g))
    (hunit : sumRing p = OrderedCommRing.one) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (obj g))))
      (rIntCast (B * denom)) := by
  have h := flag_sdp_upper_bound B denom obj blocks hD hslack p hp
  rw [hunit, rMul_one] at h
  exact h

/-- Concrete `Int` specialization of `flag_sdp_upper_bound`. -/
theorem flag_sdp_upper_bound_int {G : Nat}
    (B denom : Int) (obj : Fin G → Int)
    (blocks : List (LdltVecBlock G))
    (hD : ∀ b ∈ blocks, ∀ k : Fin b.rank, 0 ≤ b.D k)
    (hslack : ∀ g : Fin G, sumBlockVec blocks g ≤ B * denom - obj g)
    (p : Fin G → Int)
    (hp : ∀ g : Fin G, 0 ≤ p g) :
    sumInt (fun g => p g * obj g) ≤ (B * denom) * sumInt p := by
  have h := flag_sdp_upper_bound (α := Int) B denom obj blocks hD hslack p hp
  simp only [sumRing_Int, rIntCast_Int] at h
  exact h

/-- Kernel-decidable Boolean checker for `flag_sdp_upper_bound` certificates. -/
def checkBlocksD {G : Nat} : List (LdltVecBlock G) → Bool
  | [] => true
  | b :: bs => allFin b.rank (fun k => decide (0 ≤ b.D k)) && checkBlocksD bs

theorem checkBlocksD_sound {G : Nat} : ∀ (blocks : List (LdltVecBlock G)),
    checkBlocksD blocks = true → ∀ b ∈ blocks, ∀ k : Fin b.rank, 0 ≤ b.D k
  | [], _, _, hmem => nomatch hmem
  | b :: bs, hchk, b', hmem => by
    simp only [checkBlocksD, Bool.and_eq_true] at hchk
    cases hmem with
    | head => intro k; exact of_decide_eq_true ((allFin_true_iff.mp hchk.1) k)
    | tail _ htl => exact checkBlocksD_sound bs hchk.2 b' htl

def checkFlagSdp (G : Nat) (B denom : Int) (obj : Fin G → Int)
    (blocks : List (LdltVecBlock G)) : Bool :=
  checkBlocksD blocks &&
  allFin G (fun g => decide (sumBlockVec blocks g ≤ B * denom - obj g))

theorem checkFlagSdp_sound {α : Type u} [OrderedCommRing α] {G : Nat}
    (B denom : Int) (obj : Fin G → Int) (blocks : List (LdltVecBlock G))
    (hchk : checkFlagSdp G B denom obj blocks = true)
    (p : Fin G → α)
    (hp : ∀ g : Fin G, OrderedCommRing.le OrderedCommRing.zero (p g)) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (obj g))))
      (OrderedCommRing.mul (rIntCast (B * denom)) (sumRing p)) := by
  simp only [checkFlagSdp, Bool.and_eq_true] at hchk
  exact flag_sdp_upper_bound B denom obj blocks
    (checkBlocksD_sound blocks hchk.1)
    (fun g => of_decide_eq_true ((allFin_true_iff.mp hchk.2) g))
    p hp

-- Full Matrix-Trace Multi-Block SDP Kernel (Razborov Multi-Labeling Flag Algebras + Terwilliger/Schrijver SDPs)

/-- Matrix-trace LDL^T SDP block: dual `Q = L D L^T` paired against basis matrices `A_g`. -/
structure LdltMatBlock (G : Nat) where
  dim  : Nat
  rank : Nat
  D    : Fin rank → Int
  L    : Fin dim → Fin rank → Int
  A    : Fin G → Fin dim → Fin dim → Int

/-- Entry `(i, j)` of the exact PSD matrix `Q = L D L^T`. -/
def matBlockQ {G : Nat} (b : LdltMatBlock G) (i j : Fin b.dim) : Int :=
  sumInt (fun k => b.D k * b.L i k * b.L j k)

/-- Exact trace inner product `Tr(Q * A_g)`. -/
def matBlockTrace {G : Nat} (b : LdltMatBlock G) (g : Fin G) : Int :=
  sumInt (fun i => sumInt (fun j => matBlockQ b i j * b.A g i j))

def sumMatBlockTrace {G : Nat} : List (LdltMatBlock G) → Fin G → Int
  | [], _ => 0
  | b :: bs, g => matBlockTrace b g + sumMatBlockTrace bs g

/-- Witness that the linear combination `sum_g p_g * A_g` is PSD via Gram factorization `V diag(u) V^T`. -/
def IsGramPSD {α : Type u} [OrderedCommRing α] {G : Nat}
    (b : LdltMatBlock G) (p : Fin G → α) : Prop :=
  ∃ (s : Nat) (u : Fin s → α) (V : Fin b.dim → Fin s → α),
    (∀ c : Fin s, OrderedCommRing.le OrderedCommRing.zero (u c)) ∧
    (∀ i j : Fin b.dim,
      sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (b.A g i j))) =
      sumRing (fun c => OrderedCommRing.mul (u c) (OrderedCommRing.mul (V i c) (V j c))))

theorem matBlockTrace_weighted_nonneg {α : Type u} [OrderedCommRing α] {G : Nat}
    (b : LdltMatBlock G) (p : Fin G → α)
    (hD : ∀ k : Fin b.rank, 0 ≤ b.D k)
    (hgram : IsGramPSD b p) :
    OrderedCommRing.le OrderedCommRing.zero
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (matBlockTrace b g)))) := by
  rcases hgram with ⟨s, u, V, hu, hV⟩
  have hrewrite :
      sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (matBlockTrace b g))) =
      sumRing (fun i : Fin b.dim => sumRing (fun j : Fin b.dim =>
        OrderedCommRing.mul (rIntCast (matBlockQ b i j))
          (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (b.A g i j)))))) := by
    have h1 : sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (matBlockTrace b g))) =
              sumRing (fun g => sumRing (fun i => sumRing (fun j =>
                OrderedCommRing.mul (rIntCast (matBlockQ b i j))
                  (OrderedCommRing.mul (p g) (rIntCast (b.A g i j)))))) := by
      apply sumRing_congr; intro g
      simp only [matBlockTrace, rIntCast_sumInt]
      rw [← sumRing_mul_left]
      apply sumRing_congr; intro i
      rw [← sumRing_mul_left]
      apply sumRing_congr; intro j
      rw [rIntCast_mul, ← OrderedCommRing.mul_assoc,
          OrderedCommRing.mul_comm (p g) (rIntCast (matBlockQ b i j)),
          OrderedCommRing.mul_assoc]
    rw [h1, sumRing_swap]
    apply sumRing_congr; intro i
    rw [sumRing_swap]
    apply sumRing_congr; intro j
    rw [sumRing_mul_left]
  rw [hrewrite]
  have hsub :
      sumRing (fun i : Fin b.dim => sumRing (fun j : Fin b.dim =>
        OrderedCommRing.mul (rIntCast (matBlockQ b i j))
          (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (b.A g i j)))))) =
      sumRing (fun i : Fin b.dim => sumRing (fun j : Fin b.dim =>
        OrderedCommRing.mul (rIntCast (matBlockQ b i j))
          (sumRing (fun c => OrderedCommRing.mul (u c) (OrderedCommRing.mul (V i c) (V j c)))))) := by
    apply sumRing_congr; intro i
    apply sumRing_congr; intro j
    rw [hV i j]
  rw [hsub]
  exact ldlt_gram_trace_nonneg b.D b.L u V hD hu

theorem sumMatBlockTrace_weighted_nonneg {α : Type u} [OrderedCommRing α] {G : Nat} :
    ∀ (blocks : List (LdltMatBlock G)) (p : Fin G → α),
      (∀ b ∈ blocks, ∀ k : Fin b.rank, 0 ≤ b.D k) →
      (∀ b ∈ blocks, IsGramPSD b p) →
      OrderedCommRing.le OrderedCommRing.zero
        (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (sumMatBlockTrace blocks g))))
  | [], p, _, _ => by
    simp only [sumMatBlockTrace]
    have h0 : sumRing (fun g : Fin G => OrderedCommRing.mul (p g) (rIntCast (α := α) 0)) =
              OrderedCommRing.zero := by
      rw [← sumRing_zero (α := α) (k := G)]
      apply sumRing_congr; intro g; exact rMul_zero _
    rw [h0]
    exact OrderedCommRing.le_refl _
  | b :: bs, p, hD, hgram => by
    have hsplit :
        sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (sumMatBlockTrace (b :: bs) g))) =
        OrderedCommRing.add
          (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (matBlockTrace b g))))
          (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (sumMatBlockTrace bs g)))) := by
      rw [← sumRing_add]
      apply sumRing_congr; intro g
      simp only [sumMatBlockTrace, rIntCast_add, OrderedCommRing.left_distrib]
    rw [hsplit]
    exact rAdd_nonneg
      (matBlockTrace_weighted_nonneg b p (hD b (List.mem_cons_self ..)) (hgram b (List.mem_cons_self ..)))
      (sumMatBlockTrace_weighted_nonneg bs p
        (fun b' hb' => hD b' (List.mem_cons_of_mem _ hb'))
        (fun b' hb' => hgram b' (List.mem_cons_of_mem _ hb')))

/-- UNIVERSAL MULTI-BLOCK MATRIX-TRACE SDP UPPER BOUND THEOREM:
    Certifies ANY Razborov Flag-Algebra (multi-labeling `⟦F^T Q F⟧`) AND ANY Terwilliger/Schrijver
    coding theory SDP proof over ANY `OrderedCommRing α` (Z, Q, R) with ZERO floating-point trust!
    Note: `A_g` is NOT required to be PSD individually — only the combined moment matrix
    `M_b(p) = sum_g p_g * A_{b,g}` needs to be Gram-PSD (`IsGramPSD b p`)! -/
theorem sdp_gram_upper_bound {α : Type u} [OrderedCommRing α] {G : Nat}
    (B denom : Int) (obj : Fin G → Int)
    (blocks : List (LdltMatBlock G))
    (hD : ∀ b ∈ blocks, ∀ k : Fin b.rank, 0 ≤ b.D k)
    (hslack : ∀ g : Fin G, sumMatBlockTrace blocks g ≤ B * denom - obj g)
    (p : Fin G → α)
    (hp : ∀ g : Fin G, OrderedCommRing.le OrderedCommRing.zero (p g))
    (hgram : ∀ b ∈ blocks, IsGramPSD b p) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (obj g))))
      (OrderedCommRing.mul (rIntCast (B * denom)) (sumRing p)) := by
  have hslack_nn : OrderedCommRing.le OrderedCommRing.zero
      (sumRing (fun g => OrderedCommRing.mul (p g)
        (rIntCast (B * denom - obj g - sumMatBlockTrace blocks g)))) := by
    apply sumRing_nonneg; intro g
    exact OrderedCommRing.mul_nonneg (hp g) (rIntCast_nonneg (by have := hslack g; omega))
  have htrace_nn := sumMatBlockTrace_weighted_nonneg blocks p hD hgram
  have hsum_nn := rAdd_nonneg hslack_nn htrace_nn
  have hcombine :
      OrderedCommRing.add
        (sumRing (fun g => OrderedCommRing.mul (p g)
          (rIntCast (B * denom - obj g - sumMatBlockTrace blocks g))))
        (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (sumMatBlockTrace blocks g)))) =
      rSub
        (OrderedCommRing.mul (rIntCast (B * denom)) (sumRing p))
        (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (obj g)))) := by
    rw [← sumRing_add]
    have hlhs :
        sumRing (fun g => OrderedCommRing.add
          (OrderedCommRing.mul (p g) (rIntCast (B * denom - obj g - sumMatBlockTrace blocks g)))
          (OrderedCommRing.mul (p g) (rIntCast (sumMatBlockTrace blocks g)))) =
        sumRing (fun g => OrderedCommRing.add
          (OrderedCommRing.mul (rIntCast (B * denom)) (p g))
          (OrderedCommRing.neg (OrderedCommRing.mul (p g) (rIntCast (obj g))))) := by
      apply sumRing_congr; intro g
      rw [← OrderedCommRing.left_distrib, ← rIntCast_add]
      have hcancel : (B * denom - obj g - sumMatBlockTrace blocks g) + sumMatBlockTrace blocks g =
                     B * denom - obj g := by omega
      rw [hcancel, rIntCast_sub]
      unfold rSub
      rw [OrderedCommRing.left_distrib, rMul_neg, OrderedCommRing.mul_comm (p g) (rIntCast (B * denom))]
    rw [hlhs, sumRing_add, sumRing_mul_left]
    have hneg_sum :
        sumRing (fun g => OrderedCommRing.neg (OrderedCommRing.mul (p g) (rIntCast (obj g)))) =
        OrderedCommRing.neg (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (obj g)))) := by
      have aux : ∀ {k : Nat} (f : Fin k → α),
          sumRing (fun i => OrderedCommRing.neg (f i)) = OrderedCommRing.neg (sumRing f) := by
        intro k f
        induction k with
        | zero => exact rNeg_zero.symm
        | succ m ih => simp only [sumRing, ih, rNeg_add]
      exact aux _
    rw [hneg_sum]
    rfl
  rw [hcombine] at hsum_nn
  exact rLe_of_sub_nonneg hsum_nn

def checkMatBlocksD {G : Nat} : List (LdltMatBlock G) → Bool
  | [] => true
  | b :: bs => allFin b.rank (fun k => decide (0 ≤ b.D k)) && checkMatBlocksD bs

theorem checkMatBlocksD_sound {G : Nat} : ∀ (blocks : List (LdltMatBlock G)),
    checkMatBlocksD blocks = true → ∀ b ∈ blocks, ∀ k : Fin b.rank, 0 ≤ b.D k
  | [], _, _, hmem => nomatch hmem
  | b :: bs, hchk, b', hmem => by
    simp only [checkMatBlocksD, Bool.and_eq_true] at hchk
    cases hmem with
    | head => intro k; exact of_decide_eq_true ((allFin_true_iff.mp hchk.1) k)
    | tail _ htl => exact checkMatBlocksD_sound bs hchk.2 b' htl

/-- Kernel-decidable Boolean checker for full matrix-trace multi-block SDP certificates. -/
def checkSdpGram (G : Nat) (B denom : Int) (obj : Fin G → Int)
    (blocks : List (LdltMatBlock G)) : Bool :=
  checkMatBlocksD blocks &&
  allFin G (fun g => decide (sumMatBlockTrace blocks g ≤ B * denom - obj g))

theorem checkSdpGram_sound {α : Type u} [OrderedCommRing α] {G : Nat}
    (B denom : Int) (obj : Fin G → Int) (blocks : List (LdltMatBlock G))
    (hchk : checkSdpGram G B denom obj blocks = true)
    (p : Fin G → α)
    (hp : ∀ g : Fin G, OrderedCommRing.le OrderedCommRing.zero (p g))
    (hgram : ∀ b ∈ blocks, IsGramPSD b p) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (obj g))))
      (OrderedCommRing.mul (rIntCast (B * denom)) (sumRing p)) := by
  simp only [checkSdpGram, Bool.and_eq_true] at hchk
  exact sdp_gram_upper_bound B denom obj blocks
    (checkMatBlocksD_sound blocks hchk.1)
    (fun g => of_decide_eq_true ((allFin_true_iff.mp hchk.2) g))
    p hp hgram

-- ============================================================================
-- 5. KERNEL FAMILY (c): UNIVERSAL SYMMETRY-QUOTIENT ORBIT-LIFTING THEOREMS
-- ============================================================================

/-- Explicit bijection / symmetry witness on type `α`. -/
structure OrbitIso (α : Type u) where
  fwd : α → α
  inv : α → α
  left_inv  : ∀ x : α, inv (fwd x) = x
  right_inv : ∀ y : α, fwd (inv y) = y

/-- Universal Symmetry-Quotient Orbit-Lifting Theorem:
    If `act` preserves `HasCostLe · r` and sends `x` to `y` (an orbit representative),
    then any lower bound `¬ HasCostLe y r` lifts immediately to `¬ HasCostLe x r`! -/
theorem orbit_cost_lift {α : Type u}
    (HasCostLe : α → Nat → Prop)
    (act : α → α)
    (hinv : ∀ z r, HasCostLe z r → HasCostLe (act z) r)
    {x y : α} {r : Nat}
    (hwit : act x = y)
    (hlb : ¬ HasCostLe y r) :
    ¬ HasCostLe x r := by
  intro hx
  have hy := hinv x r hx
  rw [hwit] at hy
  exact hlb hy

/-- Bidirectional cost invariance across an explicit `OrbitIso α` witness. -/
theorem orbit_cost_lift_equiv {α : Type u}
    (HasCostLe : α → Nat → Prop)
    (iso : OrbitIso α)
    (hfwd : ∀ z r, HasCostLe z r → HasCostLe (iso.fwd z) r)
    (hinv : ∀ z r, HasCostLe z r → HasCostLe (iso.inv z) r)
    (x : α) (r : Nat) :
    HasCostLe x r ↔ HasCostLe (iso.fwd x) r :=
  ⟨hfwd x r, fun h => by
    have h' := hinv (iso.fwd x) r h
    rw [iso.left_inv x] at h'
    exact h'⟩

/-- Lift lower bounds along an explicit generator word `w : List (α → α)`. -/
def applyWord {α : Type u} : List (α → α) → α → α
  | [], x => x
  | g :: gs, x => applyWord gs (g x)

theorem orbit_word_lift {α : Type u}
    (HasCostLe : α → Nat → Prop)
    (word : List (α → α))
    (hword : ∀ g ∈ word, ∀ z r, HasCostLe z r → HasCostLe (g z) r)
    {x y : α} {r : Nat}
    (hwit : applyWord word x = y)
    (hlb : ¬ HasCostLe y r) :
    ¬ HasCostLe x r := by
  induction word generalizing x with
  | nil =>
    simp only [applyWord] at hwit
    rw [hwit]; exact hlb
  | cons g gs ih =>
    simp only [applyWord] at hwit
    intro hx
    have hgx := hword g (List.mem_cons_self ..) x r hx
    exact ih (fun g' hg' => hword g' (List.mem_cons_of_mem _ hg')) hwit hgx

/-- Lift lower bounds from a finite list of orbit representatives to ALL objects `x : α`. -/
theorem orbit_reps_lift {α : Type u}
    (HasCostLe : α → Nat → Prop)
    (reps : List α)
    (toRep : α → α)
    (hpres : ∀ x r, HasCostLe x r → HasCostLe (toRep x) r)
    (hmem : ∀ x, toRep x ∈ reps)
    {r : Nat}
    (hreps : ∀ rep ∈ reps, ¬ HasCostLe rep r) :
    ∀ x : α, ¬ HasCostLe x r := fun x =>
  orbit_cost_lift HasCostLe toRep hpres rfl (hreps (toRep x) (hmem x))

-- ============================================================================
-- 6. KERNEL FAMILY (d): EXACT FINITE BRANCHING / EXHAUSTION REFUTATION
-- ============================================================================

/-- Finite case-split refutation tree (ILP branch-and-bound, SAT DPLL/CDCL, FMM profile trees). -/
inductive BranchTree (State : Type u) (LeafCert : Type v) where
  | leaf (cert : LeafCert) : BranchTree State LeafCert
  | node (children : List (State × BranchTree State LeafCert)) : BranchTree State LeafCert

/-- Inductive validity predicate for a finite branching refutation tree. -/
inductive ValidBranchTree {State : Type u} {LeafCert : Type v}
    (LeafOk : State → LeafCert → Prop)
    (SplitOk : State → List State → Prop) :
    State → BranchTree State LeafCert → Prop where
  | leaf {s : State} {c : LeafCert} (h : LeafOk s c) :
      ValidBranchTree LeafOk SplitOk s (.leaf c)
  | node {s : State} {cs : List (State × BranchTree State LeafCert)}
      (hsplit : SplitOk s (cs.map Prod.fst))
      (hsub : ∀ p, p ∈ cs → ValidBranchTree LeafOk SplitOk p.1 p.2) :
      ValidBranchTree LeafOk SplitOk s (.node cs)

/-- EXACT FINITE BRANCHING / EXHAUSTION REFUTATION THEOREM:
    If every leaf certificate refutes feasibility and every internal node's child list
    exhausts all feasible continuations, then the root state `s` is infeasible! -/
theorem branch_tree_refutation {State : Type u} {LeafCert : Type v}
    {Feasible : State → Prop}
    {LeafOk : State → LeafCert → Prop}
    {SplitOk : State → List State → Prop}
    (hLeaf : ∀ s c, LeafOk s c → ¬ Feasible s)
    (hSplit : ∀ s ss, SplitOk s ss → Feasible s → ∃ s' ∈ ss, Feasible s')
    {s : State} {t : BranchTree State LeafCert}
    (hv : ValidBranchTree LeafOk SplitOk s t) :
    ¬ Feasible s := by
  induction hv with
  | leaf h => exact hLeaf _ _ h
  | node hsplit _ ih =>
    intro hfeas
    rcases hSplit _ _ hsplit hfeas with ⟨s', hmem, hfeas'⟩
    rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_eq⟩
    rw [← hp_eq] at hfeas'
    exact ih p hp_mem hfeas'

-- Decidable Boolean checker for `BranchTree` certificates.
mutual
def checkBranchTree {State : Type u} {LeafCert : Type v}
    (checkLeaf : State → LeafCert → Bool)
    (checkSplit : State → List State → Bool) :
    State → BranchTree State LeafCert → Bool
  | s, .leaf c => checkLeaf s c
  | s, .node cs => checkSplit s (cs.map Prod.fst) && checkBranchList checkLeaf checkSplit cs

def checkBranchList {State : Type u} {LeafCert : Type v}
    (checkLeaf : State → LeafCert → Bool)
    (checkSplit : State → List State → Bool) :
    List (State × BranchTree State LeafCert) → Bool
  | [] => true
  | (s', t') :: rest =>
    checkBranchTree checkLeaf checkSplit s' t' && checkBranchList checkLeaf checkSplit rest
end

mutual
theorem checkBranchTree_valid {State : Type u} {LeafCert : Type v}
    (checkLeaf : State → LeafCert → Bool)
    (checkSplit : State → List State → Bool) :
    ∀ (s : State) (t : BranchTree State LeafCert),
      checkBranchTree checkLeaf checkSplit s t = true →
      ValidBranchTree (fun st c => checkLeaf st c = true) (fun st ss => checkSplit st ss = true) s t
  | s, .leaf c, h => ValidBranchTree.leaf (by simp only [checkBranchTree] at h; exact h)
  | s, .node cs, h => by
    simp only [checkBranchTree, Bool.and_eq_true] at h
    exact ValidBranchTree.node h.1 (checkBranchList_valid checkLeaf checkSplit cs h.2)

theorem checkBranchList_valid {State : Type u} {LeafCert : Type v}
    (checkLeaf : State → LeafCert → Bool)
    (checkSplit : State → List State → Bool) :
    ∀ (l : List (State × BranchTree State LeafCert)),
      checkBranchList checkLeaf checkSplit l = true →
      ∀ p, p ∈ l → ValidBranchTree (fun st c => checkLeaf st c = true) (fun st ss => checkSplit st ss = true) p.1 p.2
  | [], _, _, hp => nomatch hp
  | (s', t') :: rest, hl, p, hp => by
    simp only [checkBranchList, Bool.and_eq_true] at hl
    cases hp with
    | head => exact checkBranchTree_valid checkLeaf checkSplit s' t' hl.1
    | tail _ htl => exact checkBranchList_valid checkLeaf checkSplit rest hl.2 p htl
end

/-- Soundness of the decidable Boolean `checkBranchTree` verifier. -/
theorem checkBranchTree_sound {State : Type u} {LeafCert : Type v}
    {Feasible : State → Prop}
    (checkLeaf : State → LeafCert → Bool)
    (checkSplit : State → List State → Bool)
    (hLeaf : ∀ s c, checkLeaf s c = true → ¬ Feasible s)
    (hSplit : ∀ s ss, checkSplit s ss = true → Feasible s → ∃ s' ∈ ss, Feasible s')
    (s : State) (t : BranchTree State LeafCert)
    (hchk : checkBranchTree checkLeaf checkSplit s t = true) :
    ¬ Feasible s :=
  branch_tree_refutation hLeaf hSplit (checkBranchTree_valid checkLeaf checkSplit s t hchk)

/-- Structurally recursive (fuel-bounded) kernel-reducible checker for `BranchTree` (`by decide`!). -/
def checkBranchTreeFuel {State : Type u} {LeafCert : Type v}
    (checkLeaf : State → LeafCert → Bool)
    (checkSplit : State → List State → Bool) :
    Nat → State → BranchTree State LeafCert → Bool
  | 0, _, _ => false
  | _ + 1, s, .leaf c => checkLeaf s c
  | k + 1, s, .node cs =>
    checkSplit s (cs.map Prod.fst) &&
    cs.all (fun p => checkBranchTreeFuel checkLeaf checkSplit k p.1 p.2)

theorem checkBranchTreeFuel_valid {State : Type u} {LeafCert : Type v}
    (checkLeaf : State → LeafCert → Bool)
    (checkSplit : State → List State → Bool) :
    ∀ (fuel : Nat) (s : State) (t : BranchTree State LeafCert),
      checkBranchTreeFuel checkLeaf checkSplit fuel s t = true →
      ValidBranchTree (fun st c => checkLeaf st c = true) (fun st ss => checkSplit st ss = true) s t
  | 0, _, _, h => by simp [checkBranchTreeFuel] at h
  | _ + 1, s, .leaf c, h => ValidBranchTree.leaf (by simp only [checkBranchTreeFuel] at h; exact h)
  | k + 1, s, .node cs, h => by
    simp only [checkBranchTreeFuel, Bool.and_eq_true, List.all_eq_true] at h
    exact ValidBranchTree.node h.1 (fun p hp =>
      checkBranchTreeFuel_valid checkLeaf checkSplit k p.1 p.2 (h.2 p hp))

/-- Soundness of the kernel-reducible `checkBranchTreeFuel` verifier (`by decide` ready!). -/
theorem checkBranchTreeFuel_sound {State : Type u} {LeafCert : Type v}
    {Feasible : State → Prop}
    (checkLeaf : State → LeafCert → Bool)
    (checkSplit : State → List State → Bool)
    (hLeaf : ∀ s c, checkLeaf s c = true → ¬ Feasible s)
    (hSplit : ∀ s ss, checkSplit s ss = true → Feasible s → ∃ s' ∈ ss, Feasible s')
    (fuel : Nat) (s : State) (t : BranchTree State LeafCert)
    (hchk : checkBranchTreeFuel checkLeaf checkSplit fuel s t = true) :
    ¬ Feasible s :=
  branch_tree_refutation hLeaf hSplit (checkBranchTreeFuel_valid checkLeaf checkSplit fuel s t hchk)

end GodelAscension.CoreKernel
