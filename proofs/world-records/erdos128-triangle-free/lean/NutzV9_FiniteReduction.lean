/-
  Erdős #128 Pure Lean 4 Certificate: Pure-Lean-4 Finite-Graph Exact Reduction & Policy Soundness.
  ZERO Mathlib, ZERO Rat/Real, ZERO Classical.choice, ZERO sorry, ZERO native_decide!
  Every theorem holds identically for EVERY finite triangle-free simple graph G on `Fin n` (n >= 1).
-/

namespace NutzV9.Finite

@[inline] def b2i (b : Bool) : Int := if b then 1 else 0
@[inline] def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Exact integer summation over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Exact Nat count of `true` entries in `S : Fin n → Bool`. -/
def countTrue : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => countTrue n (fun i => S i.castSucc) + b2n (S (Fin.last n))

/-- Exact directed edge count `∑_{u,v} [S u ∧ S v ∧ adj u v] = 2 * e(G[S])`. -/
def dirEdges (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) : Nat :=
  let rec rowSum (u : Fin n) : (k : Nat) → (Fin k → Fin n) → Nat
    | 0, _ => 0
    | k + 1, g =>
      rowSum u k (fun i => g i.castSucc) +
        b2n (S u && S (g (Fin.last k)) && adj u (g (Fin.last k)))
  let rec allSum : (k : Nat) → (Fin k → Fin n) → Nat
    | 0, _ => 0
    | k + 1, g =>
      allSum k (fun i => g i.castSucc) + rowSum (g (Fin.last k)) n id
  allSum n id

/-- Degree of vertex `u` in `G`. -/
def deg (n : Nat) (adj : Fin n → Fin n → Bool) (u : Fin n) : Nat :=
  countTrue n (fun v => adj u v)

/-- Quadratic form `∑_{u,v} A(u,v) w(u) w(v)` in exact integers. -/
def quadInt (n : Nat) (adj : Fin n → Fin n → Bool) (w : Fin n → Int) : Int :=
  finSum n fun u => finSum n fun v => b2i (adj u v) * w u * w v

theorem castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv : i.val = n := congrArg Fin.val h
  omega

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x)
    rw [Int.neg_mul_neg] at h
    exact h

theorem int_cancel_pos_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  apply Decidable.byContradiction; intro hge
  have hle : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

theorem int_cancel_pos_right_le {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply Decidable.byContradiction; intro hgt
  have hlt : b * c < a * c := Int.mul_lt_mul_of_pos_right (by omega) hc
  omega

/-! ### Basic `finSum` Algebra -/

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_const (n : Nat) (c : Int) : finSum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_ite_eq {n : Nat} (u : Fin n) (c : Int) :
    finSum n (fun i => if i = u then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    simp only [finSum]
    by_cases hu : u = Fin.last n
    · subst hu
      have h0 : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [finSum_congr (fun i => by rw [if_neg (castSucc_ne_last i)])]
        exact finSum_zero n
      simp [h0]
    · have hlt : u.val < n := by
        have h1 := u.isLt
        have h2 : u.val ≠ n := fun hv => hu (Fin.ext hv)
        omega
      let u' : Fin n := ⟨u.val, hlt⟩
      have hu' : u'.castSucc = u := Fin.ext rfl
      have hne : Fin.last n ≠ u := fun h => hu h.symm
      rw [if_neg hne, Int.add_zero]
      have hcongr : finSum n (fun i : Fin n => if i.castSucc = u then c else 0) =
                    finSum n (fun i : Fin n => if i = u' then c else 0) := by
        apply finSum_congr; intro i
        have hiff : (i.castSucc = u) ↔ (i = u') := by
          constructor
          · intro h; exact Fin.ext (by have hv : i.castSucc.val = u.val := congrArg Fin.val h; exact hv)
          · intro h; rw [h, hu']
        by_cases hi : i = u'
        · rw [if_pos (hiff.mpr hi), if_pos hi]
        · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
      rw [hcongr]
      exact ih u'

theorem finSum_update {n : Nat} (f : Fin n → Int) (u : Fin n) (val : Int) :
    finSum n (fun i => if i = u then val else f i) = finSum n f + (val - f u) := by
  have hdiff : ∀ i : Fin n, (if i = u then val else f i) = f i + (if i = u then val - f u else 0) := by
    intro i
    by_cases hi : i = u
    · subst hi; simp; omega
    · simp [hi]
  rw [finSum_congr hdiff, finSum_add, finSum_ite_eq]

theorem finSum_bool_eq_countTrue {n : Nat} (S : Fin n → Bool) :
    finSum n (fun i => b2i (S i)) = (countTrue n S : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, countTrue, Int.natCast_add]
    rw [ih (fun i => S i.castSucc)]
    cases S (Fin.last n) <;> rfl

theorem finSum_prod {m n : Nat} (f : Fin m → Int) (g : Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i * g j)) = finSum m f * finSum n g := by
  rw [finSum_congr (fun i => finSum_mul_left (f i) g), finSum_mul_right]

theorem countTrue_le (n : Nat) (S : Fin n → Bool) : countTrue n S ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countTrue]
    have h := ih (fun i => S i.castSucc)
    cases hlast : S (Fin.last n) <;> simp [b2n] <;> omega

theorem dirEdges_eq_finSum (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) :
    (dirEdges n adj S : Int) = quadInt n adj (fun u => b2i (S u)) := by
  unfold dirEdges quadInt
  have hrow : ∀ (u : Fin n) (k : Nat) (g : Fin k → Fin n),
      (dirEdges.rowSum n adj S u k g : Int) =
      finSum k (fun j => b2i (adj u (g j)) * b2i (S u) * b2i (S (g j))) := by
    intro u k g
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [dirEdges.rowSum, finSum, Int.natCast_add]
      rw [ih (fun i => g i.castSucc)]
      cases S u <;> cases S (g (Fin.last k)) <;> cases adj u (g (Fin.last k)) <;> rfl
  have hall : ∀ (k : Nat) (g : Fin k → Fin n),
      (dirEdges.allSum n adj S k g : Int) =
      finSum k (fun i => finSum n (fun v => b2i (adj (g i) v) * b2i (S (g i)) * b2i (S v))) := by
    intro k g
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [dirEdges.allSum, finSum, Int.natCast_add]
      rw [ih (fun i => g i.castSucc), hrow (g (Fin.last k)) n id]
      rfl
  exact hall n id

/-! ### Max-Degree Vertex & Mantel / Independent Neighborhood Lemma -/

theorem exists_max_deg {n : Nat} (hn : 0 < n) (adj : Fin n → Fin n → Bool) :
    ∃ r : Fin n, ∀ u : Fin n, deg n adj u ≤ deg n adj r := by
  have aux : ∀ (k : Nat) (hk : 0 < k) (g : Fin k → Fin n),
      ∃ i : Fin k, ∀ j : Fin k, deg n adj (g j) ≤ deg n adj (g i) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ g
      cases k with
      | zero =>
        refine ⟨⟨0, by omega⟩, fun j => ?_⟩
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hj]; exact Nat.le_refl _
      | succ k' =>
        obtain ⟨i0, hi0⟩ := ih (by omega) (fun j => g j.castSucc)
        by_cases hcmp : deg n adj (g (Fin.last (k' + 1))) ≤ deg n adj (g i0.castSucc)
        · refine ⟨i0.castSucc, fun j => ?_⟩
          by_cases hj : j = Fin.last (k' + 1)
          · rw [hj]; exact hcmp
          · have hlt : j.val < k' + 1 := by
              have := j.isLt; have : j.val ≠ k' + 1 := fun h => hj (Fin.ext h); omega
            have hjeq : (⟨j.val, hlt⟩ : Fin (k' + 1)).castSucc = j := Fin.ext rfl
            rw [← hjeq]; exact hi0 ⟨j.val, hlt⟩
        · refine ⟨Fin.last (k' + 1), fun j => ?_⟩
          by_cases hj : j = Fin.last (k' + 1)
          · rw [hj]; exact Nat.le_refl _
          · have hlt : j.val < k' + 1 := by
              have := j.isLt; have : j.val ≠ k' + 1 := fun h => hj (Fin.ext h); omega
            have hjeq : (⟨j.val, hlt⟩ : Fin (k' + 1)).castSucc = j := Fin.ext rfl
            have h1 := hi0 ⟨j.val, hlt⟩
            rw [hjeq] at h1
            omega
  obtain ⟨r, hr⟩ := aux n hn id
  exact ⟨r, hr⟩

theorem dirEdges_neighbor_zero {n : Nat} {adj : Fin n → Fin n → Bool}
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (r : Fin n) :
    dirEdges n adj (fun v => adj r v) = 0 := by
  have hq : quadInt n adj (fun u => b2i (adj r u)) = 0 := by
    unfold quadInt
    have hzero : ∀ u v : Fin n, b2i (adj u v) * b2i (adj r u) * b2i (adj r v) = 0 := by
      intro u v
      cases hru : adj r u with
      | false => simp [b2i]
      | true =>
        cases hrv : adj r v with
        | false => simp [b2i]
        | true =>
          cases huv : adj u v with
          | false => simp [b2i]
          | true =>
            have hbad := htf r u v hru huv
            rw [hbad] at hrv
            exact Bool.noConfusion hrv
    rw [finSum_congr (fun u => by rw [finSum_congr (fun v => hzero u v), finSum_zero]), finSum_zero]
  have hcast := dirEdges_eq_finSum n adj (fun v => adj r v)
  rw [hq] at hcast
  omega

/-! ### Exact Integer Concavity Rounding Theorem (`frac_quad_gt_int`) -/

def isFrac (D x : Int) : Bool := decide (0 < x ∧ x < D)

def numFrac (n : Nat) (D : Int) (w : Fin n → Int) : Nat :=
  countTrue n (fun u => isFrac D (w u))

theorem exists_two_frac {n : Nat} {D : Int} {w : Fin n → Int} (h2 : 2 ≤ numFrac n D w) :
    ∃ u v : Fin n, u ≠ v ∧ (0 < w u ∧ w u < D) ∧ (0 < w v ∧ w v < D) := by
  have ex1 : ∀ (m : Nat) (g : Fin m → Int),
      1 ≤ countTrue m (fun i => isFrac D (g i)) →
      ∃ i : Fin m, 0 < g i ∧ g i < D := by
    intro m
    induction m with
    | zero => intro _ hm; simp [countTrue] at hm
    | succ m ihm =>
      intro g hm
      simp only [countTrue] at hm
      by_cases hl : 0 < g (Fin.last m) ∧ g (Fin.last m) < D
      · exact ⟨Fin.last m, hl⟩
      · have hbf : isFrac D (g (Fin.last m)) = false := by simp [isFrac, hl]
        rw [hbf] at hm; simp [b2n] at hm
        obtain ⟨i, hi⟩ := ihm (fun i => g i.castSucc) hm
        exact ⟨i.castSucc, hi⟩
  have aux : ∀ (k : Nat) (f : Fin k → Int),
      2 ≤ countTrue k (fun i => isFrac D (f i)) →
      ∃ i j : Fin k, i ≠ j ∧ (0 < f i ∧ f i < D) ∧ (0 < f j ∧ f j < D) := by
    intro k
    induction k with
    | zero => intro _ h; simp [countTrue] at h
    | succ k ih =>
      intro f h
      simp only [countTrue] at h
      by_cases hlast : 0 < f (Fin.last k) ∧ f (Fin.last k) < D
      · have hbt : isFrac D (f (Fin.last k)) = true := by simp [isFrac, hlast]
        rw [hbt] at h
        have hb1 : b2n true = 1 := rfl
        rw [hb1] at h
        obtain ⟨i, hi⟩ := ex1 k (fun i => f i.castSucc) (by omega)
        exact ⟨i.castSucc, Fin.last k, castSucc_ne_last i, hi, hlast⟩
      · have hbf : isFrac D (f (Fin.last k)) = false := by simp [isFrac, hlast]
        rw [hbf] at h
        have hb0 : b2n false = 0 := rfl
        rw [hb0, Nat.add_zero] at h
        obtain ⟨i, j, hij, hi, hj⟩ := ih (fun i => f i.castSucc) h
        exact ⟨i.castSucc, j.castSucc, fun heq => hij (Fin.ext (by have hv : i.castSucc.val = j.castSucc.val := congrArg Fin.val heq; exact hv)), hi, hj⟩
  exact aux n w h2

theorem quadInt_two_point_shift {n : Nat} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (w : Fin n → Int) (u v : Fin n) (huv : u ≠ v) (δ : Int) :
    let w' : Fin n → Int := fun z => if z = u then w u + δ else if z = v then w v - δ else w z
    let gu : Int := finSum n (fun z => b2i (adj u z) * w z)
    let gv : Int := finSum n (fun z => b2i (adj v z) * w z)
    quadInt n adj w' = quadInt n adj w + 2 * δ * (gu - gv) - 2 * δ * δ * b2i (adj u v) := by
  intro w' gu gv
  let d : Fin n → Int := fun z => if z = u then δ else if z = v then -δ else 0
  have hΔ : ∀ z, w' z = w z + d z := by
    intro z; dsimp [w', d]
    by_cases hzu : z = u
    · subst hzu; simp
    · by_cases hzv : z = v
      · subst hzv; simp [hzu]; omega
      · simp [hzu, hzv]
  have hsum_d : ∀ (f : Fin n → Int), finSum n (fun z => f z * d z) = f u * δ - f v * δ := by
    intro f
    have hsplit : ∀ z, f z * d z = (if z = u then f u * δ else 0) + (if z = v then -(f v * δ) else 0) := by
      intro z; dsimp [d]
      by_cases hzu : z = u
      · subst hzu; simp [huv]
      · by_cases hzv : z = v
        · subst hzv; simp [hzu, Int.mul_neg]
        · simp [hzu, hzv]
    rw [finSum_congr hsplit, finSum_add, finSum_ite_eq, finSum_ite_eq]
    omega
  unfold quadInt
  have hexp : ∀ x y, b2i (adj x y) * w' x * w' y =
      b2i (adj x y) * w x * w y +
      (b2i (adj x y) * w x) * d y +
      (b2i (adj x y) * w y) * d x +
      (b2i (adj x y) * d x) * d y := by
    intro x y
    rw [hΔ x, hΔ y, Int.mul_add (b2i (adj x y)), Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : b2i (adj x y) * d x * w y = b2i (adj x y) * w y * d x := by ac_rfl
    rw [hcomm]; omega
  rw [finSum_congr (fun x => by
    rw [finSum_congr (fun y => hexp x y), finSum_add, finSum_add, finSum_add])]
  rw [finSum_add, finSum_add, finSum_add]
  have t2 : finSum n (fun x => finSum n (fun y => (b2i (adj x y) * w x) * d y)) = δ * (gu - gv) := by
    rw [finSum_congr (fun x => hsum_d (fun y => b2i (adj x y) * w x)), finSum_sub]
    have ha : finSum n (fun x => b2i (adj x u) * w x * δ) = δ * gu := by
      rw [finSum_mul_right, Int.mul_comm]
      exact congrArg (δ * ·) (finSum_congr (fun x => by rw [hsym x u]))
    have hb : finSum n (fun x => b2i (adj x v) * w x * δ) = δ * gv := by
      rw [finSum_mul_right, Int.mul_comm]
      exact congrArg (δ * ·) (finSum_congr (fun x => by rw [hsym x v]))
    rw [ha, hb, Int.mul_sub]
  have t3 : finSum n (fun x => finSum n (fun y => (b2i (adj x y) * w y) * d x)) = δ * (gu - gv) := by
    rw [finSum_comm]
    rw [finSum_congr (fun y => hsum_d (fun x => b2i (adj x y) * w y)), finSum_sub]
    have ha : finSum n (fun y => b2i (adj u y) * w y * δ) = δ * gu := by
      rw [finSum_mul_right, Int.mul_comm]
    have hb : finSum n (fun y => b2i (adj v y) * w y * δ) = δ * gv := by
      rw [finSum_mul_right, Int.mul_comm]
    rw [ha, hb, Int.mul_sub]
  have t4 : finSum n (fun x => finSum n (fun y => (b2i (adj x y) * d x) * d y)) = -(2 * δ * δ * b2i (adj u v)) := by
    rw [finSum_congr (fun x => hsum_d (fun y => b2i (adj x y) * d x)), finSum_sub]
    have ha : finSum n (fun x => b2i (adj x u) * d x * δ) = -(δ * δ * b2i (adj u v)) := by
      rw [finSum_mul_right, hsum_d (fun x => b2i (adj x u)), hirr u, hsym v u]
      have h0 : b2i false = 0 := rfl
      rw [h0, Int.zero_mul, Int.zero_sub, Int.neg_mul]
      have : b2i (adj u v) * δ * δ = δ * δ * b2i (adj u v) := by ac_rfl
      rw [this]
    have hb : finSum n (fun x => b2i (adj x v) * d x * δ) = δ * δ * b2i (adj u v) := by
      rw [finSum_mul_right, hsum_d (fun x => b2i (adj x v)), hirr v]
      have h0 : b2i false = 0 := rfl
      rw [h0, Int.zero_mul, Int.sub_zero]
      ac_rfl
    rw [ha, hb]
    have h2 : 2 * δ * δ * b2i (adj u v) = δ * δ * b2i (adj u v) + δ * δ * b2i (adj u v) := by
      have : 2 * δ = δ + δ := by omega
      rw [this, Int.add_mul, Int.add_mul]
    omega
  rw [t2, t3, t4]
  have h2g : 2 * δ * (gu - gv) = δ * (gu - gv) + δ * (gu - gv) := by
    have : 2 * δ = δ + δ := by omega
    rw [this, Int.add_mul]
  omega

theorem numFrac_strict_drop {n : Nat} {D : Int} (w : Fin n → Int) (u v : Fin n) (huv : u ≠ v)
    (hu : 0 < w u ∧ w u < D) (hv : 0 < w v ∧ w v < D) (δ : Int) (hδpos : 0 < δ)
    (hδle1 : δ ≤ D - w u) (hδle2 : δ ≤ w v) (hhit : δ = D - w u ∨ δ = w v) :
    let w' : Fin n → Int := fun z => if z = u then w u + δ else if z = v then w v - δ else w z
    numFrac n D w' < numFrac n D w := by
  intro w'
  have hcast : ∀ f : Fin n → Int, (numFrac n D f : Int) = finSum n (fun z => b2i (isFrac D (f z))) := by
    intro f; exact (finSum_bool_eq_countTrue _).symm
  suffices hlt : (numFrac n D w' : Int) < (numFrac n D w : Int) by omega
  rw [hcast w', hcast w]
  have hpoint : ∀ z : Fin n,
      b2i (isFrac D (w' z)) =
      b2i (isFrac D (w z))
        + (if z = u then b2i (isFrac D (w u + δ)) - 1 else 0)
        + (if z = v then b2i (isFrac D (w v - δ)) - 1 else 0) := by
    intro z
    by_cases hzu : z = u
    · subst hzu
      have hfu : isFrac D (w z) = true := by simp [isFrac, hu]
      simp [w', huv, hfu, b2i]; omega
    · by_cases hzv : z = v
      · subst hzv
        have hfv : isFrac D (w z) = true := by simp [isFrac, hv]
        simp [w', hzu, hfv, b2i]; omega
      · simp [w', hzu, hzv]
  rw [finSum_congr hpoint, finSum_add, finSum_add, finSum_ite_eq, finSum_ite_eq]
  rcases hhit with h1 | h2
  · have hnu : isFrac D (w u + δ) = false := by simp [isFrac]; omega
    have hbu : b2i (isFrac D (w u + δ)) = 0 := by rw [hnu]; rfl
    have hbv : b2i (isFrac D (w v - δ)) ≤ 1 := by cases isFrac D (w v - δ) <;> simp [b2i]
    omega
  · have hnv : isFrac D (w v - δ) = false := by simp [isFrac]; omega
    have hbv : b2i (isFrac D (w v - δ)) = 0 := by rw [hnv]; rfl
    have hbu : b2i (isFrac D (w u + δ)) ≤ 1 := by cases isFrac D (w u + δ) <;> simp [b2i]
    omega

/-- **MASTER INTEGER ROUNDING THEOREM:**
    If EVERY subset `S` with `2 * |S| + 1 ≥ n` has `B_den * dirEdges(S) > 2 * B_num * n^2`,
    then EVERY fractional weight vector `w : Fin n → Int` with `0 ≤ w u ≤ D` and `2 * ∑ w = n * D`
    satisfies `B_den * quadInt(w) > 2 * B_num * n^2 * D^2`! -/
theorem frac_quad_gt_int {n : Nat} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    {B_num B_den : Int} (hBden : 0 < B_den)
    (hcontra : ∀ S : Fin n → Bool, 2 * countTrue n S + 1 ≥ n →
      2 * B_num * (n : Int) * (n : Int) < B_den * (dirEdges n adj S : Int))
    {D : Int} (hD : 0 < D) :
    ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) →
      2 * finSum n w = (n : Int) * D →
      2 * B_num * (n : Int) * (n : Int) * D * D < B_den * quadInt n adj w := by
  have hbase : ∀ (w : Fin n → Int),
      numFrac n D w ≤ 1 →
      (∀ u, 0 ≤ w u ∧ w u ≤ D) →
      2 * finSum n w = (n : Int) * D →
      2 * B_num * (n : Int) * (n : Int) * D * D < B_den * quadInt n adj w := by
    intro w h1 hbd hsum
    let S : Fin n → Bool := fun u => decide (w u = D)
    have hws_le : ∀ u, b2i (S u) * D ≤ w u := by
      intro u
      by_cases hEq : w u = D
      · simp [S, b2i, hEq]
      · have := (hbd u).1; simp [S, b2i, hEq]; exact this
    have hsum_le : finSum n w < ((countTrue n S : Int) + 1) * D := by
      have hdiff : ∀ u, w u ≤ b2i (S u) * D + b2i (isFrac D (w u)) * (D - 1) := by
        intro u
        have := hbd u
        by_cases hEq : w u = D
        · have hf : isFrac D D = false := by simp [isFrac]
          simp [S, b2i, hEq, hf]
        · by_cases h0 : w u = 0
          · have hf : isFrac D 0 = false := by simp [isFrac]
            have hne0 : (0 : Int) ≠ D := by omega
            simp [S, b2i, h0, hne0, hf]
          · have hf : isFrac D (w u) = true := by simp [isFrac]; omega
            simp [S, b2i, hEq, hf]; omega
      have hle := finSum_le hdiff
      rw [finSum_add, finSum_mul_right, finSum_mul_right, finSum_bool_eq_countTrue, finSum_bool_eq_countTrue] at hle
      have hnf1 : (numFrac n D w : Int) ≤ 1 := by omega
      have hmul : (numFrac n D w : Int) * (D - 1) ≤ 1 * (D - 1) := Int.mul_le_mul_of_nonneg_right hnf1 (by omega)
      have hexp : ((countTrue n S : Int) + 1) * D = (countTrue n S : Int) * D + D := by
        rw [Int.add_mul, Int.one_mul]
      change finSum n w ≤ (countTrue n S : Int) * D + (numFrac n D w : Int) * (D - 1) at hle
      omega
    have hcard : 2 * countTrue n S + 1 ≥ n := by
      have hlt : (n : Int) * D < (2 * (countTrue n S : Int) + 2) * D := by
        have h2 : (2 * (countTrue n S : Int) + 2) * D = 2 * (((countTrue n S : Int) + 1) * D) := by
          rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_assoc]
        omega
      have hcancel := int_cancel_pos_right hD hlt
      omega
    have hq_ge : (dirEdges n adj S : Int) * D * D ≤ quadInt n adj w := by
      rw [dirEdges_eq_finSum]; unfold quadInt
      have hscale : (finSum n fun u => finSum n fun v => b2i (adj u v) * b2i (S u) * b2i (S v)) * D * D =
                    finSum n fun u => finSum n fun v => b2i (adj u v) * (b2i (S u) * D) * (b2i (S v) * D) := by
        rw [Int.mul_assoc, ← finSum_mul_right]
        apply finSum_congr; intro u
        rw [← finSum_mul_right]
        apply finSum_congr; intro v
        ac_rfl
      rw [hscale]
      apply finSum_le; intro u; apply finSum_le; intro v
      have ha : 0 ≤ b2i (adj u v) := by cases adj u v <;> simp [b2i]
      have hSv : 0 ≤ b2i (S v) * D := Int.mul_nonneg (by cases S v <;> simp [b2i]) (by omega)
      have s1 : b2i (adj u v) * (b2i (S u) * D) ≤ b2i (adj u v) * w u :=
        Int.mul_le_mul_of_nonneg_left (hws_le u) ha
      have s2 : b2i (adj u v) * (b2i (S u) * D) * (b2i (S v) * D) ≤
                b2i (adj u v) * w u * (b2i (S v) * D) :=
        Int.mul_le_mul_of_nonneg_right s1 hSv
      have s3 : b2i (adj u v) * w u * (b2i (S v) * D) ≤ b2i (adj u v) * w u * w v :=
        Int.mul_le_mul_of_nonneg_left (hws_le v) (Int.mul_nonneg ha (hbd u).1)
      omega
    have hc := hcontra S hcard
    have hD2 : 0 < D * D := Int.mul_pos hD hD
    have hmul := Int.mul_lt_mul_of_pos_right hc hD2
    have hB := Int.mul_le_mul_of_nonneg_left hq_ge (by omega : 0 ≤ B_den)
    have hlhs : 2 * B_num * (n : Int) * (n : Int) * (D * D) = 2 * B_num * (n : Int) * (n : Int) * D * D := by ac_rfl
    have hrhs : B_den * (dirEdges n adj S : Int) * (D * D) = B_den * ((dirEdges n adj S : Int) * D * D) := by ac_rfl
    omega
  have strong : ∀ (k : Nat) (w : Fin n → Int),
      numFrac n D w ≤ k →
      (∀ u, 0 ≤ w u ∧ w u ≤ D) →
      2 * finSum n w = (n : Int) * D →
      2 * B_num * (n : Int) * (n : Int) * D * D < B_den * quadInt n adj w := by
    intro k
    induction k with
    | zero => intro w hk hbd hsum; exact hbase w (by omega) hbd hsum
    | succ k ih =>
      intro w hk hbd hsum
      by_cases h1 : numFrac n D w ≤ 1
      · exact hbase w h1 hbd hsum
      · obtain ⟨u0, v0, huv0, hu0, hv0⟩ := exists_two_frac (by omega : 2 ≤ numFrac n D w)
        let g : Fin n → Int := fun x => finSum n (fun z => b2i (adj x z) * w z)
        have hpair : ∃ u v : Fin n, u ≠ v ∧ (0 < w u ∧ w u < D) ∧ (0 < w v ∧ w v < D) ∧ g u ≤ g v := by
          by_cases hle : g u0 ≤ g v0
          · exact ⟨u0, v0, huv0, hu0, hv0, hle⟩
          · exact ⟨v0, u0, fun h => huv0 h.symm, hv0, hu0, by omega⟩
        obtain ⟨u, v, huv, hu, hv, hgle⟩ := hpair
        let δ : Int := if D - w u ≤ w v then D - w u else w v
        have hδpos : 0 < δ := by dsimp [δ]; split <;> omega
        have hδle1 : δ ≤ D - w u := by dsimp [δ]; split <;> omega
        have hδle2 : δ ≤ w v := by dsimp [δ]; split <;> omega
        have hhit : δ = D - w u ∨ δ = w v := by
          dsimp [δ]; by_cases hc : D - w u ≤ w v
          · left; simp [hc]
          · right; simp [hc]
        let w' : Fin n → Int := fun z => if z = u then w u + δ else if z = v then w v - δ else w z
        have hbd' : ∀ z, 0 ≤ w' z ∧ w' z ≤ D := by
          intro z; dsimp [w']
          by_cases hzu : z = u
          · subst hzu; simp; omega
          · by_cases hzv : z = v
            · subst hzv; simp [hzu]; omega
            · simp [hzu, hzv]; exact hbd z
        have hsum' : 2 * finSum n w' = (n : Int) * D := by
          have hs : finSum n w' = finSum n w := by
            have h1 : w' = fun z => if z = u then w u + δ else (fun x => if x = v then w v - δ else w x) z := rfl
            rw [h1, finSum_update, finSum_update]
            simp [huv]; omega
          rw [hs]; exact hsum
        have hdrop : numFrac n D w' < numFrac n D w :=
          numFrac_strict_drop w u v huv hu hv δ hδpos hδle1 hδle2 hhit
        have hih := ih w' (by omega) hbd' hsum'
        have hshift := quadInt_two_point_shift hsym hirr w u v huv δ
        have hterm1 : 2 * δ * (g u - g v) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        have hterm2 : 0 ≤ 2 * δ * δ * b2i (adj u v) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by cases adj u v <;> simp [b2i])
        have hqle : quadInt n adj w' ≤ quadInt n adj w := by
          change quadInt n adj w' = quadInt n adj w + 2 * δ * (g u - g v) - 2 * δ * δ * b2i (adj u v) at hshift
          omega
        have hB := Int.mul_le_mul_of_nonneg_left hqle (by omega : 0 ≤ B_den)
        omega
  intro w hbd hsum
  exact strong (numFrac n D w) w (Nat.le_refl _) hbd hsum

/-! ### All Universal Policy Soundness Lemmas (Pure Exact `Int`, Zero Error!) -/

theorem deg_lt_half_of_contra {n : Nat} {adj : Fin n → Fin n → Bool}
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    {B_num B_den : Int} (hBnum : 0 ≤ B_num)
    (hcontra : ∀ S : Fin n → Bool, 2 * countTrue n S + 1 ≥ n →
      2 * B_num * (n : Int) * (n : Int) < B_den * (dirEdges n adj S : Int))
    (u : Fin n) : 2 * deg n adj u < n := by
  apply Decidable.byContradiction; intro hge
  have hcard : 2 * countTrue n (fun v => adj u v) + 1 ≥ n := by
    unfold deg at hge; omega
  have hc := hcontra (fun v => adj u v) hcard
  rw [dirEdges_neighbor_zero htf u] at hc
  have hnn : 0 ≤ 2 * B_num * (n : Int) * (n : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.ofNat_nonneg n)) (Int.ofNat_nonneg n)
  omega

/-- Policy Class 9: `UniformHalf` => `8 * B_num * n^2 ≤ B_den * ∑_{x,y} A(x,y)`. -/
theorem sound_uniform_half {n : Nat} {adj : Fin n → Fin n → Bool}
    {B_num B_den : Int}
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * B_num * (n : Int) * (n : Int) * D * D < B_den * quadInt n adj w) :
    8 * B_num * (n : Int) * (n : Int) ≤ B_den * finSum n (fun x => finSum n (fun y => b2i (adj x y))) := by
  have h := hfrac 2 (by omega) (fun _ => 1) (fun _ => by simp) (by rw [finSum_const]; omega)
  have hq : quadInt n adj (fun _ => 1) = finSum n (fun x => finSum n (fun y => b2i (adj x y))) := by
    unfold quadInt; apply finSum_congr; intro x; apply finSum_congr; intro y; simp
  rw [hq] at h
  have hlhs : 2 * B_num * (n : Int) * (n : Int) * 2 * 2 = 8 * B_num * (n : Int) * (n : Int) := by
    have h8 : (2 : Int) * 2 * 2 = 8 := rfl
    calc 2 * B_num * (n : Int) * (n : Int) * 2 * 2
      _ = (2 * 2 * 2) * B_num * (n : Int) * (n : Int) := by ac_rfl
      _ = 8 * B_num * (n : Int) * (n : Int) := by rw [h8]
  omega

/-- Policy Class 0: `EXACT_4S2` for any `S` with `2 * |S| ≥ n` => `8 * B_num * |S|^2 ≤ B_den * dirEdges(S)`. -/
theorem sound_exact_4s2 {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    {B_num B_den : Int}
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * B_num * (n : Int) * (n : Int) * D * D < B_den * quadInt n adj w)
    (S : Fin n → Bool) (hbig : n ≤ 2 * countTrue n S) :
    8 * B_num * (countTrue n S : Int) * (countTrue n S : Int) ≤ B_den * (dirEdges n adj S : Int) := by
  let s : Int := countTrue n S
  let D : Int := 2 * s
  have hD : 0 < D := by dsimp [D, s]; omega
  let w : Fin n → Int := fun u => b2i (S u) * (n : Int)
  have hbd : ∀ u, 0 ≤ w u ∧ w u ≤ D := by
    intro u; dsimp [w, D, s]; cases S u <;> simp [b2i] <;> omega
  have hsum : 2 * finSum n w = (n : Int) * D := by
    dsimp [w, D, s]
    rw [finSum_mul_right, finSum_bool_eq_countTrue]
    ac_rfl
  have h := hfrac D hD w hbd hsum
  have hq : quadInt n adj w = (dirEdges n adj S : Int) * ((n : Int) * (n : Int)) := by
    rw [dirEdges_eq_finSum]; unfold quadInt
    rw [← finSum_mul_right]
    apply finSum_congr; intro u
    rw [← finSum_mul_right]
    apply finSum_congr; intro v
    dsimp [w]; ac_rfl
  rw [hq] at h
  have hn2 : (0 : Int) < (n : Int) * (n : Int) := Int.mul_pos (by omega) (by omega)
  have hlhs : 2 * B_num * (n : Int) * (n : Int) * D * D =
              (8 * B_num * s * s) * ((n : Int) * (n : Int)) := by
    dsimp [D]
    have h8 : (2 : Int) * 2 * 2 = 8 := rfl
    calc 2 * B_num * (n : Int) * (n : Int) * (2 * s) * (2 * s)
      _ = (2 * 2 * 2) * B_num * s * s * ((n : Int) * (n : Int)) := by ac_rfl
      _ = (8 * B_num * s * s) * ((n : Int) * (n : Int)) := by rw [h8]
  have hrhs : B_den * ((dirEdges n adj S : Int) * ((n : Int) * (n : Int))) =
              (B_den * (dirEdges n adj S : Int)) * ((n : Int) * (n : Int)) := by ac_rfl
  rw [hlhs, hrhs] at h
  have hlt := int_cancel_pos_right hn2 h
  dsimp [s] at hlt; omega

/-- Auxiliary upper bound on `quadInt` when padding subset `S` (`2 * |S| < n`) uniformly on `V \ S`. -/
theorem quadInt_pad_upper {n : Nat} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    {d0_num d0_den : Int} (hd0den : 0 < d0_den)
    (hdeg : ∀ u : Fin n, d0_den * (deg n adj u : Int) ≤ d0_num * (n : Int))
    (S : Fin n → Bool) (hsmall : 2 * countTrue n S < n) :
    let s : Int := countTrue n S
    let D : Int := 2 * ((n : Int) - s)
    let w : Fin n → Int := fun u => if S u then D else (n : Int) - 2 * s
    d0_den * quadInt n adj w ≤
      d0_den * (dirEdges n adj S : Int) * D * D + d0_num * (n : Int) * ((n : Int) - 2 * s) * D * D := by
  intro s D w
  have hDpos : 0 < D := by dsimp [D, s]; omega
  have hw_nn : ∀ u, 0 ≤ w u := by
    intro u; dsimp [w, D, s]; cases S u <;> simp <;> omega
  have hsplit : ∀ u v,
      b2i (adj u v) * w u * w v ≤
      b2i (adj u v) * (b2i (S u) * D) * (b2i (S v) * D) +
      (if S v then 0 else b2i (adj u v) * D * w v) +
      (if S u then 0 else if S v then b2i (adj u v) * D * w u else 0) := by
    intro u v
    cases hSu : S u <;> cases hSv : S v <;> cases huv : adj u v <;> simp [w, b2i, hSu, hSv, huv]
    · exact Int.mul_le_mul_of_nonneg_right (by dsimp [D, s]; omega) (by dsimp [s]; omega)
    · rw [Int.mul_comm]; exact Int.le_refl _
  have hq_le : quadInt n adj w ≤
      (dirEdges n adj S : Int) * D * D +
      2 * D * finSum n (fun v => if S v then 0 else (deg n adj v : Int) * w v) := by
    have h1 : quadInt n adj w ≤
        finSum n (fun u => finSum n (fun v => b2i (adj u v) * (b2i (S u) * D) * (b2i (S v) * D))) +
        finSum n (fun u => finSum n (fun v => if S v then 0 else b2i (adj u v) * D * w v)) +
        finSum n (fun u => finSum n (fun v => if S u then 0 else if S v then b2i (adj u v) * D * w u else 0)) := by
      unfold quadInt
      have hle := finSum_le (fun u => finSum_le (fun v => hsplit u v))
      have heq : finSum n (fun u => finSum n (fun v =>
            b2i (adj u v) * (b2i (S u) * D) * (b2i (S v) * D) +
            (if S v then 0 else b2i (adj u v) * D * w v) +
            (if S u then 0 else if S v then b2i (adj u v) * D * w u else 0))) =
          finSum n (fun u => finSum n (fun v => b2i (adj u v) * (b2i (S u) * D) * (b2i (S v) * D))) +
          finSum n (fun u => finSum n (fun v => if S v then 0 else b2i (adj u v) * D * w v)) +
          finSum n (fun u => finSum n (fun v => if S u then 0 else if S v then b2i (adj u v) * D * w u else 0)) := by
        rw [finSum_congr (fun u => by rw [finSum_add, finSum_add]), finSum_add, finSum_add]
      omega
    have ht1 : finSum n (fun u => finSum n (fun v => b2i (adj u v) * (b2i (S u) * D) * (b2i (S v) * D))) =
               (dirEdges n adj S : Int) * D * D := by
      rw [dirEdges_eq_finSum]; unfold quadInt
      rw [Int.mul_assoc, ← finSum_mul_right]
      apply finSum_congr; intro u
      rw [← finSum_mul_right]
      apply finSum_congr; intro v
      dsimp only; ac_rfl
    have ht2 : finSum n (fun u => finSum n (fun v => if S v then 0 else b2i (adj u v) * D * w v)) =
               D * finSum n (fun v => if S v then 0 else (deg n adj v : Int) * w v) := by
      rw [finSum_comm, ← finSum_mul_left]
      apply finSum_congr; intro v
      cases hSv : S v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hdegv : finSum n (fun u => b2i (adj u v)) = (deg n adj v : Int) := by
          unfold deg; rw [← finSum_bool_eq_countTrue]
          exact finSum_congr (fun u => by rw [hsym u v])
        rw [← hdegv, ← finSum_mul_right, ← finSum_mul_left]
        apply finSum_congr; intro u; ac_rfl
      · simp [finSum_zero]
    have ht3 : finSum n (fun u => finSum n (fun v => if S u then 0 else if S v then b2i (adj u v) * D * w u else 0)) ≤
               D * finSum n (fun u => if S u then 0 else (deg n adj u : Int) * w u) := by
      rw [← finSum_mul_left]
      apply finSum_le; intro u
      cases hSu : S u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hdegu : finSum n (fun v => b2i (adj u v)) = (deg n adj u : Int) := by
          unfold deg; rw [← finSum_bool_eq_countTrue]
        rw [← hdegu, ← finSum_mul_right, ← finSum_mul_left]
        apply finSum_le; intro v
        cases hSv : S v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by cases adj u v <;> simp [b2i]) (hw_nn u))
        · simp only [↓reduceIte]
          have : b2i (adj u v) * D * w u = D * (b2i (adj u v) * w u) := by ac_rfl
          rw [this]; exact Int.le_refl _
      · simp [finSum_zero]
    have h2D : 2 * D * finSum n (fun v => if S v then 0 else (deg n adj v : Int) * w v) =
               D * finSum n (fun v => if S v then 0 else (deg n adj v : Int) * w v) +
               D * finSum n (fun v => if S v then 0 else (deg n adj v : Int) * w v) := by
      have : 2 * D = D + D := by omega
      rw [this, Int.add_mul]
    rw [ht1, ht2] at h1
    omega
  have hsum_rem : finSum n (fun v => if S v then 0 else w v) = ((n : Int) - s) * ((n : Int) - 2 * s) := by
    have hp : ∀ v, (if S v then 0 else w v) = (1 - b2i (S v)) * ((n : Int) - 2 * s) := by
      intro v; dsimp [w]; cases S v <;> simp [b2i]
    rw [finSum_congr hp, finSum_mul_right, finSum_sub, finSum_const, finSum_bool_eq_countTrue]
    simp [s]
  have hdeg_sum : d0_den * finSum n (fun v => if S v then 0 else (deg n adj v : Int) * w v) ≤
                  d0_num * (n : Int) * (((n : Int) - s) * ((n : Int) - 2 * s)) := by
    rw [← hsum_rem, ← finSum_mul_left, ← finSum_mul_left]
    apply finSum_le; intro v
    cases hSv : S v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := Int.mul_le_mul_of_nonneg_right (hdeg v) (hw_nn v)
      have hl : d0_den * ((deg n adj v : Int) * w v) = d0_den * (deg n adj v : Int) * w v := by ac_rfl
      have hr : d0_num * (n : Int) * w v = d0_num * (n : Int) * w v := rfl
      rw [hl]; exact h1
    · simp
  have hmul1 := Int.mul_le_mul_of_nonneg_left hq_le (by omega : 0 ≤ d0_den)
  rw [Int.mul_add] at hmul1
  have hmul2 := Int.mul_le_mul_of_nonneg_left hdeg_sum (by omega : 0 ≤ 2 * D)
  have hre1 : d0_den * (2 * D * finSum n (fun v => if S v then 0 else (deg n adj v : Int) * w v)) =
              2 * D * (d0_den * finSum n (fun v => if S v then 0 else (deg n adj v : Int) * w v)) := by ac_rfl
  have hre2 : 2 * D * (d0_num * (n : Int) * (((n : Int) - s) * ((n : Int) - 2 * s))) =
              d0_num * (n : Int) * ((n : Int) - 2 * s) * D * D := by
    have hD2 : 2 * ((n : Int) - s) = D := rfl
    calc 2 * D * (d0_num * (n : Int) * (((n : Int) - s) * ((n : Int) - 2 * s)))
      _ = d0_num * (n : Int) * ((n : Int) - 2 * s) * (2 * ((n : Int) - s)) * D := by ac_rfl
      _ = d0_num * (n : Int) * ((n : Int) - 2 * s) * D * D := by rw [hD2]
  have hre3 : d0_den * ((dirEdges n adj S : Int) * D * D) = d0_den * (dirEdges n adj S : Int) * D * D := by ac_rfl
  omega

/-- **Policy Classes 1 & 2 (`PAD_4S2`):** Valid for EVERY subset `S`, exact integer inequality! -/
theorem sound_pad_4s2 {n : Nat} (hn : 0 < n) {adj : Fin n → Fin n → Bool}
    (hsym : ∀ u v, adj u v = adj v u)
    {B_num B_den d0_num d0_den eps_num eps_den : Int}
    (hBnum : 0 ≤ B_num) (hBden : 0 < B_den)
    (hd0num : 0 ≤ d0_num) (hd0den : 0 < d0_den)
    (hepsn : 0 < eps_num) (hepsd : 0 < eps_den)
    (hdeg : ∀ u : Fin n, d0_den * (deg n adj u : Int) ≤ d0_num * (n : Int))
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * B_num * (n : Int) * (n : Int) * D * D < B_den * quadInt n adj w)
    (S : Fin n → Bool) :
    let s : Int := countTrue n S
    let δ2 : Int := (n : Int) - 2 * s
    64 * B_num * d0_den * eps_num * eps_den * s * s ≤
      B_den * (8 * d0_den * eps_num * eps_den * (dirEdges n adj S : Int) +
        d0_num * (eps_den * eps_den * δ2 * δ2 +
                  4 * eps_num * eps_num * (n : Int) * (n : Int) +
                  4 * eps_num * eps_den * (n : Int) * δ2)) := by
  intro s δ2
  have hsq_pos : 0 ≤ eps_den * eps_den * δ2 * δ2 +
                     4 * eps_num * eps_num * (n : Int) * (n : Int) +
                     4 * eps_num * eps_den * (n : Int) * δ2 := by
    have h := int_sq_nonneg (eps_den * δ2 + 2 * eps_num * (n : Int))
    have hexp : (eps_den * δ2 + 2 * eps_num * (n : Int)) * (eps_den * δ2 + 2 * eps_num * (n : Int)) =
        eps_den * eps_den * δ2 * δ2 + 4 * eps_num * eps_num * (n : Int) * (n : Int) +
        4 * eps_num * eps_den * (n : Int) * δ2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : eps_den * δ2 * (eps_den * δ2) = eps_den * eps_den * δ2 * δ2 := by ac_rfl
      have h2 : 2 * eps_num * (n : Int) * (2 * eps_num * (n : Int)) = 4 * eps_num * eps_num * (n : Int) * (n : Int) := by
        have h4 : (2 : Int) * 2 = 4 := rfl
        calc 2 * eps_num * (n : Int) * (2 * eps_num * (n : Int))
          _ = (2 * 2) * eps_num * eps_num * (n : Int) * (n : Int) := by ac_rfl
          _ = 4 * eps_num * eps_num * (n : Int) * (n : Int) := by rw [h4]
      have h3a : eps_den * δ2 * (2 * eps_num * (n : Int)) = 2 * eps_num * eps_den * (n : Int) * δ2 := by ac_rfl
      have h3b : 2 * eps_num * (n : Int) * (eps_den * δ2) = 2 * eps_num * eps_den * (n : Int) * δ2 := by ac_rfl
      have h3c : 2 * eps_num * eps_den * (n : Int) * δ2 + 2 * eps_num * eps_den * (n : Int) * δ2 =
                 4 * eps_num * eps_den * (n : Int) * δ2 := by
        rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul]; rfl
      rw [h1, h2, h3a, h3b]; omega
    omega
  by_cases hbig : n ≤ 2 * countTrue n S
  · have hex := sound_exact_4s2 hn hfrac S hbig
    have h1 := Int.mul_le_mul_of_nonneg_left hex (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega) : 0 ≤ 8 * d0_den * eps_num * eps_den)
    have hpad_nn : 0 ≤ B_den * (d0_num * (eps_den * eps_den * δ2 * δ2 +
        4 * eps_num * eps_num * (n : Int) * (n : Int) + 4 * eps_num * eps_den * (n : Int) * δ2)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg hd0num hsq_pos)
    have hl : 8 * d0_den * eps_num * eps_den * (8 * B_num * s * s) = 64 * B_num * d0_den * eps_num * eps_den * s * s := by
      have h64 : (8 : Int) * 8 = 64 := rfl
      calc 8 * d0_den * eps_num * eps_den * (8 * B_num * s * s)
        _ = (8 * 8) * B_num * d0_den * eps_num * eps_den * s * s := by ac_rfl
        _ = 64 * B_num * d0_den * eps_num * eps_den * s * s := by rw [h64]
    have hr : 8 * d0_den * eps_num * eps_den * (B_den * (dirEdges n adj S : Int)) =
              B_den * (8 * d0_den * eps_num * eps_den * (dirEdges n adj S : Int)) := by ac_rfl
    rw [hl, hr] at h1
    rw [Int.mul_add]; omega
  · have hsmall : 2 * countTrue n S < n := by omega
    let D : Int := 2 * ((n : Int) - s)
    have hD : 0 < D := by dsimp [D, s]; omega
    let w : Fin n → Int := fun u => if S u then D else δ2
    have hbd : ∀ u, 0 ≤ w u ∧ w u ≤ D := by
      intro u; dsimp [w, D, δ2, s]; cases S u <;> simp <;> omega
    have hsum : 2 * finSum n w = (n : Int) * D := by
      have hp : ∀ u, w u = b2i (S u) * D + (1 - b2i (S u)) * δ2 := by
        intro u; dsimp [w]; cases S u <;> simp [b2i]
      rw [finSum_congr hp, finSum_add, finSum_mul_right, finSum_mul_right,
          finSum_sub, finSum_const, finSum_bool_eq_countTrue]
      have h1 : s * D + ((n : Int) - s) * δ2 = ((n : Int) - s) * (n : Int) := by
        dsimp [D, δ2]
        rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
        have a1 : s * (2 * (n : Int)) = 2 * s * (n : Int) := by ac_rfl
        have a2 : s * (2 * s) = 2 * s * s := by ac_rfl
        have b0 : s * (2 * (n : Int) - 2 * s) = 2 * s * (n : Int) - 2 * s * s := by
          rw [Int.mul_sub, a1, a2]
        have b1 : (n : Int) * ((n : Int) - 2 * s) = (n : Int) * (n : Int) - 2 * s * (n : Int) := by
          rw [Int.mul_sub]
          have hc : (n : Int) * (2 * s) = 2 * s * (n : Int) := by ac_rfl
          rw [hc]
        have b2 : s * ((n : Int) - 2 * s) = s * (n : Int) - 2 * s * s := by
          rw [Int.mul_sub]
          have hc : s * (2 * s) = 2 * s * s := by ac_rfl
          rw [hc]
        rw [b0, b1, b2]; omega
      change 2 * (s * D + ((n : Int) * 1 - s) * δ2) = (n : Int) * D
      rw [Int.mul_one, h1]; dsimp [D]; ac_rfl
    have hlo := hfrac D hD w hbd hsum
    have hhi := quadInt_pad_upper hsym hd0den hdeg S hsmall
    change d0_den * quadInt n adj w ≤ d0_den * (dirEdges n adj S : Int) * D * D + d0_num * (n : Int) * δ2 * D * D at hhi
    have hcomb : 2 * B_num * d0_den * (n : Int) * (n : Int) * (D * D) <
        B_den * (d0_den * (dirEdges n adj S : Int) + d0_num * (n : Int) * δ2) * (D * D) := by
      have h1 := Int.mul_lt_mul_of_pos_left hlo hd0den
      have h2 := Int.mul_le_mul_of_nonneg_left hhi (by omega : 0 ≤ B_den)
      have hl : d0_den * (2 * B_num * (n : Int) * (n : Int) * D * D) =
                2 * B_num * d0_den * (n : Int) * (n : Int) * (D * D) := by ac_rfl
      have hm : d0_den * (B_den * quadInt n adj w) = B_den * (d0_den * quadInt n adj w) := by ac_rfl
      have hr : B_den * (d0_den * (dirEdges n adj S : Int) * D * D + d0_num * (n : Int) * δ2 * D * D) =
                B_den * (d0_den * (dirEdges n adj S : Int) + d0_num * (n : Int) * δ2) * (D * D) := by
        rw [Int.mul_assoc B_den, Int.add_mul]; congr 1 <;> ac_rfl
      omega
    have hcancel_lt := int_cancel_pos_right (Int.mul_pos hD hD) hcomb
    have hs4 : 4 * s * s ≤ (n : Int) * (n : Int) := by
      have h1 : 2 * s ≤ (n : Int) := by dsimp [s]; omega
      have h2 := Int.mul_le_mul h1 h1 (by dsimp [s]; omega) (by omega)
      have h4 : (2 * s) * (2 * s) = 4 * s * s := by
        have : (2 : Int) * 2 = 4 := rfl
        calc (2 * s) * (2 * s) = (2 * 2) * s * s := by ac_rfl
          _ = 4 * s * s := by rw [this]
      omega
    have hstep1 : 8 * B_num * d0_den * s * s ≤
        B_den * (d0_den * (dirEdges n adj S : Int) + d0_num * (n : Int) * δ2) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hs4 (Int.mul_nonneg (by omega : 0 ≤ 2 * B_num) (by omega : 0 ≤ d0_den))
      have ha : 2 * B_num * d0_den * (4 * s * s) = 8 * B_num * d0_den * s * s := by
        have h8 : (2 : Int) * 4 = 8 := rfl
        calc 2 * B_num * d0_den * (4 * s * s) = (2 * 4) * B_num * d0_den * s * s := by ac_rfl
          _ = 8 * B_num * d0_den * s * s := by rw [h8]
      have hb : 2 * B_num * d0_den * ((n : Int) * (n : Int)) = 2 * B_num * d0_den * (n : Int) * (n : Int) := by ac_rfl
      omega
    have hsq_ge : 8 * eps_num * eps_den * (n : Int) * δ2 ≤
        eps_den * eps_den * δ2 * δ2 + 4 * eps_num * eps_num * (n : Int) * (n : Int) +
        4 * eps_num * eps_den * (n : Int) * δ2 := by
      have h := int_sq_nonneg (eps_den * δ2 - 2 * eps_num * (n : Int))
      have hexp_gen : ∀ d : Int, (eps_den * d - 2 * eps_num * (n : Int)) * (eps_den * d - 2 * eps_num * (n : Int)) =
          eps_den * eps_den * d * d + 4 * eps_num * eps_num * (n : Int) * (n : Int) -
          4 * eps_num * eps_den * (n : Int) * d := by
        intro d
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have h1 : eps_den * d * (eps_den * d) = eps_den * eps_den * d * d := by ac_rfl
        have h2 : 2 * eps_num * (n : Int) * (2 * eps_num * (n : Int)) = 4 * eps_num * eps_num * (n : Int) * (n : Int) := by
          have h4 : (2 : Int) * 2 = 4 := rfl
          calc 2 * eps_num * (n : Int) * (2 * eps_num * (n : Int))
            _ = (2 * 2) * eps_num * eps_num * (n : Int) * (n : Int) := by ac_rfl
            _ = 4 * eps_num * eps_num * (n : Int) * (n : Int) := by rw [h4]
        have h3a : eps_den * d * (2 * eps_num * (n : Int)) = 2 * eps_num * eps_den * (n : Int) * d := by ac_rfl
        have h3b : 2 * eps_num * (n : Int) * (eps_den * d) = 2 * eps_num * eps_den * (n : Int) * d := by ac_rfl
        have h3c : 2 * eps_num * eps_den * (n : Int) * d + 2 * eps_num * eps_den * (n : Int) * d =
                   4 * eps_num * eps_den * (n : Int) * d := by
          rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul]; rfl
        rw [h1, h2, h3a, h3b]; omega
      have hexp := hexp_gen δ2
      have h8 : 8 * eps_num * eps_den * (n : Int) * δ2 =
                4 * eps_num * eps_den * (n : Int) * δ2 + 4 * eps_num * eps_den * (n : Int) * δ2 := by
        rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, ← Int.add_mul]; rfl
      omega
    have hmul := Int.mul_le_mul_of_nonneg_left hstep1 (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega) : 0 ≤ 8 * eps_num * eps_den)
    have hl : 8 * eps_num * eps_den * (8 * B_num * d0_den * s * s) =
              64 * B_num * d0_den * eps_num * eps_den * s * s := by
      have h64 : (8 : Int) * 8 = 64 := rfl
      calc 8 * eps_num * eps_den * (8 * B_num * d0_den * s * s)
        _ = (8 * 8) * B_num * d0_den * eps_num * eps_den * s * s := by ac_rfl
        _ = 64 * B_num * d0_den * eps_num * eps_den * s * s := by rw [h64]
    have hr : 8 * eps_num * eps_den * (B_den * (d0_den * (dirEdges n adj S : Int) + d0_num * (n : Int) * δ2)) =
              B_den * (8 * d0_den * eps_num * eps_den * (dirEdges n adj S : Int) +
                       d0_num * (8 * eps_num * eps_den * (n : Int) * δ2)) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      congr 1 <;> ac_rfl
    rw [hl, hr] at hmul
    have hpad := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hsq_ge hd0num) (by omega : 0 ≤ B_den)
    rw [Int.mul_add] at hmul ⊢
    omega

/-- **Policy Class 3 (`EXACT_TAU`):** Disjoint `Fix, Fill` with `2|Fix| ≤ n` and `n ≤ 2(|Fix|+|Fill|)`. -/
theorem sound_exact_tau {n : Nat} {adj : Fin n → Fin n → Bool}
    {B_num B_den : Int}
    (hfrac : ∀ (D : Int), 0 < D → ∀ (w : Fin n → Int),
      (∀ u, 0 ≤ w u ∧ w u ≤ D) → 2 * finSum n w = (n : Int) * D →
      2 * B_num * (n : Int) * (n : Int) * D * D < B_den * quadInt n adj w)
    (Fix Fill : Fin n → Bool)
    (hdisj : ∀ u, Fix u = true → Fill u = false)
    (hfix : 2 * countTrue n Fix ≤ n)
    (hcov : n ≤ 2 * (countTrue n Fix + countTrue n Fill)) :
    let a : Int := countTrue n Fix
    let c : Int := countTrue n Fill
    let w : Fin n → Int := fun u => 2 * c * b2i (Fix u) + ((n : Int) - 2 * a) * b2i (Fill u)
    8 * B_num * (n : Int) * (n : Int) * c * c ≤ B_den * quadInt n adj w := by
  intro a c w
  by_cases hc0 : countTrue n Fill = 0
  · have hcz : c = 0 := by dsimp [c]; omega
    have hw0 : ∀ u, w u = 0 := by
      intro u
      have hfu : b2i (Fill u) = 0 := by
        cases hFu : Fill u with
        | false => rfl
        | true =>
          have h1 : 1 ≤ (countTrue n Fill : Int) := by
            rw [← finSum_bool_eq_countTrue]
            have hle : finSum n (fun z => if z = u then (1 : Int) else 0) ≤ finSum n (fun z => b2i (Fill z)) := by
              apply finSum_le; intro z
              by_cases hz : z = u
              · subst hz; simp [b2i, hFu]
              · simp [hz]; cases Fill z <;> simp [b2i]
            rw [finSum_ite_eq] at hle; exact hle
          omega
      dsimp [w]; rw [hcz, hfu]; simp
    have hq0 : quadInt n adj w = 0 := by
      unfold quadInt
      have h0 : ∀ u v : Fin n, b2i (adj u v) * w u * w v = 0 := fun u v => by rw [hw0 u, hw0 v]; simp
      rw [finSum_congr (fun u => by rw [finSum_congr (fun v => h0 u v), finSum_zero]), finSum_zero]
    rw [hcz, hq0]; simp
  · have hD : 0 < 2 * c := by dsimp [c]; omega
    have hbd : ∀ u, 0 ≤ w u ∧ w u ≤ 2 * c := by
      intro u; dsimp [w]
      cases hFx : Fix u with
      | true =>
        rw [hdisj u hFx]; simp [b2i]; omega
      | false =>
        cases hFl : Fill u <;> simp [b2i] <;> dsimp [a, c] <;> omega
    have hsum : 2 * finSum n w = (n : Int) * (2 * c) := by
      dsimp [w]
      rw [finSum_add, finSum_mul_left, finSum_mul_left, finSum_bool_eq_countTrue, finSum_bool_eq_countTrue]
      have h1 : 2 * c * (countTrue n Fix : Int) = 2 * a * c := by dsimp [a]; ac_rfl
      have h2 : ((n : Int) - 2 * a) * (countTrue n Fill : Int) = (n : Int) * c - 2 * a * c := by
        dsimp [c]; rw [Int.sub_mul]
      have h3 : (n : Int) * (2 * c) = 2 * ((n : Int) * c) := by ac_rfl
      omega
    have h := hfrac (2 * c) hD w hbd hsum
    have hlhs : 2 * B_num * (n : Int) * (n : Int) * (2 * c) * (2 * c) =
                8 * B_num * (n : Int) * (n : Int) * c * c := by
      have h8 : (2 : Int) * 2 * 2 = 8 := rfl
      calc 2 * B_num * (n : Int) * (n : Int) * (2 * c) * (2 * c)
        _ = (2 * 2 * 2) * B_num * (n : Int) * (n : Int) * c * c := by ac_rfl
        _ = 8 * B_num * (n : Int) * (n : Int) * c * c := by rw [h8]
    omega

end NutzV9.Finite
