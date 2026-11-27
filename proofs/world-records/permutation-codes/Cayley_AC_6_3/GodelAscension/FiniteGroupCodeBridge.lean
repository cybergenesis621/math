/-
  GodelAscension.FiniteGroupCodeBridge — Universal Pure Lean 4 Init Combinatorial-to-SDP
  Bridge for Finite-Group Metric Codes (2-Point & 3-Point Conjugation-Invariant Hierarchies).

  ZERO Mathlib dependency, ZERO `sorry`, ZERO `native_decide`, ZERO `axiom` declarations.
  Imports ONLY `GodelAscension.CoreKernel`.

  Closes the combinatorial gap from raw finite-group codes (`C : List (Fin N)`, `C.Nodup`,
  `∀ u ∈ C, ∀ v ∈ C, u ≠ v → allowed (u⁻¹ * v) = true`) directly into
  `GodelAscension.CoreKernel.IsGramPSD` and `GodelAscension.CoreKernel.sdp_gram_upper_bound`:

    1. Pure-Init finite-sum bijection reindexing (`sumInt_bij`, `sumInt_fin_prod`) &
       indicator-sum lemmas (`sumInt_codeInd_eq_length`).
    2. Direct sum-of-squares Gram PSD bridges (`vector_family_isGramPSD`,
       `double_gram_isGramPSD`, `diag_block_isGramPSD`) proving `IsGramPSD` over `Int`
       with zero floating-point or rational denominator trust.
    3. General finite group `FinGroup N` with conjugation action & exact `S_3` triple
       symmetry (`sumInt_triple_s3`, `sumInt_pair_s3`).
    4. Universal 3-Point Conjugation-Invariant `GroupOrbitScheme` proving AUTOMATICALLY
       for EVERY valid finite-group code `C`:
         - `scheme_m1_isGramPSD`  (positive 3-point conditioned subgroup-orbit Gram blocks `M_1`),
         - `scheme_m2_isGramPSD`  (negative 3-point complement subgroup-orbit Gram blocks `M_2`),
         - `scheme_p_le_p0`       (exact orbit density cap `P(r) ≤ P(0)`),
         - `scheme_mono_le`       (exact 3-point-to-2-point monotonicity `P(r3) ≤ P(r2)`),
         - `scheme_code_length_bound` (derives `C.length ≤ M` directly from any
           `CoreKernel.sdp_gram_upper_bound` certificate with ZERO `IsGramPSD` hypothesis left!).
-/

import GodelAscension.CoreKernel

namespace GodelAscension.FiniteGroupCodeBridge

open GodelAscension.CoreKernel

-- ============================================================================
-- 1. Pure-Init Finite-Sum Utilities: Indicators, Bijections, & Product Sums
-- ============================================================================

theorem sumInt_const {k : Nat} (c : Int) :
    sumInt (k := k) (fun _ => c) = (k : Int) * c := by
  induction k with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, ih]
    have hnat : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem sumInt_indicator {N : Nat} (x : Fin N) (v : Int) :
    sumInt (fun i : Fin N => if i = x then v else 0) = v := by
  have aux : ∀ (k : Nat) (hk : k ≤ N),
      sumInt (k := k) (fun i : Fin k => if (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin N) = x then v else 0) =
      if x.val < k then v else 0 := by
    intro k hk
    induction k with
    | zero => simp [sumInt]
    | succ m ih =>
      simp only [sumInt, Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : x.val < m
      · have hne : (⟨m, hk⟩ : Fin N) ≠ x := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv; omega
        have hlt1 : x.val < m + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : m = x.val
        · have hfin : (⟨m, hk⟩ : Fin N) = x := Fin.ext heq
          have hlt1 : x.val < m + 1 := by omega
          simp [hlt, hfin, hlt1]
        · have hne : (⟨m, hk⟩ : Fin N) ≠ x := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv; omega
          have hge1 : ¬ x.val < m + 1 := by omega
          simp [hlt, hne, hge1]
  have h := aux N (Nat.le_refl N)
  simp only [x.isLt, ↓reduceIte] at h
  exact h

theorem sumInt_indicator_symm {N : Nat} (x : Fin N) (v : Int) :
    sumInt (fun i : Fin N => if x = i then v else 0) = v := by
  have hc : sumInt (fun i : Fin N => if x = i then v else 0) =
            sumInt (fun i : Fin N => if i = x then v else 0) := by
    apply sumInt_congr; intro i
    by_cases h : i = x
    · subst h; simp
    · have h' : x ≠ i := Ne.symm h
      simp [h, h']
  rw [hc]
  exact sumInt_indicator x v

/-- Exact finite-sum reindexing along ANY bijection `σ : Fin N → Fin N`. -/
theorem sumInt_bij {N : Nat}
    (σ σ_inv : Fin N → Fin N)
    (hl : ∀ i : Fin N, σ_inv (σ i) = i)
    (hr : ∀ j : Fin N, σ (σ_inv j) = j)
    (f : Fin N → Int) :
    sumInt (fun i : Fin N => f (σ i)) = sumInt f := by
  have h1 : sumInt (fun i : Fin N => f (σ i)) =
            sumInt (fun i : Fin N => sumInt (fun j : Fin N => if j = σ i then f j else 0)) := by
    apply sumInt_congr; intro i
    exact (sumInt_indicator (σ i) (f (σ i))).symm.trans (by
      apply sumInt_congr; intro j
      by_cases hj : j = σ i
      · subst hj; simp
      · simp [hj])
  rw [h1, sumInt_swap]
  apply sumInt_congr; intro j
  have h2 : sumInt (fun i : Fin N => if j = σ i then f j else 0) =
            sumInt (fun i : Fin N => if i = σ_inv j then f j else 0) := by
    apply sumInt_congr; intro i
    by_cases hij : j = σ i
    · have hi : i = σ_inv j := by rw [hij, hl i]
      rw [if_pos hij, if_pos hi]
    · have hi : i ≠ σ_inv j := by
        intro h; apply hij; rw [h, hr j]
      rw [if_neg hij, if_neg hi]
  rw [h2]
  exact sumInt_indicator (σ_inv j) (f j)

theorem sumInt_cast {a b : Nat} (h : a = b) (f : Fin a → Int) :
    sumInt f = sumInt (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  cases h
  rfl

/-- Exact splitting of `sumInt` over `a + b` into two contiguous sums. -/
theorem sumInt_add_range {a b : Nat} (f : Fin (a + b) → Int) :
    sumInt f =
    sumInt (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
    sumInt (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp [sumInt]
  | succ m ih =>
    have h1 : sumInt (k := a + (m + 1)) f =
              sumInt (k := a + m) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
              f ⟨a + m, by omega⟩ := rfl
    rw [h1, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    simp only [sumInt, Fin.val_castSucc, Fin.val_last]
    omega

/-- Exact flattening of a double sum `Fin m → Fin n → Int` into a single sum over `Fin (m * n)`. -/
theorem sumInt_fin_prod {m n : Nat} (hn : 0 < n) (f : Fin m → Fin n → Int) :
    sumInt (fun idx : Fin (m * n) =>
      f ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm m n))⟩
        ⟨idx.val % n, Nat.mod_lt idx.val hn⟩) =
    sumInt (fun i : Fin m => sumInt (fun j : Fin n => f i j)) := by
  induction m with
  | zero =>
    rw [sumInt_cast (Nat.zero_mul n)]
    rfl
  | succ k ih =>
    have hmul : (k + 1) * n = k * n + n := Nat.succ_mul k n
    let g : Fin (k * n + n) → Int := fun idx =>
      f ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (hmul.symm.trans (Nat.mul_comm (k + 1) n)))⟩
        ⟨idx.val % n, Nat.mod_lt idx.val hn⟩
    have hcast :
        sumInt (fun idx : Fin ((k + 1) * n) =>
          f ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm (k + 1) n))⟩
            ⟨idx.val % n, Nat.mod_lt idx.val hn⟩) =
        sumInt g := by
      rw [sumInt_cast hmul]
    rw [hcast, sumInt_add_range]
    have hleft :
        sumInt (fun i : Fin (k * n) => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
        sumInt (fun i : Fin k => sumInt (fun j : Fin n => f i.castSucc j)) := by
      have hc :
          sumInt (fun i : Fin (k * n) => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
          sumInt (fun idx : Fin (k * n) =>
            f (⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k n))⟩ : Fin k).castSucc
              ⟨idx.val % n, Nat.mod_lt idx.val hn⟩) := by
        apply sumInt_congr; intro idx
        rfl
      rw [hc]
      exact ih (fun i j => f i.castSucc j)
    have hright :
        sumInt (fun j : Fin n => g ⟨k * n + j.val, Nat.add_lt_add_left j.isLt (k * n)⟩) =
        sumInt (fun j : Fin n => f (Fin.last k) j) := by
      apply sumInt_congr; intro j
      dsimp only [g]
      have hdiv : (k * n + j.val) / n = k := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (k * n + j.val) % n = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hmod
    rw [hleft, hright]
    rfl

-- ============================================================================
-- 2. Combinatorial Code Indicator (`List (Fin N)`) & Length Identities
-- ============================================================================

def memBool {N : Nat} (C : List (Fin N)) (u : Fin N) : Bool :=
  C.any (fun v => decide (v = u))

def codeInd {N : Nat} (C : List (Fin N)) (u : Fin N) : Int :=
  if memBool C u then 1 else 0

theorem memBool_true_iff {N : Nat} (C : List (Fin N)) (u : Fin N) :
    memBool C u = true ↔ u ∈ C := by
  unfold memBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, heq⟩
    have hvu : v = u := of_decide_eq_true heq
    rw [← hvu]; exact hv
  · intro hu
    exact ⟨u, hu, decide_eq_true rfl⟩

theorem memBool_false_iff {N : Nat} (C : List (Fin N)) (u : Fin N) :
    memBool C u = false ↔ u ∉ C := by
  constructor
  · intro hf hu
    have ht := (memBool_true_iff C u).mpr hu
    rw [hf] at ht; exact Bool.false_ne_true ht
  · intro hne
    cases hm : memBool C u
    · rfl
    · exact False.elim (hne ((memBool_true_iff C u).mp hm))

theorem codeInd_eq_one_iff {N : Nat} (C : List (Fin N)) (u : Fin N) :
    codeInd C u = 1 ↔ u ∈ C := by
  unfold codeInd
  cases hm : memBool C u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => by omega, fun hu => False.elim ((memBool_false_iff C u).mp hm hu)⟩
  · simp only [↓reduceIte]
    exact ⟨fun _ => (memBool_true_iff C u).mp hm, fun _ => trivial⟩

theorem codeInd_eq_zero_iff {N : Nat} (C : List (Fin N)) (u : Fin N) :
    codeInd C u = 0 ↔ u ∉ C := by
  unfold codeInd
  cases hm : memBool C u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => (memBool_false_iff C u).mp hm, fun _ => trivial⟩
  · simp only [↓reduceIte]
    exact ⟨fun h => by omega, fun hnu => False.elim (hnu ((memBool_true_iff C u).mp hm))⟩

theorem codeInd_zero_or_one {N : Nat} (C : List (Fin N)) (u : Fin N) :
    codeInd C u = 0 ∨ codeInd C u = 1 := by
  unfold codeInd
  cases memBool C u
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem codeInd_nonneg {N : Nat} (C : List (Fin N)) (u : Fin N) :
    0 ≤ codeInd C u := by
  rcases codeInd_zero_or_one C u with h | h <;> omega

theorem codeInd_le_one {N : Nat} (C : List (Fin N)) (u : Fin N) :
    codeInd C u ≤ 1 := by
  rcases codeInd_zero_or_one C u with h | h <;> omega

theorem codeInd_sq {N : Nat} (C : List (Fin N)) (u : Fin N) :
    codeInd C u * codeInd C u = codeInd C u := by
  rcases codeInd_zero_or_one C u with h | h <;> rw [h] <;> rfl

theorem one_sub_codeInd_nonneg {N : Nat} (C : List (Fin N)) (u : Fin N) :
    0 ≤ 1 - codeInd C u := by
  rcases codeInd_zero_or_one C u with h | h <;> omega

/-- For any duplicate-free code `C : List (Fin N)`, `∑_u codeInd C u = C.length`. -/
theorem sumInt_codeInd_eq_length {N : Nat} :
    ∀ (C : List (Fin N)), C.Nodup → sumInt (codeInd C) = (C.length : Int)
  | [], _ => by
    have h0 : sumInt (codeInd (N := N) []) = sumInt (k := N) (fun _ => 0) := by
      apply sumInt_congr; intro u; rfl
    rw [h0, sumInt_zero]; rfl
  | a :: rest, hnd => by
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hsplit : ∀ u : Fin N, codeInd (a :: rest) u = (if u = a then 1 else 0) + codeInd rest u := by
      intro u
      by_cases hua : u = a
      · subst hua
        have h1 : codeInd (u :: rest) u = 1 := (codeInd_eq_one_iff (u :: rest) u).mpr (List.mem_cons_self ..)
        have h2 : codeInd rest u = 0 := (codeInd_eq_zero_iff rest u).mpr ha_not
        simp [h1, h2]
      · simp only [hua, ↓reduceIte, Int.zero_add]
        by_cases hur : u ∈ rest
        · have h1 : codeInd (a :: rest) u = 1 := (codeInd_eq_one_iff _ _).mpr (List.mem_cons_of_mem a hur)
          have h2 : codeInd rest u = 1 := (codeInd_eq_one_iff _ _).mpr hur
          rw [h1, h2]
        · have h1 : codeInd (a :: rest) u = 0 := (codeInd_eq_zero_iff _ _).mpr (by
            intro hm; cases hm with
            | head => exact hua rfl
            | tail _ htl => exact hur htl)
          have h2 : codeInd rest u = 0 := (codeInd_eq_zero_iff _ _).mpr hur
          rw [h1, h2]
    rw [sumInt_congr hsplit, sumInt_add, sumInt_indicator a 1, sumInt_codeInd_eq_length rest hrest_nd]
    simp only [List.length_cons]
    omega

-- ============================================================================
-- 3. Universal Sum-of-Squares Gram PSD Bridges into `CoreKernel.IsGramPSD`
-- ============================================================================

/-- Direct sum-of-squares Gram PSD bridge over `Int`. -/
theorem vector_family_isGramPSD {G_orb : Nat}
    (b : LdltMatBlock G_orb) (p : Fin G_orb → Int)
    (s : Nat) (w : Fin s → Int) (V : Fin b.dim → Fin s → Int)
    (hw : ∀ c : Fin s, 0 ≤ w c)
    (hmatch : ∀ i j : Fin b.dim,
      sumInt (fun r => p r * b.A r i j) =
      sumInt (fun c => w c * (V i c * V j c))) :
    IsGramPSD (α := Int) b p := by
  refine ⟨s, w, V, hw, ?_⟩
  intro i j
  simp only [sumRing_Int, rIntCast_Int]
  exact hmatch i j

/-- Double-indexed sum-of-squares Gram PSD bridge (`∑_{u : Fin m} ∑_{g : Fin n} w u g * V i u g * V j u g`). -/
theorem double_gram_isGramPSD {G_orb m n : Nat} (hn : 0 < n)
    (b : LdltMatBlock G_orb) (p : Fin G_orb → Int)
    (w : Fin m → Fin n → Int) (V : Fin b.dim → Fin m → Fin n → Int)
    (hw : ∀ u g, 0 ≤ w u g)
    (hmatch : ∀ i j : Fin b.dim,
      sumInt (fun r => p r * b.A r i j) =
      sumInt (fun u : Fin m => sumInt (fun g : Fin n => w u g * (V i u g * V j u g)))) :
    IsGramPSD (α := Int) b p := by
  apply vector_family_isGramPSD b p (m * n)
    (fun idx => w ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm m n))⟩
                  ⟨idx.val % n, Nat.mod_lt idx.val hn⟩)
    (fun i idx => V i ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm m n))⟩
                      ⟨idx.val % n, Nat.mod_lt idx.val hn⟩)
  · intro idx; exact hw _ _
  · intro i j
    rw [hmatch i j]
    exact (sumInt_fin_prod hn (fun u g => w u g * (V i u g * V j u g))).symm

/-- Any nonnegative diagonal matrix block is AUTOMATICALLY `IsGramPSD (α := Int)`. -/
theorem diag_block_isGramPSD {G_orb : Nat}
    (b : LdltMatBlock G_orb) (p : Fin G_orb → Int)
    (diag : Fin b.dim → Int)
    (hdiag_nn : ∀ i : Fin b.dim, 0 ≤ diag i)
    (hmatch : ∀ i j : Fin b.dim,
      sumInt (fun r => p r * b.A r i j) = if i = j then diag i else 0) :
    IsGramPSD (α := Int) b p := by
  apply vector_family_isGramPSD b p b.dim diag (fun i c => if i = c then 1 else 0) hdiag_nn
  intro i j
  rw [hmatch i j]
  have hterm : ∀ c : Fin b.dim,
      diag c * ((if i = c then (1 : Int) else 0) * (if j = c then (1 : Int) else 0)) =
      if c = i then (if i = j then diag i else 0) else 0 := by
    intro c
    by_cases hci : c = i
    · subst hci
      by_cases hij : c = j
      · subst hij; simp
      · have hji : j ≠ c := Ne.symm hij
        simp [hij, hji]
    · have hic : i ≠ c := Ne.symm hci
      simp [hci, hic]
  rw [sumInt_congr hterm, sumInt_indicator i]

-- ============================================================================
-- 4. Finite Group `FinGroup N`, Conjugation Action, & Exact `S_3` Triple Symmetry
-- ============================================================================

structure FinGroup (N : Nat) where
  e : Fin N
  mul : Fin N → Fin N → Fin N
  inv : Fin N → Fin N
  mul_assoc     : ∀ a b c : Fin N, mul (mul a b) c = mul a (mul b c)
  mul_e_left    : ∀ a : Fin N, mul e a = a
  mul_e_right   : ∀ a : Fin N, mul a e = a
  mul_inv_left  : ∀ a : Fin N, mul (inv a) a = e
  mul_inv_right : ∀ a : Fin N, mul a (inv a) = e

namespace FinGroup

variable {N : Nat} (G : FinGroup N)

def conj (g x : Fin N) : Fin N :=
  G.mul (G.mul g x) (G.inv g)

theorem mul_left_cancel {a b c : Fin N} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_inv_left, G.mul_e_left, G.mul_e_left] at h1
  exact h1

theorem mul_right_cancel {a b c : Fin N} (h : G.mul b a = G.mul c a) : b = c := by
  have h1 := congrArg (fun z => G.mul z (G.inv a)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv_right, G.mul_e_right, G.mul_e_right] at h1
  exact h1

theorem inv_unique {a b : Fin N} (h : G.mul a b = G.e) : G.inv a = b := by
  apply G.mul_left_cancel (a := a)
  rw [G.mul_inv_right, h]

theorem inv_e : G.inv G.e = G.e :=
  G.inv_unique (G.mul_e_left G.e)

theorem inv_inv (a : Fin N) : G.inv (G.inv a) = a :=
  G.inv_unique (G.mul_inv_left a)

theorem inv_mul (a b : Fin N) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply G.inv_unique
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv_right, G.mul_e_left, G.mul_inv_right]

theorem conj_e_left (x : Fin N) : G.conj G.e x = x := by
  unfold conj; rw [G.mul_e_left, G.inv_e, G.mul_e_right]

theorem conj_e_right (g : Fin N) : G.conj g G.e = G.e := by
  unfold conj; rw [G.mul_e_right, G.mul_inv_right]

theorem conj_mul (g x y : Fin N) : G.conj g (G.mul x y) = G.mul (G.conj g x) (G.conj g y) := by
  unfold conj
  rw [G.mul_assoc (G.mul g x), ← G.mul_assoc (G.inv g), ← G.mul_assoc (G.inv g), G.mul_inv_left,
      G.mul_e_left, ← G.mul_assoc, ← G.mul_assoc]

theorem conj_inv (g x : Fin N) : G.conj g (G.inv x) = G.inv (G.conj g x) := by
  apply Eq.symm
  apply G.inv_unique
  rw [← G.conj_mul, G.mul_inv_right, G.conj_e_right]

theorem conj_conj (g h x : Fin N) : G.conj g (G.conj h x) = G.conj (G.mul g h) x := by
  unfold conj
  rw [G.inv_mul, ← G.mul_assoc, ← G.mul_assoc, ← G.mul_assoc]

theorem conj_inv_left (g x : Fin N) : G.conj (G.inv g) (G.conj g x) = x := by
  rw [G.conj_conj, G.mul_inv_left, G.conj_e_left]

theorem conj_inv_right (g x : Fin N) : G.conj g (G.conj (G.inv g) x) = x := by
  rw [G.conj_conj, G.mul_inv_right, G.conj_e_left]

theorem sumInt_mul_left_bij (a : Fin N) (f : Fin N → Int) :
    sumInt (fun x : Fin N => f (G.mul a x)) = sumInt f :=
  sumInt_bij (G.mul a) (G.mul (G.inv a))
    (fun x => by rw [← G.mul_assoc, G.mul_inv_left, G.mul_e_left])
    (fun x => by rw [← G.mul_assoc, G.mul_inv_right, G.mul_e_left]) f

theorem sumInt_mul_right_bij (a : Fin N) (f : Fin N → Int) :
    sumInt (fun x : Fin N => f (G.mul x a)) = sumInt f :=
  sumInt_bij (fun x => G.mul x a) (fun x => G.mul x (G.inv a))
    (fun x => by rw [G.mul_assoc, G.mul_inv_right, G.mul_e_right])
    (fun x => by rw [G.mul_assoc, G.mul_inv_left, G.mul_e_right]) f

theorem sumInt_inv_bij (f : Fin N → Int) :
    sumInt (fun x : Fin N => f (G.inv x)) = sumInt f :=
  sumInt_bij G.inv G.inv G.inv_inv G.inv_inv f

theorem sumInt_conj_bij (g : Fin N) (f : Fin N → Int) :
    sumInt (fun x : Fin N => f (G.conj g x)) = sumInt f :=
  sumInt_bij (G.conj g) (G.conj (G.inv g)) (G.conj_inv_left g) (G.conj_inv_right g) f

/-- Exact `S_3` action on ordered relative pairs `(z1, z2) = (u⁻¹v, u⁻¹w)` induced by
    permuting the triple `(u, v, w)`. -/
def s3Act (s : Fin 6) (z1 z2 : Fin N) : Fin N × Fin N :=
  match s.val with
  | 0 => (z1, z2)
  | 1 => (z2, z1)
  | 2 => (G.inv z1, G.mul (G.inv z1) z2)
  | 3 => (G.mul (G.inv z1) z2, G.inv z1)
  | 4 => (G.inv z2, G.mul (G.inv z2) z1)
  | _ => (G.mul (G.inv z2) z1, G.inv z2)

theorem rel_inv_self (u v : Fin N) :
    G.inv (G.mul (G.inv u) v) = G.mul (G.inv v) u := by
  rw [G.inv_mul, G.inv_inv]

theorem rel_diff (u v w : Fin N) :
    G.mul (G.inv (G.mul (G.inv u) v)) (G.mul (G.inv u) w) = G.mul (G.inv v) w := by
  rw [G.rel_inv_self, G.mul_assoc, ← G.mul_assoc u, G.mul_inv_right, G.mul_e_left]

/-- Exact `S_3` symmetrization of ANY triple sum `∑_{u,v,w} x u * x v * x w * F (u⁻¹v) (u⁻¹w)`. -/
theorem sumInt_triple_s3 (x : Fin N → Int) (F : Fin N → Fin N → Int) :
    6 * sumInt (fun u => sumInt (fun v => sumInt (fun w =>
          x u * x v * x w * F (G.mul (G.inv u) v) (G.mul (G.inv u) w)))) =
    sumInt (fun u => sumInt (fun v => sumInt (fun w =>
      x u * x v * x w *
      sumInt (fun s : Fin 6 =>
        F (G.s3Act s (G.mul (G.inv u) v) (G.mul (G.inv u) w)).1
          (G.s3Act s (G.mul (G.inv u) v) (G.mul (G.inv u) w)).2)))) := by
  let S (f : Fin N → Fin N → Fin N → Int) : Int :=
    sumInt (fun u => sumInt (fun v => sumInt (fun w => f u v w)))
  let base (u v w : Fin N) : Int :=
    x u * x v * x w * F (G.mul (G.inv u) v) (G.mul (G.inv u) w)
  have h1 : S (fun u v w => x u * x v * x w * F (G.mul (G.inv u) w) (G.mul (G.inv u) v)) = S base := by
    dsimp only [S, base]
    apply sumInt_congr; intro u
    rw [sumInt_swap]
    apply sumInt_congr; intro v
    apply sumInt_congr; intro w
    have hmul : x u * x w * x v = x u * x v * x w := by
      rw [Int.mul_assoc (x u), Int.mul_comm (x w), ← Int.mul_assoc]
    rw [hmul]
  have h2 : S (fun u v w => x u * x v * x w * F (G.mul (G.inv v) u) (G.mul (G.inv v) w)) = S base := by
    dsimp only [S, base]
    rw [sumInt_swap]
    apply sumInt_congr; intro v
    apply sumInt_congr; intro u
    apply sumInt_congr; intro w
    have hmul : x u * x v * x w = x v * x u * x w := by
      rw [Int.mul_comm (x u) (x v)]
    rw [hmul]
  have h3 : S (fun u v w => x u * x v * x w * F (G.mul (G.inv v) w) (G.mul (G.inv v) u)) = S base := by
    dsimp only [S, base]
    rw [sumInt_swap]
    apply sumInt_congr; intro v
    rw [sumInt_swap]
    apply sumInt_congr; intro w
    apply sumInt_congr; intro u
    have hmul : x u * x v * x w = x v * x w * x u := by
      rw [Int.mul_comm (x u) (x v), Int.mul_assoc (x v), Int.mul_comm (x u) (x w), ← Int.mul_assoc]
    rw [hmul]
  have h4 : S (fun u v w => x u * x v * x w * F (G.mul (G.inv w) u) (G.mul (G.inv w) v)) = S base := by
    dsimp only [S, base]
    have hsw : sumInt (fun u => sumInt (fun v => sumInt (fun w =>
                 x u * x v * x w * F (G.mul (G.inv w) u) (G.mul (G.inv w) v)))) =
               sumInt (fun w => sumInt (fun u => sumInt (fun v =>
                 x u * x v * x w * F (G.mul (G.inv w) u) (G.mul (G.inv w) v)))) := by
      have s1 : sumInt (fun u => sumInt (fun v => sumInt (fun w =>
                  x u * x v * x w * F (G.mul (G.inv w) u) (G.mul (G.inv w) v)))) =
                sumInt (fun u => sumInt (fun w => sumInt (fun v =>
                  x u * x v * x w * F (G.mul (G.inv w) u) (G.mul (G.inv w) v)))) := by
        apply sumInt_congr; intro u; exact sumInt_swap _
      rw [s1, sumInt_swap]
    rw [hsw]
    apply sumInt_congr; intro w
    apply sumInt_congr; intro u
    apply sumInt_congr; intro v
    have hmul : x u * x v * x w = x w * x u * x v := by
      rw [Int.mul_comm (x u * x v) (x w), ← Int.mul_assoc]
    rw [hmul]
  have h5 : S (fun u v w => x u * x v * x w * F (G.mul (G.inv w) v) (G.mul (G.inv w) u)) = S base := by
    dsimp only [S, base]
    have hsw : sumInt (fun u => sumInt (fun v => sumInt (fun w =>
                 x u * x v * x w * F (G.mul (G.inv w) v) (G.mul (G.inv w) u)))) =
               sumInt (fun w => sumInt (fun v => sumInt (fun u =>
                 x u * x v * x w * F (G.mul (G.inv w) v) (G.mul (G.inv w) u)))) := by
      have s1 : sumInt (fun u => sumInt (fun v => sumInt (fun w =>
                  x u * x v * x w * F (G.mul (G.inv w) v) (G.mul (G.inv w) u)))) =
                sumInt (fun u => sumInt (fun w => sumInt (fun v =>
                  x u * x v * x w * F (G.mul (G.inv w) v) (G.mul (G.inv w) u)))) := by
        apply sumInt_congr; intro u; exact sumInt_swap _
      rw [s1, sumInt_swap]
      apply sumInt_congr; intro w
      exact sumInt_swap _
    rw [hsw]
    apply sumInt_congr; intro w
    apply sumInt_congr; intro v
    apply sumInt_congr; intro u
    have hmul : x u * x v * x w = x w * x v * x u := by
      rw [Int.mul_comm (x u) (x v), Int.mul_comm (x v * x u) (x w), ← Int.mul_assoc]
    rw [hmul]
  have hexpand :
      sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        x u * x v * x w *
        sumInt (fun s : Fin 6 =>
          F (G.s3Act s (G.mul (G.inv u) v) (G.mul (G.inv u) w)).1
            (G.s3Act s (G.mul (G.inv u) v) (G.mul (G.inv u) w)).2)))) =
      S base +
      S (fun u v w => x u * x v * x w * F (G.mul (G.inv u) w) (G.mul (G.inv u) v)) +
      S (fun u v w => x u * x v * x w * F (G.mul (G.inv v) u) (G.mul (G.inv v) w)) +
      S (fun u v w => x u * x v * x w * F (G.mul (G.inv v) w) (G.mul (G.inv v) u)) +
      S (fun u v w => x u * x v * x w * F (G.mul (G.inv w) u) (G.mul (G.inv w) v)) +
      S (fun u v w => x u * x v * x w * F (G.mul (G.inv w) v) (G.mul (G.inv w) u)) := by
    have hpt : ∀ u v w : Fin N,
        x u * x v * x w *
        sumInt (fun s : Fin 6 =>
          F (G.s3Act s (G.mul (G.inv u) v) (G.mul (G.inv u) w)).1
            (G.s3Act s (G.mul (G.inv u) v) (G.mul (G.inv u) w)).2) =
        base u v w +
        (x u * x v * x w * F (G.mul (G.inv u) w) (G.mul (G.inv u) v)) +
        (x u * x v * x w * F (G.mul (G.inv v) u) (G.mul (G.inv v) w)) +
        (x u * x v * x w * F (G.mul (G.inv v) w) (G.mul (G.inv v) u)) +
        (x u * x v * x w * F (G.mul (G.inv w) u) (G.mul (G.inv w) v)) +
        (x u * x v * x w * F (G.mul (G.inv w) v) (G.mul (G.inv w) u)) := by
      intro u v w
      have hrel_step : ∀ a b c : Fin N, G.mul (G.mul (G.inv a) b) (G.mul (G.inv b) c) = G.mul (G.inv a) c := by
        intro a b c; rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv_right, G.mul_e_left]
      dsimp only [base]
      simp only [sumInt, s3Act, Fin.val_castSucc, Fin.val_last,
                 G.rel_inv_self, hrel_step, Int.zero_add, Int.mul_add]
    have hsum6 : ∀ (f0 f1 f2 f3 f4 f5 : Fin N → Fin N → Fin N → Int),
        S (fun u v w => f0 u v w + f1 u v w + f2 u v w + f3 u v w + f4 u v w + f5 u v w) =
        S f0 + S f1 + S f2 + S f3 + S f4 + S f5 := by
      intro f0 f1 f2 f3 f4 f5
      have hadd : ∀ (p q : Fin N → Fin N → Fin N → Int),
          S (fun u v w => p u v w + q u v w) = S p + S q := by
        intro p q; dsimp only [S]
        rw [← sumInt_add]; apply sumInt_congr; intro u
        rw [← sumInt_add]; apply sumInt_congr; intro v
        rw [← sumInt_add]
      rw [hadd, hadd, hadd, hadd, hadd]
    calc sumInt (fun u => sumInt (fun v => sumInt (fun w =>
            x u * x v * x w *
            sumInt (fun s : Fin 6 =>
              F (G.s3Act s (G.mul (G.inv u) v) (G.mul (G.inv u) w)).1
                (G.s3Act s (G.mul (G.inv u) v) (G.mul (G.inv u) w)).2))))
        = S (fun u v w =>
            base u v w +
            (x u * x v * x w * F (G.mul (G.inv u) w) (G.mul (G.inv u) v)) +
            (x u * x v * x w * F (G.mul (G.inv v) u) (G.mul (G.inv v) w)) +
            (x u * x v * x w * F (G.mul (G.inv v) w) (G.mul (G.inv v) u)) +
            (x u * x v * x w * F (G.mul (G.inv w) u) (G.mul (G.inv w) v)) +
            (x u * x v * x w * F (G.mul (G.inv w) v) (G.mul (G.inv w) u))) := by
          dsimp only [S]
          apply sumInt_congr; intro u
          apply sumInt_congr; intro v
          apply sumInt_congr; intro w
          exact hpt u v w
      _ = _ := hsum6 _ _ _ _ _ _
  rw [hexpand, h1, h2, h3, h4, h5]
  dsimp only [S, base]
  omega

/-- Each of the 6 `S_3` actions is a bijection on `Fin N × Fin N`, preserving double sums! -/
theorem sumInt_pair_s3 (s : Fin 6) (F : Fin N → Fin N → Int) :
    sumInt (fun z1 => sumInt (fun z2 => F (G.s3Act s z1 z2).1 (G.s3Act s z1 z2).2)) =
    sumInt (fun z1 => sumInt (fun z2 => F z1 z2)) := by
  rcases s with ⟨sv, hs⟩
  match sv, hs with
  | 0, _ => rfl
  | 1, _ => exact sumInt_swap _
  | 2, _ =>
    change sumInt (fun z1 => sumInt (fun z2 => F (G.inv z1) (G.mul (G.inv z1) z2))) = _
    have hinner : ∀ z1, sumInt (fun z2 => F (G.inv z1) (G.mul (G.inv z1) z2)) =
                        sumInt (fun z2 => F (G.inv z1) z2) := fun z1 =>
      G.sumInt_mul_left_bij (G.inv z1) (fun z2 => F (G.inv z1) z2)
    rw [sumInt_congr hinner]
    exact G.sumInt_inv_bij (fun z1 => sumInt (fun z2 => F z1 z2))
  | 3, _ =>
    change sumInt (fun z1 => sumInt (fun z2 => F (G.mul (G.inv z1) z2) (G.inv z1))) = _
    have hinner : ∀ z1, sumInt (fun z2 => F (G.mul (G.inv z1) z2) (G.inv z1)) =
                        sumInt (fun z2 => F z2 (G.inv z1)) := fun z1 =>
      G.sumInt_mul_left_bij (G.inv z1) (fun z2 => F z2 (G.inv z1))
    rw [sumInt_congr hinner, G.sumInt_inv_bij (fun z1 => sumInt (fun z2 => F z2 z1)), sumInt_swap]
  | 4, _ =>
    change sumInt (fun z1 => sumInt (fun z2 => F (G.inv z2) (G.mul (G.inv z2) z1))) = _
    rw [sumInt_swap]
    have hinner : ∀ z2, sumInt (fun z1 => F (G.inv z2) (G.mul (G.inv z2) z1)) =
                        sumInt (fun z1 => F (G.inv z2) z1) := fun z2 =>
      G.sumInt_mul_left_bij (G.inv z2) (fun z1 => F (G.inv z2) z1)
    rw [sumInt_congr hinner]
    exact G.sumInt_inv_bij (fun z2 => sumInt (fun z1 => F z2 z1))
  | 5, _ =>
    change sumInt (fun z1 => sumInt (fun z2 => F (G.mul (G.inv z2) z1) (G.inv z2))) = _
    rw [sumInt_swap]
    have hinner : ∀ z2, sumInt (fun z1 => F (G.mul (G.inv z2) z1) (G.inv z2)) =
                        sumInt (fun z1 => F z1 (G.inv z2)) := fun z2 =>
      G.sumInt_mul_left_bij (G.inv z2) (fun z1 => F z1 (G.inv z2))
    rw [sumInt_congr hinner, G.sumInt_inv_bij (fun z2 => sumInt (fun z1 => F z1 z2)), sumInt_swap]

end FinGroup

-- ============================================================================
-- 5. Universal 3-Point Conjugation-Invariant Finite-Group Orbit Scheme
-- ============================================================================

/-- Complete finite-group 3-point conjugation- and `S_3`-invariant orbit scheme.
    Every axiom here is purely group-theoretic (proved once for `S_6` via generators
    & reduced 4-class witnesses in `Cayley_AC_6_4_EndToEnd.lean`). -/
structure GroupOrbitScheme (N G_orb : Nat) where
  grp : FinGroup N
  hN  : 0 < N
  hG  : 0 < G_orb
  allowed  : Fin N → Bool
  classOrb : Fin N → Option (Fin G_orb)
  pairOrb  : Fin N → Fin N → Option (Fin G_orb)
  orbRep      : Fin G_orb → Fin N × Fin N
  orbPairSize : Fin G_orb → Int
  orbWeight   : Fin G_orb → Int
  clsRep      : Fin G_orb → Fin N
  clsSize     : Fin G_orb → Int
  -- Basic allowed-set closure
  allowed_e    : allowed grp.e = true
  allowed_inv  : ∀ z, allowed (grp.inv z) = allowed z
  allowed_conj : ∀ g z, allowed (grp.conj g z) = allowed z
  -- Class-orbit properties (2-point conjugacy classes)
  classOrb_e : classOrb grp.e = some ⟨0, hG⟩
  classOrb_some_iff : ∀ z, (classOrb z).isSome = allowed z
  classOrb_conj : ∀ g z, classOrb (grp.conj g z) = classOrb z
  classOrb_eq_zero_iff : ∀ z, classOrb z = some ⟨0, hG⟩ ↔ z = grp.e
  classOrb_transitive : ∀ r z, classOrb z = some r → ∃ g : Fin N, grp.conj g z = clsRep r
  clsSize_eq : ∀ r, sumInt (fun z : Fin N => if classOrb z == some r then 1 else 0) = clsSize r
  -- Pair-orbit properties (3-point `G × S_3` orbits)
  pairOrb_some_iff : ∀ z1 z2,
    (pairOrb z1 z2).isSome = (allowed z1 && allowed z2 && allowed (grp.mul (grp.inv z1) z2))
  pairOrb_conj : ∀ g z1 z2, pairOrb (grp.conj g z1) (grp.conj g z2) = pairOrb z1 z2
  pairOrb_s3   : ∀ (s : Fin 6) z1 z2,
    pairOrb (grp.s3Act s z1 z2).1 (grp.s3Act s z1 z2).2 = pairOrb z1 z2
  pairOrb_eq_zero_iff : ∀ z1 z2, pairOrb z1 z2 = some ⟨0, hG⟩ ↔ (z1 = grp.e ∧ z2 = grp.e)
  pairOrb_e_right : ∀ z, pairOrb grp.e z = classOrb z
  pairOrb_e_left  : ∀ z, pairOrb z grp.e = classOrb z
  pairOrb_diag    : ∀ z, pairOrb z z = classOrb z
  pairOrb_only_degen_of_cls : ∀ r z1 z2,
    r.val ≠ 0 → 0 < clsSize r →
    pairOrb z1 z2 = some r →
    (z1 = grp.e ∧ classOrb z2 = some r) ∨
    (z2 = grp.e ∧ classOrb z1 = some r) ∨
    (z1 = z2 ∧ classOrb z1 = some r)
  -- Exact orbit sizes, weights & `(G × S_3)` transitivity
  orbPairSize_pos : ∀ r, 0 < orbPairSize r
  orbPairSize_eq  : ∀ r,
    sumInt (fun z1 : Fin N => sumInt (fun z2 : Fin N => if pairOrb z1 z2 == some r then 1 else 0)) =
    orbPairSize r
  orbWeight_nonneg : ∀ r, 0 ≤ orbWeight r
  orbWeight_mul    : ∀ r, orbPairSize r * orbWeight r = 6 * (N : Int)
  orb_transitive   : ∀ r z1 z2, pairOrb z1 z2 = some r →
    ∃ (g : Fin N) (s : Fin 6),
      (grp.conj g (grp.s3Act s z1 z2).1, grp.conj g (grp.s3Act s z1 z2).2) = orbRep r

namespace GroupOrbitScheme

variable {N G_orb : Nat} (S : GroupOrbitScheme N G_orb)

/-- A valid finite-group code `C` has all pairwise relative shifts `u⁻¹ v` allowed. -/
def IsValidCode (C : List (Fin N)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, S.allowed (S.grp.mul (S.grp.inv u) v) = true

/-- Exact integer triple-orbit count `T(x, r)` for indicator `x : Fin N → Int`. -/
def tripleCount (x : Fin N → Int) (r : Fin G_orb) : Int :=
  sumInt (fun u : Fin N => sumInt (fun v : Fin N => sumInt (fun w : Fin N =>
    x u * x v * x w * (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0))))

/-- Exact integer pair-orbit count `D(x, r)` for indicator `x : Fin N → Int`. -/
def pairCount (x : Fin N → Int) (r : Fin G_orb) : Int :=
  sumInt (fun u : Fin N => sumInt (fun v : Fin N =>
    x u * x v * (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r then 1 else 0)))

/-- Exact integer-scaled orbit probability vector `P(r) = orbWeight(r) * tripleCount(x, r)`!
    Equals `6 * N * |C| * p_r` with ZERO rational division! -/
def codeOrbP (x : Fin N → Int) (r : Fin G_orb) : Int :=
  S.orbWeight r * S.tripleCount x r

theorem tripleCount_nonneg (C : List (Fin N)) (r : Fin G_orb) :
    0 ≤ S.tripleCount (codeInd C) r := by
  unfold tripleCount
  apply sumInt_nonneg; intro u
  apply sumInt_nonneg; intro v
  apply sumInt_nonneg; intro w
  have hu := codeInd_nonneg C u
  have hv := codeInd_nonneg C v
  have hw := codeInd_nonneg C w
  have hind : 0 ≤ (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then (1 : Int) else 0) := by
    split <;> omega
  exact int_mul_nonneg (int_mul_nonneg (int_mul_nonneg hu hv) hw) hind

theorem codeOrbP_nonneg (C : List (Fin N)) (r : Fin G_orb) :
    0 ≤ S.codeOrbP (codeInd C) r :=
  int_mul_nonneg (S.orbWeight_nonneg r) (S.tripleCount_nonneg C r)

/-- Exact evaluation of `tripleCount` at orbit `0`: equals `C.length`! -/
theorem tripleCount_zero (C : List (Fin N)) (hnd : C.Nodup) :
    S.tripleCount (codeInd C) ⟨0, S.hG⟩ = (C.length : Int) := by
  unfold tripleCount
  have hinner : ∀ u : Fin N,
      sumInt (fun v : Fin N => sumInt (fun w : Fin N =>
        codeInd C u * codeInd C v * codeInd C w *
        (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some ⟨0, S.hG⟩ then 1 else 0))) =
      codeInd C u := by
    intro u
    have hv : ∀ v : Fin N,
        sumInt (fun w : Fin N =>
          codeInd C u * codeInd C v * codeInd C w *
          (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some ⟨0, S.hG⟩ then 1 else 0)) =
        if v = u then codeInd C u else 0 := by
      intro v
      have hw : ∀ w : Fin N,
          codeInd C u * codeInd C v * codeInd C w *
          (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some ⟨0, S.hG⟩ then 1 else 0) =
          if w = u then (if v = u then codeInd C u else 0) else 0 := by
        intro w
        by_cases hwu : w = u
        · subst hwu
          by_cases hvu : v = w
          · subst hvu
            have heq : S.pairOrb (S.grp.mul (S.grp.inv v) v) (S.grp.mul (S.grp.inv v) v) = some ⟨0, S.hG⟩ := by
              rw [S.grp.mul_inv_left]
              exact (S.pairOrb_eq_zero_iff S.grp.e S.grp.e).mpr ⟨rfl, rfl⟩
            simp only [heq, beq_self_eq_true, ↓reduceIte, Int.mul_one]
            rw [codeInd_sq, codeInd_sq]
          · have hne : S.pairOrb (S.grp.mul (S.grp.inv w) v) (S.grp.mul (S.grp.inv w) w) ≠ some ⟨0, S.hG⟩ := by
              intro h0
              have hp := (S.pairOrb_eq_zero_iff _ _).mp h0
              have hv_eq : v = w := S.grp.mul_left_cancel (a := S.grp.inv w) (hp.1.trans (S.grp.mul_inv_left w).symm)
              exact hvu hv_eq
            have hbf : (S.pairOrb (S.grp.mul (S.grp.inv w) v) (S.grp.mul (S.grp.inv w) w) == some ⟨0, S.hG⟩) = false :=
              beq_false_of_ne hne
            simp [hvu, hbf]
        · have hne : S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) ≠ some ⟨0, S.hG⟩ := by
            intro h0
            have hp := (S.pairOrb_eq_zero_iff _ _).mp h0
            have hw_eq : w = u := S.grp.mul_left_cancel (a := S.grp.inv u) (hp.2.trans (S.grp.mul_inv_left u).symm)
            exact hwu hw_eq
          have hbf : (S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some ⟨0, S.hG⟩) = false :=
            beq_false_of_ne hne
          simp [hwu, hbf]
      rw [sumInt_congr hw, sumInt_indicator u]
    rw [sumInt_congr hv, sumInt_indicator u]
  rw [sumInt_congr hinner]
  exact sumInt_codeInd_eq_length C hnd

/-- Exact evaluation of `pairCount` at orbit `0`: equals `C.length`! -/
theorem pairCount_zero (C : List (Fin N)) (hnd : C.Nodup) :
    S.pairCount (codeInd C) ⟨0, S.hG⟩ = (C.length : Int) := by
  unfold pairCount
  have hinner : ∀ u : Fin N,
      sumInt (fun v : Fin N =>
        codeInd C u * codeInd C v *
        (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some ⟨0, S.hG⟩ then 1 else 0)) =
      codeInd C u := by
    intro u
    have hv : ∀ v : Fin N,
        codeInd C u * codeInd C v *
        (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some ⟨0, S.hG⟩ then 1 else 0) =
        if v = u then codeInd C u else 0 := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        have heq : S.classOrb (S.grp.mul (S.grp.inv v) v) = some ⟨0, S.hG⟩ := by
          rw [S.grp.mul_inv_left]; exact S.classOrb_e
        simp [heq, codeInd_sq]
      · have hne : S.classOrb (S.grp.mul (S.grp.inv u) v) ≠ some ⟨0, S.hG⟩ := by
          intro h0
          have he := (S.classOrb_eq_zero_iff _).mp h0
          have hv_eq : v = u := S.grp.mul_left_cancel (a := S.grp.inv u) (he.trans (S.grp.mul_inv_left u).symm)
          exact hvu hv_eq
        have hbf : (S.classOrb (S.grp.mul (S.grp.inv u) v) == some ⟨0, S.hG⟩) = false :=
          beq_false_of_ne hne
        simp [hvu, hbf]
    rw [sumInt_congr hv, sumInt_indicator u]
  rw [sumInt_congr hinner]
  exact sumInt_codeInd_eq_length C hnd

/-- Exact relation between 2-point `pairCount` and degenerate `tripleCount` on any non-identity
    2-point conjugacy class `r` (`r ≠ 0`, `0 < clsSize r`):
      `tripleCount x r = 3 * pairCount x r` and `orbPairSize r = 3 * clsSize r`! -/
theorem tripleCount_eq_three_mul_pairCount (C : List (Fin N)) (r : Fin G_orb)
    (hr0 : r.val ≠ 0) (hcls : 0 < S.clsSize r) :
    S.tripleCount (codeInd C) r = 3 * S.pairCount (codeInd C) r := by
  have hr_ne_zero : r ≠ ⟨0, S.hG⟩ := fun h => hr0 (congrArg Fin.val h)
  have hdisj : ∀ u v w : Fin N,
      (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then (1 : Int) else 0) =
      (if v = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) w) = some r then 1 else 0) +
      (if w = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0) +
      (if v = w ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0) := by
    intro u v w
    let z1 := S.grp.mul (S.grp.inv u) v
    let z2 := S.grp.mul (S.grp.inv u) w
    have hz1e : z1 = S.grp.e ↔ v = u :=
      ⟨fun h => S.grp.mul_left_cancel (a := S.grp.inv u) (h.trans (S.grp.mul_inv_left u).symm),
       fun h => by subst h; exact S.grp.mul_inv_left v⟩
    have hz2e : z2 = S.grp.e ↔ w = u :=
      ⟨fun h => S.grp.mul_left_cancel (a := S.grp.inv u) (h.trans (S.grp.mul_inv_left u).symm),
       fun h => by subst h; exact S.grp.mul_inv_left w⟩
    have hz12 : z1 = z2 ↔ v = w :=
      ⟨fun h => S.grp.mul_left_cancel (a := S.grp.inv u) h, fun h => by subst h; rfl⟩
    have hnot_both : ∀ z, S.classOrb z = some r → z ≠ S.grp.e := by
      intro z hcz hze
      subst hze; rw [S.classOrb_e] at hcz
      exact hr_ne_zero (Option.some.inj hcz).symm
    by_cases h1 : v = u ∧ S.classOrb z2 = some r
    · have hz2_ne : z2 ≠ S.grp.e := hnot_both z2 h1.2
      have hwu : w ≠ u := fun h => hz2_ne (hz2e.mpr h)
      have hvw : v ≠ w := fun h => hwu (h.symm.trans h1.1)
      have hpo : S.pairOrb z1 z2 = some r := by
        rw [hz1e.mpr h1.1, S.pairOrb_e_right]; exact h1.2
      simp only [z1, z2] at hpo h1 ⊢
      rw [hpo, if_pos (beq_self_eq_true (some r)), if_pos h1,
          if_neg (fun h => hwu h.1), if_neg (fun h => hvw h.1)]
      rfl
    · by_cases h2 : w = u ∧ S.classOrb z1 = some r
      · have hz1_ne : z1 ≠ S.grp.e := hnot_both z1 h2.2
        have hvu : v ≠ u := fun h => hz1_ne (hz1e.mpr h)
        have hvw : v ≠ w := fun h => hvu (h.trans h2.1)
        have hpo : S.pairOrb z1 z2 = some r := by
          rw [hz2e.mpr h2.1, S.pairOrb_e_left]; exact h2.2
        simp only [z1, z2] at hpo h2 ⊢
        rw [hpo, if_pos (beq_self_eq_true (some r)), if_neg (fun h => hvu h.1),
            if_pos h2, if_neg (fun h => hvw h.1)]
        rfl
      · by_cases h3 : v = w ∧ S.classOrb z1 = some r
        · have hz1_ne : z1 ≠ S.grp.e := hnot_both z1 h3.2
          have hvu : v ≠ u := fun h => hz1_ne (hz1e.mpr h)
          have hwu : w ≠ u := fun h => hvu (h3.1.trans h)
          have hpo : S.pairOrb z1 z2 = some r := by
            rw [← hz12.mpr h3.1, S.pairOrb_diag]; exact h3.2
          simp only [z1, z2] at hpo h3 ⊢
          rw [hpo, if_pos (beq_self_eq_true (some r)), if_neg (fun h => hvu h.1),
              if_neg (fun h => hwu h.1), if_pos h3]
          rfl
        · have hpo_ne : S.pairOrb z1 z2 ≠ some r := by
            intro hpo
            rcases S.pairOrb_only_degen_of_cls r z1 z2 hr0 hcls hpo with ⟨he, hc⟩ | ⟨he, hc⟩ | ⟨hd, hc⟩
            · exact h1 ⟨hz1e.mp he, hc⟩
            · exact h2 ⟨hz2e.mp he, hc⟩
            · exact h3 ⟨hz12.mp hd, hc⟩
          have hbf : (S.pairOrb z1 z2 == some r) = false := beq_false_of_ne hpo_ne
          simp only [z1, z2] at h1 h2 h3 hbf ⊢
          simp [hbf, h1, h2, h3]
          try omega
  unfold tripleCount
  have hrewrite :
      sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        codeInd C u * codeInd C v * codeInd C w *
        (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0)))) =
      sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        codeInd C u * codeInd C v * codeInd C w *
          (if v = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) w) = some r then 1 else 0)))) +
      sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        codeInd C u * codeInd C v * codeInd C w *
          (if w = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0)))) +
      sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        codeInd C u * codeInd C v * codeInd C w *
          (if v = w ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0)))) := by
    have hpt : ∀ u v w,
        codeInd C u * codeInd C v * codeInd C w *
          (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0) =
        codeInd C u * codeInd C v * codeInd C w *
          (if v = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) w) = some r then 1 else 0) +
        codeInd C u * codeInd C v * codeInd C w *
          (if w = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0) +
        codeInd C u * codeInd C v * codeInd C w *
          (if v = w ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0) := by
      intro u v w; rw [hdisj u v w, Int.mul_add, Int.mul_add]
    rw [sumInt_congr (fun u => sumInt_congr (fun v => sumInt_congr (fun w => hpt u v w)))]
    rw [← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro u
    rw [← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro v
    rw [← sumInt_add, ← sumInt_add]
  have ht1 :
      sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        codeInd C u * codeInd C v * codeInd C w *
          (if v = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) w) = some r then 1 else 0)))) =
      S.pairCount (codeInd C) r := by
    unfold pairCount
    apply sumInt_congr; intro u
    rw [sumInt_swap]
    apply sumInt_congr; intro w
    have hv : ∀ v : Fin N,
        codeInd C u * codeInd C v * codeInd C w *
          (if v = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) w) = some r then 1 else 0) =
        if v = u then codeInd C u * codeInd C w * (if S.classOrb (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0) else 0 := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        by_cases hc : S.classOrb (S.grp.mul (S.grp.inv v) w) = some r
        · simp [hc, codeInd_sq]
        · have hbf : (S.classOrb (S.grp.mul (S.grp.inv v) w) == some r) = false := beq_false_of_ne hc
          simp [hc, hbf]
      · simp [hvu]
    rw [sumInt_congr hv, sumInt_indicator u]
  have ht2 :
      sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        codeInd C u * codeInd C v * codeInd C w *
          (if w = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0)))) =
      S.pairCount (codeInd C) r := by
    unfold pairCount
    apply sumInt_congr; intro u
    apply sumInt_congr; intro v
    have hw : ∀ w : Fin N,
        codeInd C u * codeInd C v * codeInd C w *
          (if w = u ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0) =
        if w = u then codeInd C u * codeInd C v * (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r then 1 else 0) else 0 := by
      intro w
      by_cases hwu : w = u
      · subst hwu
        have hsq : codeInd C w * codeInd C v * codeInd C w = codeInd C w * codeInd C v := by
          rw [Int.mul_right_comm, codeInd_sq]
        by_cases hc : S.classOrb (S.grp.mul (S.grp.inv w) v) = some r
        · simp [hc, hsq]
        · have hbf : (S.classOrb (S.grp.mul (S.grp.inv w) v) == some r) = false := beq_false_of_ne hc
          simp [hc, hbf]
      · simp [hwu]
    rw [sumInt_congr hw, sumInt_indicator u]
  have ht3 :
      sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        codeInd C u * codeInd C v * codeInd C w *
          (if v = w ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0)))) =
      S.pairCount (codeInd C) r := by
    unfold pairCount
    apply sumInt_congr; intro u
    apply sumInt_congr; intro v
    have hw : ∀ w : Fin N,
        codeInd C u * codeInd C v * codeInd C w *
          (if v = w ∧ S.classOrb (S.grp.mul (S.grp.inv u) v) = some r then 1 else 0) =
        if w = v then codeInd C u * codeInd C v * (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r then 1 else 0) else 0 := by
      intro w
      by_cases hwv : w = v
      · subst hwv
        have hsq : codeInd C u * codeInd C w * codeInd C w = codeInd C u * codeInd C w := by
          rw [Int.mul_assoc, codeInd_sq]
        by_cases hc : S.classOrb (S.grp.mul (S.grp.inv u) w) = some r
        · simp [hc, hsq]
        · have hbf : (S.classOrb (S.grp.mul (S.grp.inv u) w) == some r) = false := beq_false_of_ne hc
          simp [hc, hbf]
      · have hvw : v ≠ w := Ne.symm hwv
        simp [hwv, hvw]
    rw [sumInt_congr hw, sumInt_indicator v]
  rw [hrewrite, ht1, ht2, ht3]
  omega

/-- Exact pair-orbit size of a non-identity 2-point class: `orbPairSize r = 3 * clsSize r`. -/
theorem orbPairSize_eq_three_mul_clsSize (r : Fin G_orb)
    (hr0 : r.val ≠ 0) (hcls : 0 < S.clsSize r) :
    S.orbPairSize r = 3 * S.clsSize r := by
  have hr_ne_zero : r ≠ ⟨0, S.hG⟩ := fun h => hr0 (congrArg Fin.val h)
  have hnot_both : ∀ z, S.classOrb z = some r → z ≠ S.grp.e := by
    intro z hcz hze
    subst hze; rw [S.classOrb_e] at hcz
    exact hr_ne_zero (Option.some.inj hcz).symm
  have hdisj : ∀ z1 z2 : Fin N,
      (if S.pairOrb z1 z2 == some r then (1 : Int) else 0) =
      (if z1 = S.grp.e ∧ S.classOrb z2 = some r then 1 else 0) +
      (if z2 = S.grp.e ∧ S.classOrb z1 = some r then 1 else 0) +
      (if z1 = z2 ∧ S.classOrb z1 = some r then 1 else 0) := by
    intro z1 z2
    by_cases h1 : z1 = S.grp.e ∧ S.classOrb z2 = some r
    · have hz2_ne := hnot_both z2 h1.2
      have h12 : z1 ≠ z2 := fun h => hz2_ne (h.symm.trans h1.1)
      have hpo : S.pairOrb z1 z2 = some r := by rw [h1.1, S.pairOrb_e_right]; exact h1.2
      rw [hpo, if_pos (beq_self_eq_true (some r)), if_pos h1,
          if_neg (fun h => hz2_ne h.1), if_neg (fun h => h12 h.1)]
      rfl
    · by_cases h2 : z2 = S.grp.e ∧ S.classOrb z1 = some r
      · have hz1_ne := hnot_both z1 h2.2
        have h12 : z1 ≠ z2 := fun h => hz1_ne (h.trans h2.1)
        have hpo : S.pairOrb z1 z2 = some r := by rw [h2.1, S.pairOrb_e_left]; exact h2.2
        rw [hpo, if_pos (beq_self_eq_true (some r)), if_neg (fun h => hz1_ne h.1),
            if_pos h2, if_neg (fun h => h12 h.1)]
        rfl
      · by_cases h3 : z1 = z2 ∧ S.classOrb z1 = some r
        · have hz1_ne := hnot_both z1 h3.2
          have hz2_ne : z2 ≠ S.grp.e := fun h => hz1_ne (h3.1.trans h)
          have hpo : S.pairOrb z1 z2 = some r := by rw [← h3.1, S.pairOrb_diag]; exact h3.2
          rw [hpo, if_pos (beq_self_eq_true (some r)), if_neg (fun h => hz1_ne h.1),
              if_neg (fun h => hz2_ne h.1), if_pos h3]
          rfl
        · have hpo_ne : S.pairOrb z1 z2 ≠ some r := by
            intro hpo
            rcases S.pairOrb_only_degen_of_cls r z1 z2 hr0 hcls hpo with ha | hb | hc
            · exact h1 ha
            · exact h2 hb
            · exact h3 hc
          have hbf : (S.pairOrb z1 z2 == some r) = false := beq_false_of_ne hpo_ne
          simp [hbf, h1, h2, h3]; try omega
  rw [← S.orbPairSize_eq r, ← S.clsSize_eq r]
  rw [sumInt_congr (fun z1 => sumInt_congr (fun z2 => hdisj z1 z2))]
  have hsplit :
      sumInt (fun z1 => sumInt (fun z2 =>
        (if z1 = S.grp.e ∧ S.classOrb z2 = some r then (1 : Int) else 0) +
        (if z2 = S.grp.e ∧ S.classOrb z1 = some r then 1 else 0) +
        (if z1 = z2 ∧ S.classOrb z1 = some r then 1 else 0))) =
      sumInt (fun z1 => sumInt (fun z2 => if z1 = S.grp.e ∧ S.classOrb z2 = some r then (1 : Int) else 0)) +
      sumInt (fun z1 => sumInt (fun z2 => if z2 = S.grp.e ∧ S.classOrb z1 = some r then (1 : Int) else 0)) +
      sumInt (fun z1 => sumInt (fun z2 => if z1 = z2 ∧ S.classOrb z1 = some r then (1 : Int) else 0)) := by
    rw [← sumInt_add, ← sumInt_add]
    apply sumInt_congr; intro z1
    rw [← sumInt_add, ← sumInt_add]
  have ht1 :
      sumInt (fun z1 => sumInt (fun z2 => if z1 = S.grp.e ∧ S.classOrb z2 = some r then (1 : Int) else 0)) =
      sumInt (fun z : Fin N => if S.classOrb z == some r then 1 else 0) := by
    rw [sumInt_swap]
    apply sumInt_congr; intro z2
    have hpt : ∀ z1, (if z1 = S.grp.e ∧ S.classOrb z2 = some r then (1 : Int) else 0) =
                     if z1 = S.grp.e then (if S.classOrb z2 == some r then 1 else 0) else 0 := by
      intro z1
      by_cases he : z1 = S.grp.e
      · subst he
        by_cases hc : S.classOrb z2 = some r
        · simp [hc]
        · have hbf : (S.classOrb z2 == some r) = false := beq_false_of_ne hc
          simp [hc, hbf]
      · simp [he]
    rw [sumInt_congr hpt, sumInt_indicator S.grp.e]
  have ht2 :
      sumInt (fun z1 => sumInt (fun z2 => if z2 = S.grp.e ∧ S.classOrb z1 = some r then (1 : Int) else 0)) =
      sumInt (fun z : Fin N => if S.classOrb z == some r then 1 else 0) := by
    apply sumInt_congr; intro z1
    have hpt : ∀ z2, (if z2 = S.grp.e ∧ S.classOrb z1 = some r then (1 : Int) else 0) =
                     if z2 = S.grp.e then (if S.classOrb z1 == some r then 1 else 0) else 0 := by
      intro z2
      by_cases he : z2 = S.grp.e
      · subst he
        by_cases hc : S.classOrb z1 = some r
        · simp [hc]
        · have hbf : (S.classOrb z1 == some r) = false := beq_false_of_ne hc
          simp [hc, hbf]
      · simp [he]
    rw [sumInt_congr hpt, sumInt_indicator S.grp.e]
  have ht3 :
      sumInt (fun z1 => sumInt (fun z2 => if z1 = z2 ∧ S.classOrb z1 = some r then (1 : Int) else 0)) =
      sumInt (fun z : Fin N => if S.classOrb z == some r then 1 else 0) := by
    apply sumInt_congr; intro z1
    have hpt : ∀ z2, (if z1 = z2 ∧ S.classOrb z1 = some r then (1 : Int) else 0) =
                     if z2 = z1 then (if S.classOrb z1 == some r then 1 else 0) else 0 := by
      intro z2
      by_cases h21 : z2 = z1
      · subst h21
        by_cases hc : S.classOrb z2 = some r
        · simp [hc]
        · have hbf : (S.classOrb z2 == some r) = false := beq_false_of_ne hc
          simp [hc, hbf]
      · have h12 : z1 ≠ z2 := Ne.symm h21
        simp [h21, h12]
    rw [sumInt_congr hpt, sumInt_indicator z1]
  rw [hsplit, ht1, ht2, ht3]
  omega

/-- Exact identity `clsSize r * codeOrbP x r = 6 * N * pairCount x r` on EVERY 2-point class! -/
theorem clsSize_mul_codeOrbP (C : List (Fin N)) (hnd : C.Nodup) (r : Fin G_orb)
    (hcls : 0 < S.clsSize r) :
    S.clsSize r * S.codeOrbP (codeInd C) r = 6 * (N : Int) * S.pairCount (codeInd C) r := by
  by_cases hr0 : r.val = 0
  · have hreq : r = ⟨0, S.hG⟩ := Fin.ext hr0
    subst hreq
    have hcs1 : S.clsSize ⟨0, S.hG⟩ = 1 := by
      rw [← S.clsSize_eq ⟨0, S.hG⟩]
      have hpt : ∀ z : Fin N, (if S.classOrb z == some ⟨0, S.hG⟩ then (1 : Int) else 0) =
                              if z = S.grp.e then 1 else 0 := by
        intro z
        by_cases hze : z = S.grp.e
        · subst hze; simp [S.classOrb_e]
        · have hne : S.classOrb z ≠ some ⟨0, S.hG⟩ := fun h => hze ((S.classOrb_eq_zero_iff z).mp h)
          have hbf : (S.classOrb z == some ⟨0, S.hG⟩) = false := beq_false_of_ne hne
          simp [hze, hbf]
      rw [sumInt_congr hpt, sumInt_indicator S.grp.e 1]
    have hps1 : S.orbPairSize ⟨0, S.hG⟩ = 1 := by
      rw [← S.orbPairSize_eq ⟨0, S.hG⟩]
      have hpt : ∀ z1 : Fin N,
          sumInt (fun z2 : Fin N => if S.pairOrb z1 z2 == some ⟨0, S.hG⟩ then (1 : Int) else 0) =
          if z1 = S.grp.e then 1 else 0 := by
        intro z1
        have h2 : ∀ z2 : Fin N,
            (if S.pairOrb z1 z2 == some ⟨0, S.hG⟩ then (1 : Int) else 0) =
            if z2 = S.grp.e then (if z1 = S.grp.e then 1 else 0) else 0 := by
          intro z2
          by_cases h2e : z2 = S.grp.e
          · subst h2e
            by_cases h1e : z1 = S.grp.e
            · subst h1e
              have hp0 := (S.pairOrb_eq_zero_iff S.grp.e S.grp.e).mpr ⟨rfl, rfl⟩
              simp [hp0]
            · have hne : S.pairOrb z1 S.grp.e ≠ some ⟨0, S.hG⟩ := fun h => h1e ((S.pairOrb_eq_zero_iff _ _).mp h).1
              have hbf : (S.pairOrb z1 S.grp.e == some ⟨0, S.hG⟩) = false := beq_false_of_ne hne
              simp [h1e, hbf]
          · have hne : S.pairOrb z1 z2 ≠ some ⟨0, S.hG⟩ := fun h => h2e ((S.pairOrb_eq_zero_iff _ _).mp h).2
            have hbf : (S.pairOrb z1 z2 == some ⟨0, S.hG⟩) = false := beq_false_of_ne hne
            simp [h2e, hbf]
        rw [sumInt_congr h2, sumInt_indicator S.grp.e]
      rw [sumInt_congr hpt, sumInt_indicator S.grp.e 1]
    have hw0 : S.orbWeight ⟨0, S.hG⟩ = 6 * (N : Int) := by
      have hm := S.orbWeight_mul ⟨0, S.hG⟩
      rw [hps1, Int.one_mul] at hm
      exact hm
    unfold codeOrbP
    rw [hcs1, Int.one_mul, hw0, S.tripleCount_zero C hnd, S.pairCount_zero C hnd]
  · have htc := S.tripleCount_eq_three_mul_pairCount C r hr0 hcls
    have hps := S.orbPairSize_eq_three_mul_clsSize r hr0 hcls
    have hwm := S.orbWeight_mul r
    unfold codeOrbP
    have hcalc :
        3 * (S.clsSize r * (S.orbWeight r * S.tripleCount (codeInd C) r)) =
        3 * (6 * (N : Int) * S.pairCount (codeInd C) r) := by
      calc 3 * (S.clsSize r * (S.orbWeight r * S.tripleCount (codeInd C) r))
          = (3 * S.clsSize r) * S.orbWeight r * S.tripleCount (codeInd C) r := by
              rw [Int.mul_assoc, Int.mul_assoc]
        _ = (S.orbPairSize r * S.orbWeight r) * (3 * S.pairCount (codeInd C) r) := by
              rw [← hps, htc]
        _ = (6 * (N : Int)) * (3 * S.pairCount (codeInd C) r) := by rw [hwm]
        _ = 3 * (6 * (N : Int) * S.pairCount (codeInd C) r) := by
              rw [Int.mul_left_comm (6 * (N : Int)) 3, Int.mul_assoc]
    omega

/-- Partition of all pairs `(u, v) ∈ C × C` across conjugacy classes:
    `∑_r pairCount (codeInd C) r = |C|^2` for EVERY valid code `C`! -/
theorem sumInt_pairCount_eq_sq (C : List (Fin N)) (hnd : C.Nodup) (hval : S.IsValidCode C) :
    sumInt (fun r : Fin G_orb => S.pairCount (codeInd C) r) = (C.length : Int) * (C.length : Int) := by
  unfold pairCount
  rw [sumInt_swap]
  have h1 : ∀ u : Fin N,
      sumInt (fun r : Fin G_orb => sumInt (fun v : Fin N =>
        codeInd C u * codeInd C v * (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r then 1 else 0))) =
      codeInd C u * (C.length : Int) := by
    intro u
    rw [sumInt_swap]
    have hv : ∀ v : Fin N,
        sumInt (fun r : Fin G_orb =>
          codeInd C u * codeInd C v * (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r then 1 else 0)) =
        codeInd C u * codeInd C v := by
      intro v
      by_cases hu : u ∈ C
      · by_cases hv_mem : v ∈ C
        · have hall : S.allowed (S.grp.mul (S.grp.inv u) v) = true := hval u hu v hv_mem
          have hsome : (S.classOrb (S.grp.mul (S.grp.inv u) v)).isSome = true := by
            rw [S.classOrb_some_iff]; exact hall
          cases hco : S.classOrb (S.grp.mul (S.grp.inv u) v) with
          | none => simp [hco] at hsome
          | some r0 =>
            have hpt : ∀ r : Fin G_orb,
                codeInd C u * codeInd C v * (if some r0 == some r then 1 else 0) =
                if r = r0 then codeInd C u * codeInd C v else 0 := by
              intro r
              by_cases hrr : r = r0
              · subst hrr; simp
              · have hne : some r0 ≠ some r := fun h => hrr (Option.some.inj h).symm
                have hbf : (some r0 == some r) = false := beq_false_of_ne hne
                simp [hrr, hbf]
            rw [sumInt_congr hpt, sumInt_indicator r0]
        · have hv0 : codeInd C v = 0 := (codeInd_eq_zero_iff C v).mpr hv_mem
          rw [hv0, Int.mul_zero]
          have h0 : sumInt (k := G_orb) (fun r => 0 * (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r then (1 : Int) else 0)) =
                    sumInt (k := G_orb) (fun _ => 0) := by
            apply sumInt_congr; intro r; exact Int.zero_mul _
          rw [h0, sumInt_zero]
      · have hu0 : codeInd C u = 0 := (codeInd_eq_zero_iff C u).mpr hu
        rw [hu0, Int.zero_mul]
        have h0 : sumInt (k := G_orb) (fun r => 0 * (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r then (1 : Int) else 0)) =
                  sumInt (k := G_orb) (fun _ => 0) := by
          apply sumInt_congr; intro r; exact Int.zero_mul _
        rw [h0, sumInt_zero]
    rw [sumInt_congr hv, sumInt_mul_left, sumInt_codeInd_eq_length C hnd]
  rw [sumInt_congr h1, sumInt_mul_right, sumInt_codeInd_eq_length C hnd]

-- ============================================================================
-- 6. Master Bridge Theorems A & B: Automatic `IsGramPSD` for `M_1` and `M_2`!
-- ============================================================================

/-- Abstract subgroup-orbit basis family `B_a ⊆ Fin N` (`a : Fin d`) with representatives `rep a`.
    Only requires that every `y ∈ B_a` is reachable from `rep a` by a conjugator `k`
    preserving ALL orbits `inB b` (i.e., `k ∈ K`, no explicit subgroup object needed!). -/
structure BasisOrbitFamily (N d : Nat) (G : FinGroup N) where
  inB  : Fin d → Fin N → Bool
  rep  : Fin d → Fin N
  size : Fin d → Int
  size_eq : ∀ a : Fin d, sumInt (fun y : Fin N => if inB a y then 1 else 0) = size a
  k_transitive : ∀ (a : Fin d) (y : Fin N), inB a y = true →
    ∃ k : Fin N, (∀ (b : Fin d) (z : Fin N), inB b (G.conj k z) = inB b z) ∧
                 G.conj k (rep a) = y

/-- Exact integer entry of the positive 3-point moment matrix `M_1` for `BasisOrbitFamily`. -/
def m1Entry {d : Nat} (B : BasisOrbitFamily N d S.grp) (r : Fin G_orb) (a b : Fin d) : Int :=
  B.size a * sumInt (fun yb : Fin N =>
    if B.inB b yb then (if S.pairOrb (B.rep a) yb == some r then 1 else 0) else 0)

/-- Exact integer entry of the 2-point positive part of `M_2` for `BasisOrbitFamily`. -/
def m2PosEntry {d : Nat} (B : BasisOrbitFamily N d S.grp) (r : Fin G_orb) (a b : Fin d) : Int :=
  B.size a * sumInt (fun yb : Fin N =>
    if B.inB b yb then (if S.classOrb (S.grp.mul (S.grp.inv (B.rep a)) yb) == some r then 1 else 0) else 0)

/-- Exact integer entry of the negative 3-point complement moment matrix `M_2 = M_2^+ - M_1`. -/
def m2Entry {d : Nat} (B : BasisOrbitFamily N d S.grp) (r : Fin G_orb) (a b : Fin d) : Int :=
  S.m2PosEntry B r a b - S.m1Entry B r a b

/-- Core `M_1` algebraic kernel identity:
    `6 * ∑_{u ∈ C, g ∈ G} v_a(u, g) v_b(u, g) = ∑_{r : Fin G_orb} P(r) * m1Entry B r a b`! -/
theorem scheme_m1_gram_identity {d : Nat} (B : BasisOrbitFamily N d S.grp)
    (C : List (Fin N)) (hval : S.IsValidCode C) (a b : Fin d) :
    let x := codeInd C
    let V : Fin d → Fin N → Fin N → Int := fun i u g =>
      sumInt (fun y : Fin N => if B.inB i y then x (S.grp.mul u (S.grp.conj g y)) else 0)
    sumInt (fun r : Fin G_orb => S.codeOrbP x r * S.m1Entry B r a b) =
    sumInt (fun u : Fin N => sumInt (fun g : Fin N => (6 * x u) * (V a u g * V b u g))) := by
  intro x V
  -- Define raw conjugation-hit kernel K(z1, z2) and its S_3-average Kt(z1, z2)
  let K : Fin N → Fin N → Int := fun z1 z2 =>
    sumInt (fun g : Fin N =>
      sumInt (fun ya : Fin N => sumInt (fun yb : Fin N =>
        (if B.inB a ya then (if S.grp.conj g ya = z1 then (1 : Int) else 0) else 0) *
        (if B.inB b yb then (if S.grp.conj g yb = z2 then (1 : Int) else 0) else 0))))
  let Kt : Fin N → Fin N → Int := fun z1 z2 =>
    sumInt (fun s : Fin 6 => K (S.grp.s3Act s z1 z2).1 (S.grp.s3Act s z1 z2).2)
  -- Step 1: K is conjugation-invariant (reindex g -> h * g)
  have hK_conj : ∀ h z1 z2 : Fin N, K (S.grp.conj h z1) (S.grp.conj h z2) = K z1 z2 := by
    intro h z1 z2
    dsimp only [K]
    rw [← S.grp.sumInt_mul_left_bij h]
    apply sumInt_congr; intro g
    apply sumInt_congr; intro ya
    apply sumInt_congr; intro yb
    have h1 : S.grp.conj (S.grp.mul h g) ya = S.grp.conj h z1 ↔ S.grp.conj g ya = z1 := by
      rw [← S.grp.conj_conj h g ya]
      constructor
      · intro he; have := congrArg (S.grp.conj (S.grp.inv h)) he
        rw [S.grp.conj_inv_left, S.grp.conj_inv_left] at this; exact this
      · intro he; rw [he]
    have h2 : S.grp.conj (S.grp.mul h g) yb = S.grp.conj h z2 ↔ S.grp.conj g yb = z2 := by
      rw [← S.grp.conj_conj h g yb]
      constructor
      · intro he; have := congrArg (S.grp.conj (S.grp.inv h)) he
        rw [S.grp.conj_inv_left, S.grp.conj_inv_left] at this; exact this
      · intro he; rw [he]
    simp only [h1, h2]
  -- Step 2: Kt is conjugation-invariant AND S_3-invariant!
  have hs3_conj : ∀ (h : Fin N) (s : Fin 6) (z1 z2 : Fin N),
      S.grp.s3Act s (S.grp.conj h z1) (S.grp.conj h z2) =
      (S.grp.conj h (S.grp.s3Act s z1 z2).1, S.grp.conj h (S.grp.s3Act s z1 z2).2) := by
    intro h s z1 z2
    rcases s with ⟨sv, hs⟩
    match sv, hs with
    | 0, _ | 1, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [FinGroup.s3Act, S.grp.conj_inv, S.grp.conj_mul]
  have hKt_conj : ∀ h z1 z2 : Fin N, Kt (S.grp.conj h z1) (S.grp.conj h z2) = Kt z1 z2 := by
    intro h z1 z2
    dsimp only [Kt]
    apply sumInt_congr; intro s
    rw [hs3_conj h s z1 z2]
    exact hK_conj h _ _
  -- S_3 invariance of Kt (permutation of Fin 6)
  have hKt_s3 : ∀ (t : Fin 6) (z1 z2 : Fin N),
      Kt (S.grp.s3Act t z1 z2).1 (S.grp.s3Act t z1 z2).2 = Kt z1 z2 := by
    intro t z1 z2
    dsimp only [Kt]
    rcases t with ⟨tv, ht⟩
    have hinv_diff : ∀ p q : Fin N,
        S.grp.inv (S.grp.mul (S.grp.inv p) q) = S.grp.mul (S.grp.inv q) p := by
      intro p q; rw [S.grp.inv_mul, S.grp.inv_inv]
    have hmul_z_diff : ∀ p q : Fin N,
        S.grp.mul p (S.grp.mul (S.grp.inv p) q) = q := by
      intro p q; rw [← S.grp.mul_assoc, S.grp.mul_inv_right, S.grp.mul_e_left]
    have hmul_diff_inv : ∀ p q : Fin N,
        S.grp.mul (S.grp.mul (S.grp.inv p) q) (S.grp.inv q) = S.grp.inv p := by
      intro p q; rw [S.grp.mul_assoc, S.grp.mul_inv_right, S.grp.mul_e_right]
    match tv, ht with
    | 0, _ => rfl
    | 1, _ =>
      simp only [sumInt, FinGroup.s3Act, Fin.val_castSucc, Fin.val_last]
      omega
    | 2, _ =>
      simp only [sumInt, FinGroup.s3Act, Fin.val_castSucc, Fin.val_last,
                 S.grp.inv_inv, hinv_diff, hmul_z_diff, hmul_diff_inv]
      omega
    | 3, _ =>
      simp only [sumInt, FinGroup.s3Act, Fin.val_castSucc, Fin.val_last,
                 S.grp.inv_inv, hinv_diff, hmul_z_diff, hmul_diff_inv]
      omega
    | 4, _ =>
      simp only [sumInt, FinGroup.s3Act, Fin.val_castSucc, Fin.val_last,
                 S.grp.inv_inv, hinv_diff, hmul_z_diff, hmul_diff_inv]
      omega
    | 5, _ =>
      simp only [sumInt, FinGroup.s3Act, Fin.val_castSucc, Fin.val_last,
                 S.grp.inv_inv, hinv_diff, hmul_z_diff, hmul_diff_inv]
      omega
  -- Step 3: Exact value of Kt on every pair `(z1, z2)` in orbit `r`!
  have hKt_const : ∀ (r : Fin G_orb) (z1 z2 : Fin N),
      S.pairOrb z1 z2 = some r → Kt z1 z2 = Kt (S.orbRep r).1 (S.orbRep r).2 := by
    intro r z1 z2 hp
    rcases S.orb_transitive r z1 z2 hp with ⟨g, s, hgs⟩
    have h1 := congrArg Prod.fst hgs
    have h2 := congrArg Prod.snd hgs
    dsimp at h1 h2
    rw [← h1, ← h2, hKt_conj g, hKt_s3 s]
  have hKt_val : ∀ (r : Fin G_orb) (z1 z2 : Fin N),
      S.pairOrb z1 z2 = some r → Kt z1 z2 = S.orbWeight r * S.m1Entry B r a b := by
    intro r z1 z2 hpo
    have hsum_lhs :
        sumInt (fun p1 : Fin N => sumInt (fun p2 : Fin N =>
          (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) * Kt p1 p2)) =
        S.orbPairSize r * Kt (S.orbRep r).1 (S.orbRep r).2 := by
      have hpt : ∀ p1 p2 : Fin N,
          (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) * Kt p1 p2 =
          (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) * Kt (S.orbRep r).1 (S.orbRep r).2 := by
        intro p1 p2
        by_cases hp : S.pairOrb p1 p2 = some r
        · simp [hp, hKt_const r p1 p2 hp]
        · have hbf : (S.pairOrb p1 p2 == some r) = false := beq_false_of_ne hp
          simp [hbf]
      rw [sumInt_congr (fun p1 => sumInt_congr (fun p2 => hpt p1 p2))]
      rw [sumInt_congr (fun p1 => sumInt_mul_right _ _), sumInt_mul_right, S.orbPairSize_eq r]
    have hsum_rhs :
        sumInt (fun p1 : Fin N => sumInt (fun p2 : Fin N =>
          (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) * Kt p1 p2)) =
        6 * (N : Int) * S.m1Entry B r a b := by
      -- Pull sum over s : Fin 6 outside and collapse via `sumInt_pair_s3`!
      have hpull_s :
          sumInt (fun p1 : Fin N => sumInt (fun p2 : Fin N =>
            (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) * Kt p1 p2)) =
          sumInt (fun s : Fin 6 =>
            sumInt (fun p1 : Fin N => sumInt (fun p2 : Fin N =>
              (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) *
              K (S.grp.s3Act s p1 p2).1 (S.grp.s3Act s p1 p2).2))) := by
        have h1 : ∀ p1 : Fin N,
            sumInt (fun p2 : Fin N => (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) * Kt p1 p2) =
            sumInt (fun s : Fin 6 => sumInt (fun p2 : Fin N =>
              (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) *
              K (S.grp.s3Act s p1 p2).1 (S.grp.s3Act s p1 p2).2)) := by
          intro p1
          rw [sumInt_swap]
          apply sumInt_congr; intro p2
          dsimp only [Kt]; rw [sumInt_mul_left]
        rw [sumInt_congr h1, sumInt_swap]
      rw [hpull_s]
      have hs_each : ∀ s : Fin 6,
          sumInt (fun p1 : Fin N => sumInt (fun p2 : Fin N =>
            (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) *
            K (S.grp.s3Act s p1 p2).1 (S.grp.s3Act s p1 p2).2)) =
          sumInt (fun p1 : Fin N => sumInt (fun p2 : Fin N =>
            (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) * K p1 p2)) := by
        intro s
        have hrew : ∀ p1 p2 : Fin N,
            (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) *
            K (S.grp.s3Act s p1 p2).1 (S.grp.s3Act s p1 p2).2 =
            (if S.pairOrb (S.grp.s3Act s p1 p2).1 (S.grp.s3Act s p1 p2).2 == some r then (1 : Int) else 0) *
            K (S.grp.s3Act s p1 p2).1 (S.grp.s3Act s p1 p2).2 := by
          intro p1 p2; rw [S.pairOrb_s3 s p1 p2]
        rw [sumInt_congr (fun p1 => sumInt_congr (fun p2 => hrew p1 p2))]
        exact S.grp.sumInt_pair_s3 s (fun q1 q2 => (if S.pairOrb q1 q2 == some r then (1 : Int) else 0) * K q1 q2)
      rw [sumInt_congr hs_each, sumInt_const]
      -- Now evaluate `∑_{p1, p2} 1[pairOrb p1 p2 = r] * K p1 p2 = N * m1Entry B r a b`!
      have hK_eval :
          sumInt (fun p1 : Fin N => sumInt (fun p2 : Fin N =>
            (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) * K p1 p2)) =
          (N : Int) * S.m1Entry B r a b := by
        -- Swap (p1, p2) inside (g, ya, yb) and collapse deltas!
        let T : Fin N → Fin N → Fin N → Fin N → Fin N → Int := fun p1 p2 g ya yb =>
          (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) *
          ((if B.inB a ya then (if S.grp.conj g ya = p1 then (1 : Int) else 0) else 0) *
           (if B.inB b yb then (if S.grp.conj g yb = p2 then (1 : Int) else 0) else 0))
        have hL :
            sumInt (fun p1 => sumInt (fun p2 => (if S.pairOrb p1 p2 == some r then (1 : Int) else 0) * K p1 p2)) =
            sumInt (fun p1 => sumInt (fun p2 => sumInt (fun g => sumInt (fun ya => sumInt (fun yb => T p1 p2 g ya yb))))) := by
          apply sumInt_congr; intro p1
          apply sumInt_congr; intro p2
          dsimp only [K, T]
          rw [← sumInt_mul_left]; apply sumInt_congr; intro g
          rw [← sumInt_mul_left]; apply sumInt_congr; intro ya
          rw [← sumInt_mul_left]
        rw [hL]
        -- Swap p1, p2 past g, ya, yb: (p1, p2, g, ya, yb) -> (g, ya, yb, p1, p2)
        have hsw :
            sumInt (fun p1 => sumInt (fun p2 => sumInt (fun g => sumInt (fun ya => sumInt (fun yb => T p1 p2 g ya yb))))) =
            sumInt (fun g => sumInt (fun ya => sumInt (fun yb => sumInt (fun p1 => sumInt (fun p2 => T p1 p2 g ya yb))))) := by
          have s1 : ∀ p1,
              sumInt (fun p2 => sumInt (fun g => sumInt (fun ya => sumInt (fun yb => T p1 p2 g ya yb)))) =
              sumInt (fun g => sumInt (fun ya => sumInt (fun yb => sumInt (fun p2 => T p1 p2 g ya yb)))) := by
            intro p1
            rw [sumInt_swap]; apply sumInt_congr; intro g
            rw [sumInt_swap]; apply sumInt_congr; intro ya
            rw [sumInt_swap]
          rw [sumInt_congr s1, sumInt_swap]; apply sumInt_congr; intro g
          rw [sumInt_swap]; apply sumInt_congr; intro ya
          rw [sumInt_swap]
        rw [hsw]
        -- Collapse p2 = conj g yb, then p1 = conj g ya!
        have hcol : ∀ g ya yb : Fin N,
            sumInt (fun p1 => sumInt (fun p2 => T p1 p2 g ya yb)) =
            if B.inB a ya then (if B.inB b yb then (if S.pairOrb ya yb == some r then 1 else 0) else 0) else 0 := by
          intro g ya yb
          by_cases ha : B.inB a ya = true
          · by_cases hb : B.inB b yb = true
            · simp only [ha, hb, ↓reduceIte]
              have hp1 : ∀ p1 : Fin N,
                  sumInt (fun p2 => T p1 p2 g ya yb) =
                  if p1 = S.grp.conj g ya then (if S.pairOrb (S.grp.conj g ya) (S.grp.conj g yb) == some r then 1 else 0) else 0 := by
                intro p1
                have hp2 : ∀ p2 : Fin N,
                    T p1 p2 g ya yb =
                    if p2 = S.grp.conj g yb then
                      (if p1 = S.grp.conj g ya then (if S.pairOrb (S.grp.conj g ya) (S.grp.conj g yb) == some r then 1 else 0) else 0)
                    else 0 := by
                  intro p2
                  dsimp only [T]
                  simp only [ha, hb, ↓reduceIte]
                  by_cases h2 : p2 = S.grp.conj g yb
                  · subst h2
                    by_cases h1 : p1 = S.grp.conj g ya
                    · subst h1; simp
                    · have h1' : S.grp.conj g ya ≠ p1 := Ne.symm h1
                      simp [h1, h1']
                  · have h2' : S.grp.conj g yb ≠ p2 := Ne.symm h2
                    simp [h2, h2']
                rw [sumInt_congr hp2, sumInt_indicator (S.grp.conj g yb)]
              rw [sumInt_congr hp1, sumInt_indicator (S.grp.conj g ya), S.pairOrb_conj g ya yb]
            · have hbf : B.inB b yb = false := Bool.eq_false_iff.mpr hb
              simp only [ha, hbf, Bool.false_eq_true, ↓reduceIte]
              have h0 : ∀ p1 p2, T p1 p2 g ya yb = 0 := by
                intro p1 p2; dsimp only [T]; simp [hbf]
              rw [sumInt_congr (fun p1 => (sumInt_congr (fun p2 => h0 p1 p2)).trans sumInt_zero), sumInt_zero]
          · have haf : B.inB a ya = false := Bool.eq_false_iff.mpr ha
            simp only [haf, Bool.false_eq_true, ↓reduceIte]
            have h0 : ∀ p1 p2, T p1 p2 g ya yb = 0 := by
              intro p1 p2; dsimp only [T]; simp [haf]
            rw [sumInt_congr (fun p1 => (sumInt_congr (fun p2 => h0 p1 p2)).trans sumInt_zero), sumInt_zero]
        rw [sumInt_congr (fun g => sumInt_congr (fun ya => sumInt_congr (fun yb => hcol g ya yb)))]
        rw [sumInt_const]
        congr 1
        -- Collapse ya over B_a using K-transitivity!
        unfold m1Entry
        have hya_const : ∀ ya : Fin N,
            sumInt (fun yb : Fin N =>
              if B.inB a ya then (if B.inB b yb then (if S.pairOrb ya yb == some r then 1 else 0) else 0) else 0) =
            (if B.inB a ya then (1 : Int) else 0) *
            sumInt (fun yb : Fin N => if B.inB b yb then (if S.pairOrb (B.rep a) yb == some r then 1 else 0) else 0) := by
          intro ya
          by_cases ha : B.inB a ya = true
          · simp only [ha, ↓reduceIte, Int.one_mul]
            rcases B.k_transitive a ya ha with ⟨k, hk_inv, hk_rep⟩
            rw [← hk_rep]
            rw [← S.grp.sumInt_conj_bij k (fun yb => if B.inB b yb then (if S.pairOrb (S.grp.conj k (B.rep a)) yb == some r then 1 else 0) else 0)]
            apply sumInt_congr; intro yb
            rw [hk_inv b yb, S.pairOrb_conj k (B.rep a) yb]
          · have haf : B.inB a ya = false := Bool.eq_false_iff.mpr ha
            simp only [haf, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, sumInt_zero]
        rw [sumInt_congr hya_const, sumInt_mul_right, B.size_eq a]
      rw [hK_eval, ← Int.mul_assoc]
      rfl
    have hmul_eq : S.orbPairSize r * Kt (S.orbRep r).1 (S.orbRep r).2 =
                   S.orbPairSize r * (S.orbWeight r * S.m1Entry B r a b) := by
      rw [← hsum_lhs, hsum_rhs, ← Int.mul_assoc, S.orbWeight_mul r]
    have hpos := S.orbPairSize_pos r
    have hrep_eq : Kt (S.orbRep r).1 (S.orbRep r).2 = S.orbWeight r * S.m1Entry B r a b := by
      have hne : S.orbPairSize r ≠ 0 := by omega
      exact Int.eq_of_mul_eq_mul_left hne hmul_eq
    rw [hKt_const r z1 z2 hpo, hrep_eq]
  -- Step 4: Connect RHS Gram sum to `6 * ∑_{u,v,w} x u * x v * x w * K (u⁻¹v) (u⁻¹w)`!
  have hgram_to_K :
      sumInt (fun u : Fin N => sumInt (fun g : Fin N => (6 * x u) * (V a u g * V b u g))) =
      6 * sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        x u * x v * x w * K (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w)))) := by
    have hu_eq : ∀ u : Fin N,
        sumInt (fun g : Fin N => (6 * x u) * (V a u g * V b u g)) =
        6 * sumInt (fun v => sumInt (fun w =>
          x u * x v * x w * K (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w))) := by
      intro u
      have hpull6 :
          sumInt (fun g : Fin N => (6 * x u) * (V a u g * V b u g)) =
          6 * sumInt (fun g : Fin N => x u * (V a u g * V b u g)) := by
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro g; exact Int.mul_assoc 6 (x u) _
      rw [hpull6]; congr 1
      -- Expand V a u g * V b u g and rewrite x(u * conj g ya) = ∑_v x v * 1[conj g ya = u⁻¹v]!
      have hfg : ∀ g : Fin N,
          x u * (V a u g * V b u g) =
          sumInt (fun ya => sumInt (fun yb => sumInt (fun v => sumInt (fun w =>
            x u * x v * x w *
            ((if B.inB a ya then (if S.grp.conj g ya = S.grp.mul (S.grp.inv u) v then (1 : Int) else 0) else 0) *
             (if B.inB b yb then (if S.grp.conj g yb = S.grp.mul (S.grp.inv u) w then (1 : Int) else 0) else 0)))))) := by
        intro g
        dsimp only [V]
        have hexp :
            x u * (sumInt (fun ya => if B.inB a ya then x (S.grp.mul u (S.grp.conj g ya)) else 0) *
                   sumInt (fun yb => if B.inB b yb then x (S.grp.mul u (S.grp.conj g yb)) else 0)) =
            sumInt (fun ya => sumInt (fun yb =>
              x u * ((if B.inB a ya then x (S.grp.mul u (S.grp.conj g ya)) else 0) *
                     (if B.inB b yb then x (S.grp.mul u (S.grp.conj g yb)) else 0)))) := by
          rw [← sumInt_mul_right, ← sumInt_mul_left]
          apply sumInt_congr; intro ya
          rw [← sumInt_mul_left, ← sumInt_mul_left]
        rw [hexp]
        apply sumInt_congr; intro ya
        apply sumInt_congr; intro yb
        -- Evaluate inner (v, w) delta sum!
        have hv_eq : ∀ v : Fin N,
            S.grp.conj g ya = S.grp.mul (S.grp.inv u) v ↔ v = S.grp.mul u (S.grp.conj g ya) := by
          intro v; constructor
          · intro h; rw [h, ← S.grp.mul_assoc, S.grp.mul_inv_right, S.grp.mul_e_left]
          · intro h; rw [h, ← S.grp.mul_assoc, S.grp.mul_inv_left, S.grp.mul_e_left]
        have hw_eq : ∀ w : Fin N,
            S.grp.conj g yb = S.grp.mul (S.grp.inv u) w ↔ w = S.grp.mul u (S.grp.conj g yb) := by
          intro w; constructor
          · intro h; rw [h, ← S.grp.mul_assoc, S.grp.mul_inv_right, S.grp.mul_e_left]
          · intro h; rw [h, ← S.grp.mul_assoc, S.grp.mul_inv_left, S.grp.mul_e_left]
        by_cases ha : B.inB a ya = true
        · by_cases hb : B.inB b yb = true
          · simp only [ha, hb, ↓reduceIte]
            have hinner_v : ∀ v : Fin N,
                sumInt (fun w : Fin N =>
                  x u * x v * x w *
                  ((if S.grp.conj g ya = S.grp.mul (S.grp.inv u) v then (1 : Int) else 0) *
                   (if S.grp.conj g yb = S.grp.mul (S.grp.inv u) w then (1 : Int) else 0))) =
                if v = S.grp.mul u (S.grp.conj g ya) then
                  x u * (x (S.grp.mul u (S.grp.conj g ya)) * x (S.grp.mul u (S.grp.conj g yb)))
                else 0 := by
              intro v
              have hinner_w : ∀ w : Fin N,
                  x u * x v * x w *
                  ((if S.grp.conj g ya = S.grp.mul (S.grp.inv u) v then (1 : Int) else 0) *
                   (if S.grp.conj g yb = S.grp.mul (S.grp.inv u) w then (1 : Int) else 0)) =
                  if w = S.grp.mul u (S.grp.conj g yb) then
                    (if v = S.grp.mul u (S.grp.conj g ya) then
                      x u * (x (S.grp.mul u (S.grp.conj g ya)) * x (S.grp.mul u (S.grp.conj g yb)))
                    else 0)
                  else 0 := by
                intro w
                simp only [hv_eq v, hw_eq w]
                by_cases hww : w = S.grp.mul u (S.grp.conj g yb)
                · subst hww
                  by_cases hvv : v = S.grp.mul u (S.grp.conj g ya)
                  · subst hvv; simp [Int.mul_assoc]
                  · simp [hvv]
                · simp [hww]
              rw [sumInt_congr hinner_w, sumInt_indicator (S.grp.mul u (S.grp.conj g yb))]
            rw [sumInt_congr hinner_v, sumInt_indicator (S.grp.mul u (S.grp.conj g ya))]
          · have hbf : B.inB b yb = false := Bool.eq_false_iff.mpr hb
            simp only [ha, hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            symm
            rw [sumInt_congr (fun v => (sumInt_congr (fun w => by simp)).trans sumInt_zero), sumInt_zero]
        · have haf : B.inB a ya = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.mul_zero]
          symm
          rw [sumInt_congr (fun v => (sumInt_congr (fun w => by simp)).trans sumInt_zero), sumInt_zero]
      rw [sumInt_congr hfg]
      -- Swap (g, ya, yb, v, w) -> (v, w, g, ya, yb)
      let Q : Fin N → Fin N → Fin N → Fin N → Fin N → Int := fun g ya yb v w =>
        x u * x v * x w *
        ((if B.inB a ya then (if S.grp.conj g ya = S.grp.mul (S.grp.inv u) v then (1 : Int) else 0) else 0) *
         (if B.inB b yb then (if S.grp.conj g yb = S.grp.mul (S.grp.inv u) w then (1 : Int) else 0) else 0))
      have hsw1 : ∀ g,
          sumInt (fun ya => sumInt (fun yb => sumInt (fun v => sumInt (fun w => Q g ya yb v w)))) =
          sumInt (fun v => sumInt (fun w => sumInt (fun ya => sumInt (fun yb => Q g ya yb v w)))) := by
        intro g
        have s1 : ∀ ya, sumInt (fun yb => sumInt (fun v => sumInt (fun w => Q g ya yb v w))) =
                        sumInt (fun v => sumInt (fun w => sumInt (fun yb => Q g ya yb v w))) := by
          intro ya; rw [sumInt_swap]; apply sumInt_congr; intro v; exact sumInt_swap _
        rw [sumInt_congr s1, sumInt_swap]; apply sumInt_congr; intro v; exact sumInt_swap _
      change sumInt (fun g => sumInt (fun ya => sumInt (fun yb => sumInt (fun v => sumInt (fun w => Q g ya yb v w))))) = _
      rw [sumInt_congr hsw1, sumInt_swap]
      apply sumInt_congr; intro v
      rw [sumInt_swap]
      apply sumInt_congr; intro w
      dsimp only [K, Q]
      rw [← sumInt_mul_left]; apply sumInt_congr; intro g
      rw [← sumInt_mul_left]; apply sumInt_congr; intro ya
      rw [← sumInt_mul_left]
    rw [sumInt_congr hu_eq, sumInt_mul_left]
  -- Step 5: Combine via `sumInt_triple_s3` and `hKt_val`!
  rw [hgram_to_K, S.grp.sumInt_triple_s3 x K]
  -- Collapse LHS `∑_r P(r) * m1Entry B r a b` into triple sum!
  unfold codeOrbP tripleCount
  have hLHS :
      sumInt (fun r : Fin G_orb => S.orbWeight r *
        sumInt (fun u => sumInt (fun v => sumInt (fun w =>
          x u * x v * x w * (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0)))) *
        S.m1Entry B r a b) =
      sumInt (fun u => sumInt (fun v => sumInt (fun w =>
        x u * x v * x w *
        sumInt (fun r : Fin G_orb =>
          (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0) *
          (S.orbWeight r * S.m1Entry B r a b))))) := by
    have hmove : ∀ r : Fin G_orb,
        S.orbWeight r *
          sumInt (fun u => sumInt (fun v => sumInt (fun w =>
            x u * x v * x w * (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0)))) *
          S.m1Entry B r a b =
        sumInt (fun u => sumInt (fun v => sumInt (fun w =>
          x u * x v * x w *
          ((if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0) *
           (S.orbWeight r * S.m1Entry B r a b))))) := by
      intro r
      rw [Int.mul_right_comm, ← sumInt_mul_left]
      apply sumInt_congr; intro u
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro v
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro w
      rw [Int.mul_left_comm (S.orbWeight r * S.m1Entry B r a b), Int.mul_comm (S.orbWeight r * S.m1Entry B r a b)]
    rw [sumInt_congr hmove, sumInt_swap]
    apply sumInt_congr; intro u
    rw [sumInt_swap]
    apply sumInt_congr; intro v
    rw [sumInt_swap]
    apply sumInt_congr; intro w
    rw [sumInt_mul_left]
  rw [hLHS]
  apply sumInt_congr; intro u
  apply sumInt_congr; intro v
  apply sumInt_congr; intro w
  by_cases hu : u ∈ C
  · by_cases hv : v ∈ C
    · by_cases hw : w ∈ C
      · have hall1 : S.allowed (S.grp.mul (S.grp.inv u) v) = true := hval u hu v hv
        have hall2 : S.allowed (S.grp.mul (S.grp.inv u) w) = true := hval u hu w hw
        have hall3 : S.allowed (S.grp.mul (S.grp.inv (S.grp.mul (S.grp.inv u) v)) (S.grp.mul (S.grp.inv u) w)) = true := by
          rw [S.grp.rel_diff]; exact hval v hv w hw
        have hsome : (S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w)).isSome = true := by
          rw [S.pairOrb_some_iff, hall1, hall2, hall3]; rfl
        cases hpo : S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) with
        | none => simp [hpo] at hsome
        | some r0 =>
          have hr_eval :
              sumInt (fun r : Fin G_orb =>
                (if some r0 == some r then (1 : Int) else 0) * (S.orbWeight r * S.m1Entry B r a b)) =
              S.orbWeight r0 * S.m1Entry B r0 a b := by
            have hpt : ∀ r : Fin G_orb,
                (if some r0 == some r then (1 : Int) else 0) * (S.orbWeight r * S.m1Entry B r a b) =
                if r = r0 then S.orbWeight r0 * S.m1Entry B r0 a b else 0 := by
              intro r
              by_cases hrr : r = r0
              · subst hrr; simp
              · have hne : some r0 ≠ some r := fun h => hrr (Option.some.inj h).symm
                have hbf : (some r0 == some r) = false := beq_false_of_ne hne
                simp [hrr, hbf]
            rw [sumInt_congr hpt, sumInt_indicator r0]
          rw [hr_eval]
          congr 1
          exact (hKt_val r0 _ _ hpo).symm
      · have hw0 : x w = 0 := (codeInd_eq_zero_iff C w).mpr hw
        simp [hw0]
    · have hv0 : x v = 0 := (codeInd_eq_zero_iff C v).mpr hv
      simp [hv0]
  · have hu0 : x u = 0 := (codeInd_eq_zero_iff C u).mpr hu
    simp [hu0]

/-- MASTER THEOREM A: Every positive 3-point subgroup-orbit moment block `M_1` is
    AUTOMATICALLY `CoreKernel.IsGramPSD (α := Int)` for EVERY valid code `C`! -/
theorem scheme_m1_isGramPSD {d : Nat} (B : BasisOrbitFamily N d S.grp)
    (blk : LdltMatBlock G_orb) (hdim : blk.dim = d)
    (hA : ∀ (r : Fin G_orb) (i j : Fin blk.dim),
      blk.A r i j = S.m1Entry B r ⟨i.val, hdim ▸ i.isLt⟩ ⟨j.val, hdim ▸ j.isLt⟩)
    (C : List (Fin N)) (hval : S.IsValidCode C) :
    IsGramPSD (α := Int) blk (S.codeOrbP (codeInd C)) := by
  let x := codeInd C
  let V : Fin blk.dim → Fin N → Fin N → Int := fun i u g =>
    sumInt (fun y : Fin N => if B.inB ⟨i.val, hdim ▸ i.isLt⟩ y then x (S.grp.mul u (S.grp.conj g y)) else 0)
  apply double_gram_isGramPSD S.hN blk (S.codeOrbP x) (fun u _ => 6 * x u) V
  · intro u _; dsimp only [x]; have := codeInd_nonneg C u; omega
  · intro i j
    have hcongr : sumInt (fun r => S.codeOrbP x r * blk.A r i j) =
                  sumInt (fun r => S.codeOrbP x r * S.m1Entry B r ⟨i.val, hdim ▸ i.isLt⟩ ⟨j.val, hdim ▸ j.isLt⟩) := by
      apply sumInt_congr; intro r; rw [hA r i j]
    rw [hcongr]
    exact S.scheme_m1_gram_identity B C hval ⟨i.val, hdim ▸ i.isLt⟩ ⟨j.val, hdim ▸ j.isLt⟩

/-- Core 2-point positive part of `M_2`:
    `6 * ∑_{u ∈ G, g ∈ G} v_a(u, g) v_b(u, g) = ∑_{r : Fin G_orb} P(r) * m2PosEntry B r a b`! -/
theorem scheme_m2_pos_identity {d : Nat} (B : BasisOrbitFamily N d S.grp)
    (C : List (Fin N)) (hnd : C.Nodup) (hval : S.IsValidCode C) (a b : Fin d) :
    let x := codeInd C
    let V : Fin d → Fin N → Fin N → Int := fun i u g =>
      sumInt (fun y : Fin N => if B.inB i y then x (S.grp.mul u (S.grp.conj g y)) else 0)
    sumInt (fun r : Fin G_orb => S.codeOrbP x r * S.m2PosEntry B r a b) =
    sumInt (fun u : Fin N => sumInt (fun g : Fin N => (6 : Int) * (V a u g * V b u g))) := by
  intro x V
  -- Define 2-point conjugation kernel J(z) = #{(g, ya, yb) : conj g (ya⁻¹ yb) = z}
  let J : Fin N → Int := fun z =>
    sumInt (fun g : Fin N => sumInt (fun ya : Fin N => sumInt (fun yb : Fin N =>
      if B.inB a ya then
        (if B.inB b yb then
          (if S.grp.conj g (S.grp.mul (S.grp.inv ya) yb) = z then (1 : Int) else 0)
         else 0)
      else 0)))
  have hJ_conj : ∀ h z : Fin N, J (S.grp.conj h z) = J z := by
    intro h z
    dsimp only [J]
    rw [← S.grp.sumInt_mul_left_bij h]
    apply sumInt_congr; intro g
    apply sumInt_congr; intro ya
    apply sumInt_congr; intro yb
    have heq : S.grp.conj (S.grp.mul h g) (S.grp.mul (S.grp.inv ya) yb) = S.grp.conj h z ↔
               S.grp.conj g (S.grp.mul (S.grp.inv ya) yb) = z := by
      rw [← S.grp.conj_conj h g]
      constructor
      · intro h1; have := congrArg (S.grp.conj (S.grp.inv h)) h1
        rw [S.grp.conj_inv_left, S.grp.conj_inv_left] at this; exact this
      · intro h1; rw [h1]
    simp only [heq]
  have hJ_const : ∀ (r : Fin G_orb) (z : Fin N), S.classOrb z = some r → J z = J (S.clsRep r) := by
    intro r z hc
    rcases S.classOrb_transitive r z hc with ⟨g, hg⟩
    rw [← hg, hJ_conj g]
  have hJ_sum : ∀ (r : Fin G_orb),
      sumInt (fun z : Fin N => (if S.classOrb z == some r then (1 : Int) else 0) * J z) =
      (N : Int) * S.m2PosEntry B r a b := by
    intro r
    let T : Fin N → Fin N → Fin N → Fin N → Int := fun z g ya yb =>
      (if S.classOrb z == some r then (1 : Int) else 0) *
      (if B.inB a ya then
        (if B.inB b yb then
          (if S.grp.conj g (S.grp.mul (S.grp.inv ya) yb) = z then (1 : Int) else 0)
         else 0)
       else 0)
    have hL :
        sumInt (fun z => (if S.classOrb z == some r then (1 : Int) else 0) * J z) =
        sumInt (fun z => sumInt (fun g => sumInt (fun ya => sumInt (fun yb => T z g ya yb)))) := by
      apply sumInt_congr; intro z; dsimp only [J, T]
      rw [← sumInt_mul_left]; apply sumInt_congr; intro g
      rw [← sumInt_mul_left]; apply sumInt_congr; intro ya
      rw [← sumInt_mul_left]
    rw [hL, sumInt_swap]
    have hsw : ∀ g,
        sumInt (fun z => sumInt (fun ya => sumInt (fun yb => T z g ya yb))) =
        sumInt (fun ya => sumInt (fun yb => sumInt (fun z => T z g ya yb))) := by
      intro g; rw [sumInt_swap]; apply sumInt_congr; intro ya; exact sumInt_swap _
    rw [sumInt_congr hsw]
    have hcol : ∀ g ya yb : Fin N,
        sumInt (fun z => T z g ya yb) =
        if B.inB a ya then (if B.inB b yb then (if S.classOrb (S.grp.mul (S.grp.inv ya) yb) == some r then 1 else 0) else 0) else 0 := by
      intro g ya yb
      by_cases ha : B.inB a ya = true
      · by_cases hb : B.inB b yb = true
        · simp only [ha, hb, ↓reduceIte]
          have hz : ∀ z : Fin N,
              T z g ya yb =
              if z = S.grp.conj g (S.grp.mul (S.grp.inv ya) yb) then
                (if S.classOrb (S.grp.conj g (S.grp.mul (S.grp.inv ya) yb)) == some r then 1 else 0)
              else 0 := by
            intro z; dsimp only [T]; simp only [ha, hb, ↓reduceIte]
            by_cases hze : z = S.grp.conj g (S.grp.mul (S.grp.inv ya) yb)
            · subst hze; simp
            · have hze' : S.grp.conj g (S.grp.mul (S.grp.inv ya) yb) ≠ z := Ne.symm hze
              simp [hze, hze']
          rw [sumInt_congr hz, sumInt_indicator, S.classOrb_conj g]
        · have hbf : B.inB b yb = false := Bool.eq_false_iff.mpr hb
          simp only [ha, hbf, Bool.false_eq_true, ↓reduceIte]
          exact (sumInt_congr (fun z => by dsimp only [T]; simp [hbf])).trans sumInt_zero
      · have haf : B.inB a ya = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte]
        exact (sumInt_congr (fun z => by dsimp only [T]; simp [haf])).trans sumInt_zero
    rw [sumInt_congr (fun g => sumInt_congr (fun ya => sumInt_congr (fun yb => hcol g ya yb)))]
    rw [sumInt_const]
    congr 1
    unfold m2PosEntry
    have hya_const : ∀ ya : Fin N,
        sumInt (fun yb : Fin N =>
          if B.inB a ya then (if B.inB b yb then (if S.classOrb (S.grp.mul (S.grp.inv ya) yb) == some r then 1 else 0) else 0) else 0) =
        (if B.inB a ya then (1 : Int) else 0) *
        sumInt (fun yb : Fin N => if B.inB b yb then (if S.classOrb (S.grp.mul (S.grp.inv (B.rep a)) yb) == some r then 1 else 0) else 0) := by
      intro ya
      by_cases ha : B.inB a ya = true
      · simp only [ha, ↓reduceIte, Int.one_mul]
        rcases B.k_transitive a ya ha with ⟨k, hk_inv, hk_rep⟩
        rw [← hk_rep]
        rw [← S.grp.sumInt_conj_bij k (fun yb =>
          if B.inB b yb then (if S.classOrb (S.grp.mul (S.grp.inv (S.grp.conj k (B.rep a))) yb) == some r then 1 else 0) else 0)]
        apply sumInt_congr; intro yb
        rw [hk_inv b yb, ← S.grp.conj_inv k (B.rep a), ← S.grp.conj_mul k, S.classOrb_conj k]
      · have haf : B.inB a ya = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, sumInt_zero]
    rw [sumInt_congr hya_const, sumInt_mul_right, B.size_eq a]
  -- Exact value: `clsSize r * J z = N * m2PosEntry B r a b` whenever `classOrb z = some r`!
  have hJ_val : ∀ (r : Fin G_orb) (z : Fin N), S.classOrb z = some r →
      S.clsSize r * J z = (N : Int) * S.m2PosEntry B r a b := by
    intro r z hc
    rw [hJ_const r z hc, ← hJ_sum r, ← S.clsSize_eq r, ← sumInt_mul_right]
    apply sumInt_congr; intro z'
    by_cases hc' : S.classOrb z' = some r
    · simp [hc', hJ_const r z' hc']
    · have hbf : (S.classOrb z' == some r) = false := beq_false_of_ne hc'
      simp [hbf]
  -- Evaluate RHS = `6 * ∑_{v, w} x v * x w * J (v⁻¹ w)` by substituting `v = u * conj g ya`!
  have hRHS_to_J :
      sumInt (fun u : Fin N => sumInt (fun g : Fin N => (6 : Int) * (V a u g * V b u g))) =
      6 * sumInt (fun v : Fin N => sumInt (fun w : Fin N =>
        x v * x w * J (S.grp.mul (S.grp.inv v) w))) := by
    rw [sumInt_congr (fun u => sumInt_mul_left 6 _), sumInt_mul_left]
    congr 1
    rw [sumInt_swap]
    have hg_eq : ∀ g : Fin N,
        sumInt (fun u : Fin N => V a u g * V b u g) =
        sumInt (fun ya => sumInt (fun yb => sumInt (fun v => sumInt (fun w =>
          x v * x w *
          (if B.inB a ya then
            (if B.inB b yb then
              (if S.grp.conj g (S.grp.mul (S.grp.inv ya) yb) = S.grp.mul (S.grp.inv v) w then (1 : Int) else 0)
             else 0)
           else 0))))) := by
      intro g
      have hexp : ∀ u : Fin N,
          V a u g * V b u g =
          sumInt (fun ya => sumInt (fun yb =>
            if B.inB a ya then
              (if B.inB b yb then x (S.grp.mul u (S.grp.conj g ya)) * x (S.grp.mul u (S.grp.conj g yb)) else 0)
            else 0)) := by
        intro u; dsimp only [V]
        rw [← sumInt_mul_right]
        apply sumInt_congr; intro ya
        by_cases ha : B.inB a ya = true
        · simp only [ha, ↓reduceIte]
          rw [← sumInt_mul_left]
          apply sumInt_congr; intro yb
          by_cases hb : B.inB b yb = true <;> simp [hb]
        · have haf : B.inB a ya = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, sumInt_zero]
      rw [sumInt_congr hexp, sumInt_swap]
      apply sumInt_congr; intro ya
      rw [sumInt_swap]
      apply sumInt_congr; intro yb
      by_cases ha : B.inB a ya = true
      · by_cases hb : B.inB b yb = true
        · simp only [ha, hb, ↓reduceIte]
          -- Reindex `u` via `v = u * conj g ya`, i.e., `u = v * inv (conj g ya)`!
          rw [← S.grp.sumInt_mul_right_bij (S.grp.inv (S.grp.conj g ya))]
          apply sumInt_congr; intro v
          have hshift1 : S.grp.mul (S.grp.mul v (S.grp.inv (S.grp.conj g ya))) (S.grp.conj g ya) = v := by
            rw [S.grp.mul_assoc, S.grp.mul_inv_left, S.grp.mul_e_right]
          have hshift2 : S.grp.mul (S.grp.mul v (S.grp.inv (S.grp.conj g ya))) (S.grp.conj g yb) =
                         S.grp.mul v (S.grp.conj g (S.grp.mul (S.grp.inv ya) yb)) := by
            rw [S.grp.mul_assoc, S.grp.conj_mul, S.grp.conj_inv]
          rw [hshift1, hshift2]
          have hw_ind : ∀ w : Fin N,
              x v * x w * (if S.grp.conj g (S.grp.mul (S.grp.inv ya) yb) = S.grp.mul (S.grp.inv v) w then (1 : Int) else 0) =
              if w = S.grp.mul v (S.grp.conj g (S.grp.mul (S.grp.inv ya) yb)) then
                x v * x (S.grp.mul v (S.grp.conj g (S.grp.mul (S.grp.inv ya) yb)))
              else 0 := by
            intro w
            have heqv : S.grp.conj g (S.grp.mul (S.grp.inv ya) yb) = S.grp.mul (S.grp.inv v) w ↔
                        w = S.grp.mul v (S.grp.conj g (S.grp.mul (S.grp.inv ya) yb)) := by
              constructor
              · intro h; rw [h, ← S.grp.mul_assoc, S.grp.mul_inv_right, S.grp.mul_e_left]
              · intro h; rw [h, ← S.grp.mul_assoc, S.grp.mul_inv_left, S.grp.mul_e_left]
            simp only [heqv]
            by_cases hwv : w = S.grp.mul v (S.grp.conj g (S.grp.mul (S.grp.inv ya) yb))
            · subst hwv; simp
            · simp [hwv]
          rw [sumInt_congr hw_ind, sumInt_indicator]
        · have hbf : B.inB b yb = false := Bool.eq_false_iff.mpr hb
          simp only [ha, hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, sumInt_zero]
      · have haf : B.inB a ya = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, sumInt_zero]
    rw [sumInt_congr hg_eq]
    -- Swap (g, ya, yb, v, w) -> (v, w, g, ya, yb)
    let Q : Fin N → Fin N → Fin N → Fin N → Fin N → Int := fun g ya yb v w =>
      x v * x w *
      (if B.inB a ya then
        (if B.inB b yb then
          (if S.grp.conj g (S.grp.mul (S.grp.inv ya) yb) = S.grp.mul (S.grp.inv v) w then (1 : Int) else 0)
         else 0)
       else 0)
    have hsw1 : ∀ g,
        sumInt (fun ya => sumInt (fun yb => sumInt (fun v => sumInt (fun w => Q g ya yb v w)))) =
        sumInt (fun v => sumInt (fun w => sumInt (fun ya => sumInt (fun yb => Q g ya yb v w)))) := by
      intro g
      have s1 : ∀ ya, sumInt (fun yb => sumInt (fun v => sumInt (fun w => Q g ya yb v w))) =
                      sumInt (fun v => sumInt (fun w => sumInt (fun yb => Q g ya yb v w))) := by
        intro ya; rw [sumInt_swap]; apply sumInt_congr; intro v; exact sumInt_swap _
      rw [sumInt_congr s1, sumInt_swap]; apply sumInt_congr; intro v; exact sumInt_swap _
    change sumInt (fun g => sumInt (fun ya => sumInt (fun yb => sumInt (fun v => sumInt (fun w => Q g ya yb v w))))) = _
    rw [sumInt_congr hsw1, sumInt_swap]
    apply sumInt_congr; intro v
    rw [sumInt_swap]
    apply sumInt_congr; intro w
    dsimp only [J, Q]
    rw [← sumInt_mul_left]; apply sumInt_congr; intro g
    rw [← sumInt_mul_left]; apply sumInt_congr; intro ya
    rw [← sumInt_mul_left]
  -- Now compare term-by-term over `r : Fin G_orb`!
  rw [hRHS_to_J]
  have hRHS_split :
      6 * sumInt (fun v => sumInt (fun w => x v * x w * J (S.grp.mul (S.grp.inv v) w))) =
      sumInt (fun r : Fin G_orb => 6 * S.pairCount x r * J (S.clsRep r)) := by
    have hpart : ∀ v w : Fin N,
        x v * x w * J (S.grp.mul (S.grp.inv v) w) =
        sumInt (fun r : Fin G_orb =>
          x v * x w * (if S.classOrb (S.grp.mul (S.grp.inv v) w) == some r then 1 else 0) * J (S.clsRep r)) := by
      intro v w
      by_cases hv : v ∈ C
      · by_cases hw : w ∈ C
        · have hall := hval v hv w hw
          have hsome : (S.classOrb (S.grp.mul (S.grp.inv v) w)).isSome = true := by
            rw [S.classOrb_some_iff]; exact hall
          cases hco : S.classOrb (S.grp.mul (S.grp.inv v) w) with
          | none => simp [hco] at hsome
          | some r0 =>
            have hpt : ∀ r : Fin G_orb,
                x v * x w * (if some r0 == some r then 1 else 0) * J (S.clsRep r) =
                if r = r0 then x v * x w * J (S.clsRep r0) else 0 := by
              intro r
              by_cases hrr : r = r0
              · subst hrr; simp
              · have hne : some r0 ≠ some r := fun h => hrr (Option.some.inj h).symm
                have hbf : (some r0 == some r) = false := beq_false_of_ne hne
                simp [hrr, hbf]
            rw [sumInt_congr hpt, sumInt_indicator r0, hJ_const r0 _ hco]
        · have hw0 : x w = 0 := (codeInd_eq_zero_iff C w).mpr hw
          simp [hw0, sumInt_zero]
      · have hv0 : x v = 0 := (codeInd_eq_zero_iff C v).mpr hv
        simp [hv0, sumInt_zero]
    rw [sumInt_congr (fun v => sumInt_congr (fun w => hpart v w))]
    rw [sumInt_congr (fun v => sumInt_swap _), sumInt_swap, ← sumInt_mul_left]
    apply sumInt_congr; intro r
    unfold pairCount
    rw [Int.mul_assoc 6, sumInt_congr (fun v => sumInt_mul_right _ _), sumInt_mul_right]
  rw [hRHS_split]
  apply sumInt_congr; intro r
  by_cases hcs : 0 < S.clsSize r
  · -- Non-empty conjugacy class: cancel `clsSize r > 0`!
    have h1 := S.clsSize_mul_codeOrbP C hnd r hcs
    have h2 : S.clsSize r * J (S.clsRep r) = (N : Int) * S.m2PosEntry B r a b := by
      rw [← hJ_sum r, ← S.clsSize_eq r, ← sumInt_mul_right]
      apply sumInt_congr; intro z'
      by_cases hc' : S.classOrb z' = some r
      · simp [hc', hJ_const r z' hc']
      · have hbf : (S.classOrb z' == some r) = false := beq_false_of_ne hc'
        simp [hbf]
    have hmul :
        S.clsSize r * (S.codeOrbP x r * S.m2PosEntry B r a b) =
        S.clsSize r * (6 * S.pairCount x r * J (S.clsRep r)) := by
      calc S.clsSize r * (S.codeOrbP x r * S.m2PosEntry B r a b)
          = (S.clsSize r * S.codeOrbP x r) * S.m2PosEntry B r a b := by rw [Int.mul_assoc]
        _ = (6 * (N : Int) * S.pairCount x r) * S.m2PosEntry B r a b := by rw [h1]
        _ = 6 * S.pairCount x r * ((N : Int) * S.m2PosEntry B r a b) := by
              rw [Int.mul_right_comm 6 (N : Int), Int.mul_assoc (6 * S.pairCount x r)]
        _ = 6 * S.pairCount x r * (S.clsSize r * J (S.clsRep r)) := by rw [← h2]
        _ = S.clsSize r * (6 * S.pairCount x r * J (S.clsRep r)) := by
              rw [Int.mul_left_comm (6 * S.pairCount x r), Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_left (by omega) hmul
  · -- Empty class (pure 3-point orbit): both `m2PosEntry` and `pairCount` are identically 0!
    have hcs_nn : 0 ≤ S.clsSize r := by
      rw [← S.clsSize_eq r]; apply sumInt_nonneg; intro z; split <;> omega
    have hcs0 : S.clsSize r = 0 := by omega
    have hno_cls : ∀ z : Fin N, S.classOrb z ≠ some r := by
      intro z hcz
      have hge : 1 ≤ S.clsSize r := by
        rw [← S.clsSize_eq r]
        have hle : sumInt (fun z' : Fin N => if z' = z then (1 : Int) else 0) ≤
                   sumInt (fun z' : Fin N => if S.classOrb z' == some r then (1 : Int) else 0) := by
          apply sumInt_le; intro z'
          by_cases hzz : z' = z
          · subst hzz; simp [hcz]
          · simp only [hzz, ↓reduceIte]; split <;> omega
        rw [sumInt_indicator z 1] at hle; exact hle
      omega
    have hm2_0 : S.m2PosEntry B r a b = 0 := by
      unfold m2PosEntry
      have h0 : ∀ yb : Fin N,
          (if B.inB b yb then (if S.classOrb (S.grp.mul (S.grp.inv (B.rep a)) yb) == some r then (1 : Int) else 0) else 0) = 0 := by
        intro yb
        have hbf : (S.classOrb (S.grp.mul (S.grp.inv (B.rep a)) yb) == some r) = false :=
          beq_false_of_ne (hno_cls _)
        simp [hbf]
      rw [sumInt_congr h0, sumInt_zero, Int.mul_zero]
    have hpc_0 : S.pairCount x r = 0 := by
      unfold pairCount
      have h0 : ∀ u v : Fin N,
          x u * x v * (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r then (1 : Int) else 0) = 0 := by
        intro u v
        have hbf : (S.classOrb (S.grp.mul (S.grp.inv u) v) == some r) = false :=
          beq_false_of_ne (hno_cls _)
        simp [hbf]
      rw [sumInt_congr (fun u => (sumInt_congr (fun v => h0 u v)).trans sumInt_zero), sumInt_zero]
    rw [hm2_0, hpc_0]; simp

/-- MASTER THEOREM B: Every negative 3-point complement subgroup-orbit moment block `M_2` is
    AUTOMATICALLY `CoreKernel.IsGramPSD (α := Int)` for EVERY valid code `C`! -/
theorem scheme_m2_isGramPSD {d : Nat} (B : BasisOrbitFamily N d S.grp)
    (blk : LdltMatBlock G_orb) (hdim : blk.dim = d)
    (hA : ∀ (r : Fin G_orb) (i j : Fin blk.dim),
      blk.A r i j = S.m2Entry B r ⟨i.val, hdim ▸ i.isLt⟩ ⟨j.val, hdim ▸ j.isLt⟩)
    (C : List (Fin N)) (hnd : C.Nodup) (hval : S.IsValidCode C) :
    IsGramPSD (α := Int) blk (S.codeOrbP (codeInd C)) := by
  let x := codeInd C
  let V : Fin blk.dim → Fin N → Fin N → Int := fun i u g =>
    sumInt (fun y : Fin N => if B.inB ⟨i.val, hdim ▸ i.isLt⟩ y then x (S.grp.mul u (S.grp.conj g y)) else 0)
  apply double_gram_isGramPSD S.hN blk (S.codeOrbP x) (fun u _ => 6 * (1 - x u)) V
  · intro u _; dsimp only [x]; have := one_sub_codeInd_nonneg C u; omega
  · intro i j
    let ai : Fin d := ⟨i.val, hdim ▸ i.isLt⟩
    let aj : Fin d := ⟨j.val, hdim ▸ j.isLt⟩
    have hsplit :
        sumInt (fun r => S.codeOrbP x r * blk.A r i j) =
        sumInt (fun r => S.codeOrbP x r * S.m2PosEntry B r ai aj) -
        sumInt (fun r => S.codeOrbP x r * S.m1Entry B r ai aj) := by
      rw [← sumInt_sub]
      apply sumInt_congr; intro r
      rw [hA r i j]
      unfold m2Entry
      exact Int.mul_sub _ _ _
    rw [hsplit, S.scheme_m2_pos_identity B C hnd hval ai aj, S.scheme_m1_gram_identity B C hval ai aj]
    rw [← sumInt_sub]
    apply sumInt_congr; intro u
    rw [← sumInt_sub]
    apply sumInt_congr; intro g
    have hmul : 6 * (V i u g * V j u g) - 6 * x u * (V i u g * V j u g) =
                6 * (1 - x u) * (V i u g * V j u g) := by
      rw [Int.mul_sub 6 1 (x u), Int.mul_one, Int.sub_mul]
    exact hmul

-- ============================================================================
-- 7. Master Bridge Theorem C: Exact Linear Caps (`P(r) ≤ P(0)`) & Monotonicity
-- ============================================================================

/-- Exact orbit density cap: `P(r) ≤ P(0)` for EVERY orbit `r : Fin G_orb` and EVERY code `C`! -/
theorem scheme_p_le_p0 (C : List (Fin N)) (hnd : C.Nodup) (r : Fin G_orb) :
    S.codeOrbP (codeInd C) r ≤ S.codeOrbP (codeInd C) ⟨0, S.hG⟩ := by
  let x := codeInd C
  have hbound_tc : S.tripleCount x r ≤ (C.length : Int) * S.orbPairSize r := by
    unfold tripleCount
    have hu : ∀ u : Fin N,
        sumInt (fun v => sumInt (fun w =>
          x u * x v * x w * (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0))) ≤
        x u * S.orbPairSize r := by
      intro u
      rw [← S.orbPairSize_eq r, ← sumInt_mul_left]
      have hre :
          sumInt (fun v => sumInt (fun w =>
            x u * x v * x w * (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r then 1 else 0))) =
          sumInt (fun z1 => sumInt (fun z2 =>
            x u * (x (S.grp.mul u z1) * x (S.grp.mul u z2) * (if S.pairOrb z1 z2 == some r then 1 else 0)))) := by
        rw [← S.grp.sumInt_mul_left_bij u]
        apply sumInt_congr; intro z1
        rw [← S.grp.sumInt_mul_left_bij u]
        apply sumInt_congr; intro z2
        rw [← S.grp.mul_assoc, S.grp.mul_inv_left, S.grp.mul_e_left,
            ← S.grp.mul_assoc, S.grp.mul_inv_left, S.grp.mul_e_left, Int.mul_assoc (x u), Int.mul_assoc (x u)]
      rw [hre]
      apply sumInt_le; intro z1
      rw [← sumInt_mul_left]
      apply sumInt_le; intro z2
      apply int_mul_le_mul_left (codeInd_nonneg C u)
      have hx1 : 0 ≤ x (S.grp.mul u z1) := codeInd_nonneg C _
      have hx2 : 0 ≤ x (S.grp.mul u z2) := codeInd_nonneg C _
      have hle1 : x (S.grp.mul u z1) ≤ 1 := codeInd_le_one C _
      have hle2 : x (S.grp.mul u z2) ≤ 1 := codeInd_le_one C _
      have hprod : x (S.grp.mul u z1) * x (S.grp.mul u z2) ≤ 1 := by
        have := int_mul_le_mul_left hx1 hle2; omega
      have hind : 0 ≤ (if S.pairOrb z1 z2 == some r then (1 : Int) else 0) := by split <;> omega
      have hm := int_mul_le_mul_right hind hprod
      rw [Int.one_mul] at hm
      exact hm
    calc S.tripleCount x r
        ≤ sumInt (fun u => x u * S.orbPairSize r) := sumInt_le hu
      _ = (C.length : Int) * S.orbPairSize r := by
          rw [sumInt_mul_right, sumInt_codeInd_eq_length C hnd]
  have hp0 : S.codeOrbP x ⟨0, S.hG⟩ = 6 * (N : Int) * (C.length : Int) := by
    have hcs1 : S.clsSize ⟨0, S.hG⟩ = 1 := by
      rw [← S.clsSize_eq ⟨0, S.hG⟩]
      have hpt : ∀ z : Fin N, (if S.classOrb z == some ⟨0, S.hG⟩ then (1 : Int) else 0) =
                              if z = S.grp.e then 1 else 0 := by
        intro z
        by_cases hze : z = S.grp.e
        · subst hze; simp [S.classOrb_e]
        · have hne : S.classOrb z ≠ some ⟨0, S.hG⟩ := fun h => hze ((S.classOrb_eq_zero_iff z).mp h)
          have hbf : (S.classOrb z == some ⟨0, S.hG⟩) = false := beq_false_of_ne hne
          simp [hze, hbf]
      rw [sumInt_congr hpt, sumInt_indicator S.grp.e 1]
    have h1 := S.clsSize_mul_codeOrbP C hnd ⟨0, S.hG⟩ (by omega)
    rw [hcs1, Int.one_mul, S.pairCount_zero C hnd] at h1
    exact h1
  change S.codeOrbP x r ≤ S.codeOrbP x ⟨0, S.hG⟩
  rw [hp0]
  unfold codeOrbP
  have hm := int_mul_le_mul_left (S.orbWeight_nonneg r) hbound_tc
  have hrhs : S.orbWeight r * ((C.length : Int) * S.orbPairSize r) = 6 * (N : Int) * (C.length : Int) := by
    rw [Int.mul_left_comm (S.orbWeight r) (C.length : Int), Int.mul_comm (S.orbWeight r) (S.orbPairSize r),
        S.orbWeight_mul r, Int.mul_comm]
  rw [hrhs] at hm
  exact hm

/-- Number of edges (out of 3) of a triangle `(e, z1, z2)` lying in conjugacy class `r2`. -/
def edgeHits (r2 : Fin G_orb) (z1 z2 : Fin N) : Int :=
  (if S.classOrb z1 == some r2 then 1 else 0) +
  (if S.classOrb z2 == some r2 then 1 else 0) +
  (if S.classOrb (S.grp.mul (S.grp.inv z1) z2) == some r2 then 1 else 0)

/-- Exact 3-point-to-2-point monotonicity:
    Whenever a 3-point orbit `r3` has at least one triangle edge in 2-point class `r2`
    (`0 < edgeHits r2 (orbRep r3).1 (orbRep r3).2` and `classOrb` is inverse-invariant),
    `P(r3) ≤ P(r2)` for EVERY code `C`! -/
theorem scheme_mono_le (C : List (Fin N)) (hnd : C.Nodup)
    (r2 r3 : Fin G_orb)
    (hcls_inv : ∀ z : Fin N, S.classOrb (S.grp.inv z) = S.classOrb z)
    (hcls2 : 0 < S.clsSize r2)
    (hhits : 0 < S.edgeHits r2 (S.orbRep r3).1 (S.orbRep r3).2) :
    S.codeOrbP (codeInd C) r3 ≤ S.codeOrbP (codeInd C) r2 := by
  let x := codeInd C
  let m : Int := S.edgeHits r2 (S.orbRep r3).1 (S.orbRep r3).2
  -- edgeHits is conjugation-invariant and S_3-invariant!
  have heh_conj : ∀ g z1 z2, S.edgeHits r2 (S.grp.conj g z1) (S.grp.conj g z2) = S.edgeHits r2 z1 z2 := by
    intro g z1 z2; unfold edgeHits
    rw [← S.grp.conj_inv g z1, ← S.grp.conj_mul g, S.classOrb_conj, S.classOrb_conj, S.classOrb_conj]
  have heh_s3 : ∀ (s : Fin 6) z1 z2,
      S.edgeHits r2 (S.grp.s3Act s z1 z2).1 (S.grp.s3Act s z1 z2).2 = S.edgeHits r2 z1 z2 := by
    intro s z1 z2; unfold edgeHits
    have hinv_diff : ∀ p q : Fin N,
        S.grp.inv (S.grp.mul (S.grp.inv p) q) = S.grp.mul (S.grp.inv q) p := by
      intro p q; rw [S.grp.inv_mul, S.grp.inv_inv]
    have hmul_inv : ∀ p q : Fin N,
        S.grp.mul (S.grp.inv (S.grp.mul (S.grp.inv p) q)) (S.grp.inv p) = S.grp.inv q := by
      intro p q; rw [S.grp.inv_mul, S.grp.inv_inv, S.grp.mul_assoc, S.grp.mul_inv_right, S.grp.mul_e_right]
    rcases s with ⟨sv, hs⟩
    match sv, hs with
    | 0, _ => rfl
    | 1, _ =>
      simp only [FinGroup.s3Act]
      have h3 : S.classOrb (S.grp.mul (S.grp.inv z2) z1) = S.classOrb (S.grp.mul (S.grp.inv z1) z2) := by
        rw [← hinv_diff z1 z2, hcls_inv]
      rw [h3]; omega
    | 2, _ =>
      simp only [FinGroup.s3Act]
      rw [S.grp.inv_inv, ← S.grp.mul_assoc, S.grp.mul_inv_right, S.grp.mul_e_left, hcls_inv z1]; omega
    | 3, _ =>
      simp only [FinGroup.s3Act]
      rw [hmul_inv, hcls_inv z1, hcls_inv z2]; omega
    | 4, _ =>
      simp only [FinGroup.s3Act]
      rw [S.grp.inv_inv, ← S.grp.mul_assoc, S.grp.mul_inv_right, S.grp.mul_e_left, hcls_inv z2]
      have h3 : S.classOrb (S.grp.mul (S.grp.inv z2) z1) = S.classOrb (S.grp.mul (S.grp.inv z1) z2) := by
        rw [← hinv_diff z1 z2, hcls_inv]
      rw [h3]; omega
    | 5, _ =>
      simp only [FinGroup.s3Act]
      rw [hmul_inv, hcls_inv z1, hcls_inv z2]
      have h3 : S.classOrb (S.grp.mul (S.grp.inv z2) z1) = S.classOrb (S.grp.mul (S.grp.inv z1) z2) := by
        rw [← hinv_diff z1 z2, hcls_inv]
      rw [h3]; omega
  have heh_const : ∀ z1 z2, S.pairOrb z1 z2 = some r3 → S.edgeHits r2 z1 z2 = m := by
    intro z1 z2 hpo
    rcases S.orb_transitive r3 z1 z2 hpo with ⟨g, s, hgs⟩
    have h1 := congrArg Prod.fst hgs
    have h2 := congrArg Prod.snd hgs
    dsimp at h1 h2
    dsimp only [m]; rw [← h1, ← h2, heh_conj g, heh_s3 s]
  -- Fiber size F = #{z2 : pairOrb (clsRep r2) z2 = r3} is constant across all z1 ∈ cl(r2)!
  let F : Int := sumInt (fun z2 : Fin N => if S.pairOrb (S.clsRep r2) z2 == some r3 then 1 else 0)
  have hfiber_const : ∀ z1 : Fin N, S.classOrb z1 = some r2 →
      sumInt (fun z2 : Fin N => if S.pairOrb z1 z2 == some r3 then 1 else 0) = F := by
    intro z1 hc
    rcases S.classOrb_transitive r2 z1 hc with ⟨g, hg⟩
    dsimp only [F]
    rw [← hg, ← S.grp.sumInt_conj_bij g (fun z2 => if S.pairOrb (S.grp.conj g z1) z2 == some r3 then 1 else 0)]
    apply sumInt_congr; intro z2
    rw [S.pairOrb_conj g z1 z2]
  -- Identity 1: `m * orbPairSize r3 = 3 * clsSize r2 * F`!
  have hpair_edge_eq :
      m * S.orbPairSize r3 = 3 * (S.clsSize r2 * F) := by
    -- Sum `edgeHits r2 z1 z2 * 1[pairOrb z1 z2 = r3]` over all `(z1, z2)`!
    have hL :
        sumInt (fun z1 => sumInt (fun z2 =>
          (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * S.edgeHits r2 z1 z2)) =
        m * S.orbPairSize r3 := by
      have hpt : ∀ z1 z2,
          (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * S.edgeHits r2 z1 z2 =
          (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * m := by
        intro z1 z2
        by_cases hp : S.pairOrb z1 z2 = some r3
        · simp [hp, heh_const z1 z2 hp]
        · have hbf : (S.pairOrb z1 z2 == some r3) = false := beq_false_of_ne hp
          simp [hbf]
      rw [sumInt_congr (fun z1 => sumInt_congr (fun z2 => hpt z1 z2))]
      rw [sumInt_congr (fun z1 => sumInt_mul_right _ _), sumInt_mul_right, S.orbPairSize_eq r3, Int.mul_comm]
    -- Each of the 3 edge terms sums to `clsSize r2 * F` by `sumInt_pair_s3`!
    let E1 : Fin N → Fin N → Int := fun z1 z2 =>
      (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * (if S.classOrb z1 == some r2 then 1 else 0)
    have hE1 : sumInt (fun z1 => sumInt (fun z2 => E1 z1 z2)) = S.clsSize r2 * F := by
      rw [← S.clsSize_eq r2, ← sumInt_mul_right]
      apply sumInt_congr; intro z1
      dsimp only [E1]
      rw [sumInt_mul_right]
      by_cases hc : S.classOrb z1 = some r2
      · rw [hfiber_const z1 hc, hc]
        simp [Int.mul_one, Int.one_mul]
      · have hbf : (S.classOrb z1 == some r2) = false := beq_false_of_ne hc
        simp [hbf]
    have hE2 : sumInt (fun z1 => sumInt (fun z2 =>
        (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * (if S.classOrb z2 == some r2 then 1 else 0))) =
        S.clsSize r2 * F := by
      rw [← hE1]
      have hc : ∀ z1 z2,
          (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * (if S.classOrb z2 == some r2 then 1 else 0) =
          E1 (S.grp.s3Act ⟨1, by omega⟩ z1 z2).1 (S.grp.s3Act ⟨1, by omega⟩ z1 z2).2 := by
        intro z1 z2; dsimp only [E1]; simp only [FinGroup.s3Act]
        have hs1 := S.pairOrb_s3 ⟨1, by omega⟩ z1 z2
        simp only [FinGroup.s3Act] at hs1; rw [hs1]
      rw [sumInt_congr (fun z1 => sumInt_congr (fun z2 => hc z1 z2))]
      exact S.grp.sumInt_pair_s3 ⟨1, by omega⟩ E1
    have hE3 : sumInt (fun z1 => sumInt (fun z2 =>
        (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) *
        (if S.classOrb (S.grp.mul (S.grp.inv z1) z2) == some r2 then 1 else 0))) =
        S.clsSize r2 * F := by
      rw [← hE1]
      have hc : ∀ z1 z2,
          (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) *
          (if S.classOrb (S.grp.mul (S.grp.inv z1) z2) == some r2 then 1 else 0) =
          E1 (S.grp.s3Act ⟨3, by omega⟩ z1 z2).1 (S.grp.s3Act ⟨3, by omega⟩ z1 z2).2 := by
        intro z1 z2; dsimp only [E1]; simp only [FinGroup.s3Act]
        have hs3 := S.pairOrb_s3 ⟨3, by omega⟩ z1 z2
        simp only [FinGroup.s3Act] at hs3; rw [hs3]
      rw [sumInt_congr (fun z1 => sumInt_congr (fun z2 => hc z1 z2))]
      exact S.grp.sumInt_pair_s3 ⟨3, by omega⟩ E1
    rw [← hL]
    have hspl :
        sumInt (fun z1 => sumInt (fun z2 =>
          (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * S.edgeHits r2 z1 z2)) =
        sumInt (fun z1 => sumInt (fun z2 => E1 z1 z2)) +
        sumInt (fun z1 => sumInt (fun z2 =>
          (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * (if S.classOrb z2 == some r2 then 1 else 0))) +
        sumInt (fun z1 => sumInt (fun z2 =>
          (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) *
          (if S.classOrb (S.grp.mul (S.grp.inv z1) z2) == some r2 then 1 else 0))) := by
      rw [← sumInt_add, ← sumInt_add]
      apply sumInt_congr; intro z1
      rw [← sumInt_add, ← sumInt_add]
      apply sumInt_congr; intro z2
      unfold edgeHits; dsimp only [E1]; rw [Int.mul_add, Int.mul_add]
    rw [hspl, hE1, hE2, hE3]; omega
  -- Identity 2: `m * tripleCount x r3 ≤ 3 * F * pairCount x r2`!
  have htriple_edge_le :
      m * S.tripleCount x r3 ≤ 3 * (S.pairCount x r2 * F) := by
    let T1 : Fin N → Fin N → Fin N → Int := fun u v w =>
      x u * x v * x w *
      (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r3 then 1 else 0) *
      (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r2 then 1 else 0)
    have hT1_le : sumInt (fun u => sumInt (fun v => sumInt (fun w => T1 u v w))) ≤ S.pairCount x r2 * F := by
      unfold pairCount
      rw [← sumInt_mul_right]
      apply sumInt_le; intro u
      rw [← sumInt_mul_right]
      apply sumInt_le; intro v
      by_cases hc : S.classOrb (S.grp.mul (S.grp.inv u) v) = some r2
      · simp only [hc, beq_self_eq_true, ↓reduceIte, Int.mul_one]
        rw [← hfiber_const (S.grp.mul (S.grp.inv u) v) hc, ← sumInt_mul_left]
        rw [← S.grp.sumInt_mul_left_bij u (fun w => T1 u v w)]
        apply sumInt_le; intro z2
        dsimp only [T1]
        rw [← S.grp.mul_assoc, S.grp.mul_inv_left, S.grp.mul_e_left, hc]
        simp only [beq_self_eq_true, ↓reduceIte, Int.mul_one]
        rw [Int.mul_assoc (x u * x v)]
        apply int_mul_le_mul_left (int_mul_nonneg (codeInd_nonneg C u) (codeInd_nonneg C v))
        have hx2 := codeInd_le_one C (S.grp.mul u z2)
        have hind : 0 ≤ (if S.pairOrb (S.grp.mul (S.grp.inv u) v) z2 == some r3 then (1 : Int) else 0) := by
          split <;> omega
        have hm := int_mul_le_mul_right hind hx2
        rw [Int.one_mul] at hm; exact hm
      · have hbf : (S.classOrb (S.grp.mul (S.grp.inv u) v) == some r2) = false := beq_false_of_ne hc
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_mul]
        have h0 : ∀ w, T1 u v w = 0 := by intro w; dsimp only [T1]; simp [hbf]
        rw [sumInt_congr h0, sumInt_zero]; omega
    -- Show `m * tripleCount x r3 = 3 * sum T1`!
    have h6m :
        6 * (m * S.tripleCount x r3) =
        6 * (3 * sumInt (fun u => sumInt (fun v => sumInt (fun w => T1 u v w)))) := by
      -- Multiply `sum_{u,v,w} T1 u v w` by 6 via `sumInt_triple_s3`!
      let G1 : Fin N → Fin N → Int := fun z1 z2 =>
        (if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * (if S.classOrb z1 == some r2 then 1 else 0)
      have hT1_G1 :
          sumInt (fun u => sumInt (fun v => sumInt (fun w => T1 u v w))) =
          sumInt (fun u => sumInt (fun v => sumInt (fun w =>
            x u * x v * x w * G1 (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w)))) := by
        apply sumInt_congr; intro u; apply sumInt_congr; intro v; apply sumInt_congr; intro w
        dsimp only [T1, G1]; exact Int.mul_assoc _ _ _
      have hG1_s3 : ∀ z1 z2 : Fin N,
          sumInt (fun s : Fin 6 => G1 (S.grp.s3Act s z1 z2).1 (S.grp.s3Act s z1 z2).2) =
          2 * ((if S.pairOrb z1 z2 == some r3 then (1 : Int) else 0) * S.edgeHits r2 z1 z2) := by
        intro z1 z2
        have hinv_diff : S.classOrb (S.grp.mul (S.grp.inv z2) z1) = S.classOrb (S.grp.mul (S.grp.inv z1) z2) := by
          have : S.grp.mul (S.grp.inv z2) z1 = S.grp.inv (S.grp.mul (S.grp.inv z1) z2) := by
            rw [S.grp.inv_mul, S.grp.inv_inv]
          rw [this, hcls_inv]
        have hs1 := S.pairOrb_s3 ⟨1, by omega⟩ z1 z2
        have hs2 := S.pairOrb_s3 ⟨2, by omega⟩ z1 z2
        have hs3 := S.pairOrb_s3 ⟨3, by omega⟩ z1 z2
        have hs4 := S.pairOrb_s3 ⟨4, by omega⟩ z1 z2
        have hs5 := S.pairOrb_s3 ⟨5, by omega⟩ z1 z2
        simp only [FinGroup.s3Act] at hs1 hs2 hs3 hs4 hs5
        simp only [sumInt, G1, FinGroup.s3Act, Fin.val_castSucc, Fin.val_last,
                   hs1, hs2, hs3, hs4, hs5, hcls_inv, hinv_diff, edgeHits, Int.mul_add]
        omega
      have hRHS6 :
          6 * sumInt (fun u => sumInt (fun v => sumInt (fun w => T1 u v w))) =
          2 * (m * S.tripleCount x r3) := by
        rw [hT1_G1, S.grp.sumInt_triple_s3 x G1]
        have hpt : ∀ u v w : Fin N,
            x u * x v * x w * sumInt (fun s : Fin 6 => G1 (S.grp.s3Act s (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w)).1
                                                           (S.grp.s3Act s (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w)).2) =
            (2 * m) * (x u * x v * x w * (if S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r3 then 1 else 0)) := by
          intro u v w
          rw [hG1_s3]
          by_cases hp : S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) = some r3
          · simp only [hp, beq_self_eq_true, ↓reduceIte, Int.one_mul, Int.mul_one, heh_const _ _ hp]
            rw [Int.mul_comm (x u * x v * x w) (2 * m)]
          · have hbf : (S.pairOrb (S.grp.mul (S.grp.inv u) v) (S.grp.mul (S.grp.inv u) w) == some r3) = false :=
              beq_false_of_ne hp
            simp [hbf]
        rw [sumInt_congr (fun u => sumInt_congr (fun v => sumInt_congr (fun w => hpt u v w)))]
        rw [sumInt_congr (fun u => sumInt_congr (fun v => sumInt_mul_left _ _)),
            sumInt_congr (fun u => sumInt_mul_left _ _), sumInt_mul_left, Int.mul_assoc]
        rfl
      omega
    omega
  -- Combine Identity 1 and Identity 2 to cancel positive factors `m * clsSize r2 * orbPairSize r3`!
  have hP2 := S.clsSize_mul_codeOrbP C hnd r2 hcls2
  have hP3 : S.orbPairSize r3 * S.codeOrbP x r3 = 6 * (N : Int) * S.tripleCount x r3 := by
    unfold codeOrbP
    rw [← Int.mul_assoc, S.orbWeight_mul r3]
  have hpos_m : 0 < m := hhits
  have hpos_c2 : 0 < S.clsSize r2 := hcls2
  have hpos_o3 : 0 < S.orbPairSize r3 := S.orbPairSize_pos r3
  have hpos_N : (0 : Int) < 6 * (N : Int) := by have := S.hN; omega
  have hchain :
      (m * S.clsSize r2 * S.orbPairSize r3) * S.codeOrbP x r3 ≤
      (m * S.clsSize r2 * S.orbPairSize r3) * S.codeOrbP x r2 := by
    have hL : (m * S.clsSize r2 * S.orbPairSize r3) * S.codeOrbP x r3 =
              (6 * (N : Int) * S.clsSize r2) * (m * S.tripleCount x r3) := by
      calc (m * S.clsSize r2 * S.orbPairSize r3) * S.codeOrbP x r3
          = (m * S.clsSize r2) * (S.orbPairSize r3 * S.codeOrbP x r3) := by rw [Int.mul_assoc]
        _ = (m * S.clsSize r2) * (6 * (N : Int) * S.tripleCount x r3) := by rw [hP3]
        _ = (6 * (N : Int) * S.clsSize r2) * (m * S.tripleCount x r3) := by
              rw [Int.mul_left_comm (m * S.clsSize r2) (6 * (N : Int)),
                  Int.mul_assoc (6 * (N : Int)),
                  Int.mul_comm m (S.clsSize r2),
                  Int.mul_assoc (S.clsSize r2),
                  ← Int.mul_assoc (6 * (N : Int))]
    have hR : (m * S.clsSize r2 * S.orbPairSize r3) * S.codeOrbP x r2 =
              (6 * (N : Int) * S.clsSize r2) * (3 * (S.pairCount x r2 * F)) := by
      calc (m * S.clsSize r2 * S.orbPairSize r3) * S.codeOrbP x r2
          = (m * S.orbPairSize r3) * (S.clsSize r2 * S.codeOrbP x r2) := by
              rw [Int.mul_right_comm m (S.clsSize r2), Int.mul_assoc]
        _ = (3 * (S.clsSize r2 * F)) * (6 * (N : Int) * S.pairCount x r2) := by rw [hpair_edge_eq, hP2]
        _ = (6 * (N : Int) * S.clsSize r2) * (3 * (S.pairCount x r2 * F)) := by
              rw [Int.mul_comm (3 * (S.clsSize r2 * F)),
                  Int.mul_assoc (6 * (N : Int)) (S.pairCount x r2),
                  Int.mul_left_comm (S.pairCount x r2) 3,
                  Int.mul_left_comm (S.pairCount x r2) (S.clsSize r2),
                  Int.mul_left_comm 3 (S.clsSize r2),
                  ← Int.mul_assoc (6 * (N : Int)) (S.clsSize r2)]
    rw [hL, hR]
    exact int_mul_le_mul_left (int_mul_nonneg (by omega) (by omega)) htriple_edge_le
  have hK_pos : 0 < m * S.clsSize r2 * S.orbPairSize r3 :=
    Int.mul_pos (Int.mul_pos hpos_m hpos_c2) hpos_o3
  have hdiff : 0 ≤ (m * S.clsSize r2 * S.orbPairSize r3) * (S.codeOrbP x r2 - S.codeOrbP x r3) := by
    rw [Int.mul_sub]; omega
  by_cases hle : S.codeOrbP x r3 ≤ S.codeOrbP x r2
  · exact hle
  · have hneg : S.codeOrbP x r2 - S.codeOrbP x r3 < 0 := by omega
    have hmul_neg : (m * S.clsSize r2 * S.orbPairSize r3) * (S.codeOrbP x r2 - S.codeOrbP x r3) < 0 := by
      have hp : 0 < (m * S.clsSize r2 * S.orbPairSize r3) * (S.codeOrbP x r3 - S.codeOrbP x r2) :=
        Int.mul_pos hK_pos (by omega)
      rw [Int.mul_sub] at hp; rw [Int.mul_sub] at hdiff; omega
    omega

-- ============================================================================
-- 8. Master Bridge Theorem D: End-to-End Combinatorial Code Size Bound `|C| ≤ M`
-- ============================================================================

/-- UNIVERSAL END-TO-END CODE UPPER BOUND THEOREM:
    Given ANY homogeneous SDP dual certificate (`certObj`, `certBlocks`) proved by
    `CoreKernel.sdp_gram_upper_bound` (`∑_r P(r) * certObj(r) ≤ 0`), where:
      - `certObj 0 = obj_scale - B_num`
      - `certObj r = clsSize r * obj_scale` for all `r ≠ 0`
      - `0 < obj_scale` and `B_num < (M + 1) * obj_scale`
    and `IsGramPSD` holds for every block on `codeOrbP (codeInd C)`,
    EVERY duplicate-free valid code `C : List (Fin N)` satisfies `C.length ≤ M`! -/
theorem scheme_code_length_bound
    (obj_scale B_num : Int) (M : Nat)
    (certObj : Fin G_orb → Int)
    (hscale_pos : 0 < obj_scale)
    (hB_lt : B_num < ((M + 1 : Nat) : Int) * obj_scale)
    (hobj0 : certObj ⟨0, S.hG⟩ = obj_scale - B_num)
    (hobj_rest : ∀ r : Fin G_orb, r.val ≠ 0 → certObj r = S.clsSize r * obj_scale)
    (C : List (Fin N)) (hnd : C.Nodup) (hval : S.IsValidCode C)
    (hbound : sumInt (fun r : Fin G_orb => S.codeOrbP (codeInd C) r * certObj r) ≤ 0) :
    C.length ≤ M := by
  by_cases hlen0 : C.length = 0
  · omega
  · have hlen_pos : (0 : Int) < (C.length : Int) := by omega
    let x := codeInd C
    -- Compute `sumInt (fun r => codeOrbP x r * certObj r)` explicitly!
    have hterm : ∀ r : Fin G_orb,
        S.codeOrbP x r * certObj r =
        (6 * (N : Int) * obj_scale) * S.pairCount x r -
        (if r = ⟨0, S.hG⟩ then 6 * (N : Int) * B_num * (C.length : Int) else 0) := by
      intro r
      by_cases hr0 : r.val = 0
      · have hreq : r = ⟨0, S.hG⟩ := Fin.ext hr0
        subst hreq
        have hcs1 : S.clsSize ⟨0, S.hG⟩ = 1 := by
          rw [← S.clsSize_eq ⟨0, S.hG⟩]
          have hpt : ∀ z : Fin N, (if S.classOrb z == some ⟨0, S.hG⟩ then (1 : Int) else 0) =
                                  if z = S.grp.e then 1 else 0 := by
            intro z
            by_cases hze : z = S.grp.e
            · subst hze; simp [S.classOrb_e]
            · have hne : S.classOrb z ≠ some ⟨0, S.hG⟩ := fun h => hze ((S.classOrb_eq_zero_iff z).mp h)
              have hbf : (S.classOrb z == some ⟨0, S.hG⟩) = false := beq_false_of_ne hne
              simp [hze, hbf]
          rw [sumInt_congr hpt, sumInt_indicator S.grp.e 1]
        have hp0 := S.clsSize_mul_codeOrbP C hnd ⟨0, S.hG⟩ (by omega)
        rw [hcs1, Int.one_mul, S.pairCount_zero C hnd] at hp0
        dsimp only [x]
        simp only [↓reduceIte, hobj0, hp0, S.pairCount_zero C hnd]
        rw [Int.mul_sub]
        have ha : 6 * (N : Int) * (C.length : Int) * obj_scale = 6 * (N : Int) * obj_scale * (C.length : Int) := by
          rw [Int.mul_right_comm (6 * (N : Int)) (C.length : Int) obj_scale]
        have hb : 6 * (N : Int) * (C.length : Int) * B_num = 6 * (N : Int) * B_num * (C.length : Int) := by
          rw [Int.mul_right_comm (6 * (N : Int)) (C.length : Int) B_num]
        rw [ha, hb]
      · have hne : r ≠ ⟨0, S.hG⟩ := fun h => hr0 (congrArg Fin.val h)
        simp only [hne, ↓reduceIte, Int.sub_zero, hobj_rest r hr0]
        by_cases hcs : 0 < S.clsSize r
        · have hpr := S.clsSize_mul_codeOrbP C hnd r hcs
          dsimp only [x]
          calc S.codeOrbP (codeInd C) r * (S.clsSize r * obj_scale)
              = (S.clsSize r * S.codeOrbP (codeInd C) r) * obj_scale := by
                  rw [← Int.mul_assoc, Int.mul_comm (S.codeOrbP (codeInd C) r) (S.clsSize r)]
            _ = (6 * (N : Int) * S.pairCount (codeInd C) r) * obj_scale := by rw [hpr]
            _ = (6 * (N : Int) * obj_scale) * S.pairCount (codeInd C) r := by
                  rw [Int.mul_right_comm (6 * (N : Int)) (S.pairCount (codeInd C) r) obj_scale]
        · have hcs_nn : 0 ≤ S.clsSize r := by
            rw [← S.clsSize_eq r]; apply sumInt_nonneg; intro z; split <;> omega
          have hcs0 : S.clsSize r = 0 := by omega
          have hno_cls : ∀ z : Fin N, S.classOrb z ≠ some r := by
            intro z hcz
            have hge : 1 ≤ S.clsSize r := by
              rw [← S.clsSize_eq r]
              have hle : sumInt (fun z' : Fin N => if z' = z then (1 : Int) else 0) ≤
                         sumInt (fun z' : Fin N => if S.classOrb z' == some r then (1 : Int) else 0) := by
                apply sumInt_le; intro z'
                by_cases hzz : z' = z
                · subst hzz; simp [hcz]
                · simp only [hzz, ↓reduceIte]; split <;> omega
              rw [sumInt_indicator z 1] at hle; exact hle
            omega
          have hpc0 : S.pairCount x r = 0 := by
            unfold pairCount
            have h0 : ∀ u v : Fin N,
                x u * x v * (if S.classOrb (S.grp.mul (S.grp.inv u) v) == some r then (1 : Int) else 0) = 0 := by
              intro u v
              have hbf : (S.classOrb (S.grp.mul (S.grp.inv u) v) == some r) = false :=
                beq_false_of_ne (hno_cls _)
              simp [hbf]
            rw [sumInt_congr (fun u => (sumInt_congr (fun v => h0 u v)).trans sumInt_zero), sumInt_zero]
          rw [hcs0, hpc0]; simp
    rw [sumInt_congr hterm, sumInt_sub, sumInt_mul_left, S.sumInt_pairCount_eq_sq C hnd hval,
        sumInt_indicator ⟨0, S.hG⟩] at hbound
    -- Now: `6 * N * obj_scale * |C|^2 ≤ 6 * N * B_num * |C|`
    have hfactor :
        (6 * (N : Int) * (C.length : Int)) * ((C.length : Int) * obj_scale) ≤
        (6 * (N : Int) * (C.length : Int)) * B_num := by
      have hL : (6 * (N : Int) * (C.length : Int)) * ((C.length : Int) * obj_scale) =
                (6 * (N : Int) * obj_scale) * ((C.length : Int) * (C.length : Int)) := by
        rw [Int.mul_assoc (6 * (N : Int)) (C.length : Int),
            Int.mul_left_comm (C.length : Int) (C.length : Int) obj_scale,
            ← Int.mul_assoc (C.length : Int),
            Int.mul_comm ((C.length : Int) * (C.length : Int)) obj_scale,
            ← Int.mul_assoc (6 * (N : Int))]
      have hR : (6 * (N : Int) * (C.length : Int)) * B_num =
                6 * (N : Int) * B_num * (C.length : Int) := by
        rw [Int.mul_right_comm (6 * (N : Int)) (C.length : Int) B_num]
      rw [hL, hR]; omega
    have hpos_pre : 0 < 6 * (N : Int) * (C.length : Int) :=
      Int.mul_pos (by have := S.hN; omega) hlen_pos
    have hcancel : (C.length : Int) * obj_scale ≤ B_num := by
      by_cases hle : (C.length : Int) * obj_scale ≤ B_num
      · exact hle
      · have hgt : 0 < (6 * (N : Int) * (C.length : Int)) * ((C.length : Int) * obj_scale - B_num) :=
          Int.mul_pos hpos_pre (by omega)
        rw [Int.mul_sub] at hgt; omega
    -- Since `|C| * obj_scale ≤ B_num < (M + 1) * obj_scale` and `obj_scale > 0`, `|C| ≤ M`!
    by_cases hcm : C.length ≤ M
    · exact hcm
    · have hge : ((M + 1 : Nat) : Int) ≤ (C.length : Int) := by omega
      have hmul := int_mul_le_mul_right (by omega : 0 ≤ obj_scale) hge
      omega

end GroupOrbitScheme

end GodelAscension.FiniteGroupCodeBridge
