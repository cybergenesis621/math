/-
  GodelAscension.TuranK43Kernel — Pure Lean 4 Init Formal Theory of Turán's 1941 Tetrahedron Problem
  ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms.

  Provides:
    1. Exact Combinatorial 3-Uniform Hypergraphs (`Hyper3 n`), `IsK43Free`, decidable `isK43FreeB`,
       unordered `edgeCount` & ordered `orderedEdgeCount` with `orderedEdgeCount_eq_six_mul_edgeCount`,
       and negative-control complete $K_4^{(3)}$ refutation (`completeK43_not_isK43Free`).
    2. THEOREM 1A — Turán's 1941 Lower Bound Construction (`turan3Graph m : Hyper3 (3 * m)`):
       - `turan3Graph_isK43Free`          : ∀ m, IsK43Free (turan3Graph m)
       - `turan3Graph_edgeCount`          : ∀ m, edgeCount (turan3Graph m) = m^3 + 3 * (m * (m - 1) / 2) * m
       - `turan3Graph_density_strict_5over9` & `turan3Graph_density_ge_5over9`:
           ∀ m ≥ 1, 9 * (6 * edgeCount (turan3Graph m)) ≥ 5 * (3 * m * (3 * m - 1) * (3 * m - 2))
       Proving Turán's 1941 lower bound π(K_4^(3)) ≥ 5/9 end-to-end for ALL m ≥ 1 in pure Lean 4 Init!
    3. THEOREM 1B — Finite 3-Graph Induced-Subgraph Averaging & Cauchy-Schwarz Flag-Algebra Bridge:
       - Exact falling-factorial enumeration `injLists n k`, `extLists n k θ`, and bijection invariance.
       - `finite_ordered_double_counting`, `finite_edgeCount_double_counting`, `finite_edgeDensity_averaging`:
           global edge density of ANY finite 3-graph H on n ≥ N vertices equals the exact weighted
           average of induced N-vertex subgraph densities.
       - `finite_flag_cs_nonneg` & `finite_flag_ldlt_trace_nonneg`:
           exact finite Flag Cauchy-Schwarz positivity (∑_σ (∑_F v_F * count_F(σ))^2 ≥ 0) and
           exact PSD matrix trace nonnegativity for any LDL^T block (D_r ≥ 0).
       - `flagGramDisj_eq_injLists`, `flagGramOverlap_bound`, `ovCount_le_explicit`, `ovCount_O_inv_n`:
           exact decomposition `G_full = G_disj + G_ov` with explicit `O(1/n)` overlap error bound!
       - `finite_sdp_gram_upper_bound_with_err` & `finite_hyper3_flag_upper_bound`:
           closes the exact finite combinatorial bridge from `CoreKernel.LdltMatBlock` certificates
           directly to `edgeDensity H ≤ B + O(1/n)` on EVERY finite K_4^(3)-free 3-graph H!
    4. Shared O(nnz) Sparse Symmetric Matrix & Range-Check Kernel Utilities for modular SDP proofs.
-/
import GodelAscension.CoreKernel

namespace GodelAscension.TuranK43Kernel

open GodelAscension.CoreKernel

-- ============================================================================
-- 1. Pure Init Finite Sums (Nat & List), Bijection Invariance & Falling Factorials
-- ============================================================================

def sumNat : ∀ {k : Nat}, (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumNat (fun i => f i.castSucc) + f (Fin.last _)

theorem sumNat_zero {k : Nat} : sumNat (k := k) (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih, Nat.add_zero]

theorem sumNat_congr {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i = g i) :
    sumNat f = sumNat g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem sumNat_add {k : Nat} (f g : Fin k → Nat) :
    sumNat (fun i => f i + g i) = sumNat f + sumNat g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, ih]
    omega

theorem sumNat_mul_left {k : Nat} (c : Nat) (f : Fin k → Nat) :
    sumNat (fun i => c * f i) = c * sumNat f := by
  induction k with
  | zero => simp only [sumNat, Nat.mul_zero]
  | succ m ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right {k : Nat} (f : Fin k → Nat) (c : Nat) :
    sumNat (fun i => f i * c) = sumNat f * c := by
  induction k with
  | zero => simp only [sumNat, Nat.zero_mul]
  | succ m ih => simp only [sumNat, ih, Nat.add_mul]

theorem sumNat_const {k : Nat} (c : Nat) :
    sumNat (k := k) (fun _ => c) = k * c := by
  induction k with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_swap {m n : Nat} (M : Fin m → Fin n → Nat) :
    sumNat (fun j => sumNat (fun i => M j i)) = sumNat (fun i => sumNat (fun j => M j i)) := by
  induction m with
  | zero => simp only [sumNat, sumNat_zero]
  | succ k ih =>
    simp only [sumNat, ih]
    rw [← sumNat_add]

theorem sumNat_cast_int {k : Nat} (f : Fin k → Nat) :
    ((sumNat f : Nat) : Int) = sumInt (fun i => (f i : Int)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, sumInt, Int.natCast_add, ih]

theorem sumNat_delta {k : Nat} (a : Fin k) :
    sumNat (fun b : Fin k => if a = b then 1 else 0) = 1 := by
  have haux : ∀ (m : Nat) (hm : m ≤ k),
      sumNat (k := m) (fun b : Fin m => if a.val = b.val then 1 else 0) =
      if a.val < m then 1 else 0 := by
    intro m hm
    induction m with
    | zero => simp [sumNat]
    | succ r ih =>
      simp only [sumNat, Fin.val_castSucc, Fin.val_last, ih (by omega)]
      by_cases hlt : a.val < r
      · have hne : a.val ≠ r := by omega
        have hlt1 : a.val < r + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : a.val = r
        · have hlt1 : a.val < r + 1 := by omega
          simp [hlt, heq, hlt1]
        · have hge1 : ¬ a.val < r + 1 := by omega
          simp [hlt, heq, hge1]
  have h := haux k (Nat.le_refl k)
  simp only [a.isLt, ↓reduceIte] at h
  have hc : sumNat (fun b : Fin k => if a = b then 1 else 0) =
            sumNat (fun b : Fin k => if a.val = b.val then 1 else 0) := by
    apply sumNat_congr; intro b
    by_cases hab : a = b
    · subst hab; simp
    · have hv : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
      simp [hab, hv]
  rw [hc, h]

-- List-based sums (exact, constructive, zero Fin-cast friction)
def sumListNat {α : Type u} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumListNat xs f

def sumListInt {α : Type u} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumListInt xs f

theorem sumListNat_congr {α : Type u} {L : List α} {f g : α → Nat}
    (h : ∀ x ∈ L, f x = g x) : sumListNat L f = sumListNat L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListNat, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumListNat_append {α : Type u} (L1 L2 : List α) (f : α → Nat) :
    sumListNat (L1 ++ L2) f = sumListNat L1 f + sumListNat L2 f := by
  induction L1 with
  | nil => simp [sumListNat]
  | cons x xs ih => simp only [List.cons_append, sumListNat, ih]; omega

theorem sumListNat_map {α : Type u} {β : Type v} (L : List α) (g : α → β) (f : β → Nat) :
    sumListNat (L.map g) f = sumListNat L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumListNat, ih]

theorem sumListNat_flatMap {α : Type u} {β : Type v} (L : List α) (g : α → List β) (f : β → Nat) :
    sumListNat (L.flatMap g) f = sumListNat L (fun x => sumListNat (g x) f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumListNat_append, sumListNat, ih]

theorem sumListNat_add {α : Type u} (L : List α) (f g : α → Nat) :
    sumListNat L (fun x => f x + g x) = sumListNat L f + sumListNat L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumListNat, ih]; omega

theorem sumListNat_le {α : Type u} {L : List α} {f g : α → Nat}
    (h : ∀ x ∈ L, f x ≤ g x) : sumListNat L f ≤ sumListNat L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumListNat]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumListNat_mul_left {α : Type u} (L : List α) (c : Nat) (f : α → Nat) :
    sumListNat L (fun x => c * f x) = c * sumListNat L f := by
  induction L with
  | nil => simp [sumListNat]
  | cons x xs ih => simp only [sumListNat, ih, Nat.mul_add]

theorem sumListNat_const {α : Type u} (L : List α) (c : Nat) :
    sumListNat L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumListNat]
  | cons x xs ih => simp only [sumListNat, ih, List.length_cons, Nat.succ_mul]; omega

theorem sumListNat_swap {α : Type u} {β : Type v} (L1 : List α) (L2 : List β) (f : α → β → Nat) :
    sumListNat L1 (fun a => sumListNat L2 (fun b => f a b)) =
    sumListNat L2 (fun b => sumListNat L1 (fun a => f a b)) := by
  induction L1 with
  | nil =>
    simp only [sumListNat]
    have h0 : sumListNat L2 (fun _ => 0) = 0 := by rw [sumListNat_const, Nat.mul_zero]
    exact h0.symm
  | cons x xs ih =>
    simp only [sumListNat, ih, ← sumListNat_add]

theorem sumListNat_swap_fin {α : Type u} {k : Nat} (L : List α) (f : α → Fin k → Nat) :
    sumListNat L (fun a => sumNat (fun i => f a i)) =
    sumNat (fun i => sumListNat L (fun a => f a i)) := by
  induction L with
  | nil => simp only [sumListNat, sumNat_zero]
  | cons x xs ih => simp only [sumListNat, ih, ← sumNat_add]

theorem sumListInt_congr {α : Type u} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : sumListInt L f = sumListInt L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListInt, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumListInt_zero {α : Type u} (L : List α) :
    sumListInt L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumListInt, ih]

theorem sumListInt_append {α : Type u} (L1 L2 : List α) (f : α → Int) :
    sumListInt (L1 ++ L2) f = sumListInt L1 f + sumListInt L2 f := by
  induction L1 with
  | nil => simp [sumListInt]
  | cons x xs ih => simp only [List.cons_append, sumListInt, ih]; omega

theorem sumListInt_map {α : Type u} {β : Type v} (L : List α) (g : α → β) (f : β → Int) :
    sumListInt (L.map g) f = sumListInt L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumListInt, ih]

theorem sumListInt_flatMap {α : Type u} {β : Type v} (L : List α) (g : α → List β) (f : β → Int) :
    sumListInt (L.flatMap g) f = sumListInt L (fun x => sumListInt (g x) f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumListInt_append, sumListInt, ih]

theorem sumListInt_add {α : Type u} (L : List α) (f g : α → Int) :
    sumListInt L (fun x => f x + g x) = sumListInt L f + sumListInt L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, ih]; omega

theorem sumListInt_sub {α : Type u} (L : List α) (f g : α → Int) :
    sumListInt L (fun x => f x - g x) = sumListInt L f - sumListInt L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, ih]; omega

theorem sumListInt_mul_left {α : Type u} (L : List α) (c : Int) (f : α → Int) :
    sumListInt L (fun x => c * f x) = c * sumListInt L f := by
  induction L with
  | nil => simp [sumListInt]
  | cons x xs ih => simp only [sumListInt, ih, Int.mul_add]

theorem sumListInt_mul_right {α : Type u} (L : List α) (f : α → Int) (c : Int) :
    sumListInt L (fun x => f x * c) = sumListInt L f * c := by
  induction L with
  | nil => simp [sumListInt]
  | cons x xs ih => simp only [sumListInt, ih, Int.add_mul]

theorem sumListInt_nonneg {α : Type u} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ sumListInt L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumListInt]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumListInt_le {α : Type u} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x ≤ g x) : sumListInt L f ≤ sumListInt L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumListInt]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumListInt_swap {α : Type u} {β : Type v} (L1 : List α) (L2 : List β) (f : α → β → Int) :
    sumListInt L1 (fun a => sumListInt L2 (fun b => f a b)) =
    sumListInt L2 (fun b => sumListInt L1 (fun a => f a b)) := by
  induction L1 with
  | nil => simp only [sumListInt, sumListInt_zero]
  | cons x xs ih => simp only [sumListInt, ih, ← sumListInt_add]

theorem sumListInt_swap_fin {α : Type u} {k : Nat} (L : List α) (f : α → Fin k → Int) :
    sumListInt L (fun a => sumInt (fun i => f a i)) =
    sumInt (fun i => sumListInt L (fun a => f a i)) := by
  induction L with
  | nil => simp only [sumListInt, sumInt_zero]
  | cons x xs ih => simp only [sumListInt, ih, ← sumInt_add]

theorem sumListInt_cast_nat {α : Type u} (L : List α) (f : α → Nat) :
    ((sumListNat L f : Nat) : Int) = sumListInt L (fun x => (f x : Int)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumListNat, sumListInt, Int.natCast_add, ih]

theorem sumListInt_natAbs_le {α : Type u} (L : List α) (f : α → Int) :
    Int.natAbs (sumListInt L f) ≤ sumListNat L (fun x => Int.natAbs (f x)) := by
  induction L with
  | nil => simp [sumListInt, sumListNat]
  | cons x xs ih =>
    simp only [sumListInt, sumListNat]
    have htri := Int.natAbs_add_le (f x) (sumListInt xs f)
    omega

theorem sumListInt_filter_split {α : Type u} (L : List α) (p : α → Bool) (f : α → Int) :
    sumListInt L f = sumListInt (L.filter p) f + sumListInt (L.filter (fun x => !p x)) f := by
  induction L with
  | nil => simp [sumListInt]
  | cons x xs ih =>
    simp only [List.filter_cons, sumListInt]
    cases hp : p x
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, sumListInt, ih]; omega
    · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true, sumListInt, ih]; omega

theorem nodup_singleton {α : Type u} (x : α) : ([x] : List α).Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

-- Nodup & Bijection helpers
theorem list_nodup_map_inj {α : Type u} {β : Type v} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) : ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have h := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, list_nodup_map_inj f hinj h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact h.1 (hinj y x hfy ▸ hy)

theorem list_nodup_filter {α : Type u} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have h := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p x
    · exact list_nodup_filter p h.2
    · refine List.nodup_cons.mpr ⟨?_, list_nodup_filter p h.2⟩
      intro hm
      exact h.1 (List.mem_filter.mp hm).1

theorem list_nodup_append_iff {α : Type u} : ∀ {L1 L2 : List α},
    (L1 ++ L2).Nodup ↔ L1.Nodup ∧ L2.Nodup ∧ (∀ x ∈ L1, x ∉ L2)
  | [], L2 => by simp
  | x :: xs, L2 => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append, list_nodup_append_iff]
    constructor
    · rintro ⟨hx, hxs, h2, hdisj⟩
      refine ⟨⟨fun hm => hx (Or.inl hm), hxs⟩, h2, ?_⟩
      intro y hy
      cases hy with
      | head => exact fun hm => hx (Or.inr hm)
      | tail _ htl => exact hdisj y htl
    · rintro ⟨⟨hx1, hxs⟩, h2, hdisj⟩
      refine ⟨?_, hxs, h2, fun y hy => hdisj y (List.mem_cons_of_mem _ hy)⟩
      rintro (hm | hm)
      · exact hx1 hm
      · exact hdisj x (List.mem_cons_self ..) hm

theorem list_nodup_flatMap {α : Type u} {β : Type v} {L : List α} {g : α → List β}
    (hL : L.Nodup)
    (hg : ∀ x ∈ L, (g x).Nodup)
    (hdisj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ z ∈ g x, z ∉ g y) :
    (L.flatMap g).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have h := List.nodup_cons.mp hL
    simp only [List.flatMap_cons]
    refine list_nodup_append_iff.mpr ⟨hg x (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih h.2 (fun y hy => hg y (List.mem_cons_of_mem _ hy))
        (fun a ha b hb hab => hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)
    · intro z hz hmem
      rcases List.mem_flatMap.mp hmem with ⟨y, hy, hzy⟩
      have hxy : x ≠ y := fun heq => h.1 (heq ▸ hy)
      exact hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) hxy z hz hzy

theorem list_split_mem {α : Type u} {a : α} : ∀ {L : List α}, a ∈ L →
    ∃ pre post : List α, L = pre ++ a :: post
  | [], h => nomatch h
  | x :: xs, h => by
    cases h with
    | head => exact ⟨[], xs, rfl⟩
    | tail _ htl =>
      rcases list_split_mem htl with ⟨pre, post, rfl⟩
      exact ⟨x :: pre, post, rfl⟩

theorem nodup_split_remove {α : Type u} {a : α} {pre post : List α}
    (hnd : (pre ++ a :: post).Nodup) :
    (pre ++ post).Nodup ∧ a ∉ (pre ++ post) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.nodup_cons] at hnd ⊢
    exact ⟨hnd.2, hnd.1⟩
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons] at hnd ⊢
    have hsub := ih hnd.2
    have hxa : x ≠ a := fun heq => hnd.1 (by subst heq; simp)
    have hxnot : x ∉ xs ++ post := fun hmem => by
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hnd.1 (List.mem_append.mpr (Or.inl h1))
      · exact hnd.1 (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem a h2)))
    exact ⟨⟨hxnot, hsub.1⟩, fun hm => by
      cases hm with
      | head => exact hxa rfl
      | tail _ ht => exact hsub.2 ht⟩

/-- Universal Bijection Invariance for `sumListInt` on `Nodup` lists (Zero `funext` required!). -/
theorem sumListInt_bij {α : Type u} {β : Type v}
    (L1 : List α) (L2 : List β)
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (fwd : α → β) (inv : β → α)
    (hfwd_mem : ∀ x ∈ L1, fwd x ∈ L2)
    (hinv_mem : ∀ y ∈ L2, inv y ∈ L1)
    (hleft : ∀ x ∈ L1, inv (fwd x) = x)
    (hright : ∀ y ∈ L2, fwd (inv y) = y)
    (F : β → Int) :
    sumListInt L1 (fun x => F (fwd x)) = sumListInt L2 F := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons y ys => exact False.elim (nomatch hinv_mem y (List.mem_cons_self ..))
  | cons x xs ih =>
    have hnd1' := List.nodup_cons.mp hnd1
    have hxnot : x ∉ xs := hnd1'.1
    have hxs_nd : xs.Nodup := hnd1'.2
    have hy_mem : fwd x ∈ L2 := hfwd_mem x (List.mem_cons_self ..)
    rcases list_split_mem hy_mem with ⟨pre, post, hL2⟩
    subst hL2
    have hrem := nodup_split_remove hnd2
    have hsum2 : sumListInt (pre ++ fwd x :: post) F =
        F (fwd x) + sumListInt (pre ++ post) F := by
      simp only [sumListInt_append, sumListInt]; omega
    rw [sumListInt, hsum2]
    apply congrArg (F (fwd x) + ·)
    apply ih (pre ++ post) hxs_nd hrem.1
    · intro z hz
      have hfz : fwd z ∈ pre ++ fwd x :: post := hfwd_mem z (List.mem_cons_of_mem _ hz)
      have hne : fwd z ≠ fwd x := fun heq => by
        have hzx : z = x := by
          have h1 := hleft z (List.mem_cons_of_mem _ hz)
          have h2 := hleft x (List.mem_cons_self ..)
          rw [heq] at h1; rw [← h1, h2]
        exact hxnot (hzx ▸ hz)
      rcases List.mem_append.mp hfz with hp | hq
      · exact List.mem_append.mpr (Or.inl hp)
      · rcases List.mem_cons.mp hq with heq | ht
        · exact False.elim (hne heq)
        · exact List.mem_append.mpr (Or.inr ht)
    · intro y hy
      have hy2 : y ∈ pre ++ fwd x :: post := by
        rcases List.mem_append.mp hy with hp | hq
        · exact List.mem_append.mpr (Or.inl hp)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
      have hiy := hinv_mem y hy2
      rcases List.mem_cons.mp hiy with heq | ht
      · have hr := hright y hy2
        have hfx : y = fwd x := by rw [← hr, heq]
        exact False.elim (hrem.2 (hfx ▸ hy))
      · exact ht
    · intro z hz; exact hleft z (List.mem_cons_of_mem _ hz)
    · intro y hy
      apply hright y
      rcases List.mem_append.mp hy with hp | hq
      · exact List.mem_append.mpr (Or.inl hp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))

theorem sumListNat_bij {α : Type u} {β : Type v}
    (L1 : List α) (L2 : List β)
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (fwd : α → β) (inv : β → α)
    (hfwd_mem : ∀ x ∈ L1, fwd x ∈ L2)
    (hinv_mem : ∀ y ∈ L2, inv y ∈ L1)
    (hleft : ∀ x ∈ L1, inv (fwd x) = x)
    (hright : ∀ y ∈ L2, fwd (inv y) = y)
    (F : β → Nat) :
    sumListNat L1 (fun x => F (fwd x)) = sumListNat L2 F := by
  have h := sumListInt_bij L1 L2 hnd1 hnd2 fwd inv hfwd_mem hinv_mem hleft hright (fun y => (F y : Int))
  rw [← sumListInt_cast_nat, ← sumListInt_cast_nat] at h
  exact Int.ofNat.inj h

/-- Canonical ordered list of `Fin k` matching `sumNat` / `sumInt` recursion order. -/
def finList : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => (finList k).map Fin.castSucc ++ [Fin.last k]

theorem finList_length (k : Nat) : (finList k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [finList, ih]

theorem mem_finList {k : Nat} (i : Fin k) : i ∈ finList k := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases hlt : i.val < m
    · left; exact ⟨⟨i.val, hlt⟩, ih ⟨i.val, hlt⟩, Fin.ext rfl⟩
    · right; exact Fin.ext (by simp only [Fin.val_last]; omega)

theorem finList_nodup (k : Nat) : (finList k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ m ih =>
    simp only [finList]
    refine list_nodup_append_iff.mpr ⟨?_, nodup_singleton _, ?_⟩
    · exact list_nodup_map_inj Fin.castSucc
        (fun a b h => Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h)) ih
    · intro x hx hlast
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      have hval := congrArg Fin.val (List.mem_singleton.mp hlast)
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      omega

theorem sumNat_eq_sumListNat_finList {k : Nat} (f : Fin k → Nat) :
    sumNat f = sumListNat (finList k) f := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, finList, sumListNat_append, sumListNat_map, sumListNat, Nat.add_zero, ih]

theorem sumInt_eq_sumListInt_finList {k : Nat} (f : Fin k → Int) :
    sumInt f = sumListInt (finList k) f := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, finList, sumListInt_append, sumListInt_map, sumListInt, Int.add_zero, ih]

theorem length_filter_not_mem {α : Type u} [DecidableEq α] (U : List α) (hU : U.Nodup) :
    ∀ (S : List α), S.Nodup → (∀ x ∈ S, x ∈ U) →
      (U.filter (fun v => decide (v ∉ S))).length = U.length - S.length := by
  intro S hS hsub
  induction S generalizing U with
  | nil =>
    have hfl : U.filter (fun v => decide (v ∉ ([] : List α))) = U := by
      induction U with
      | nil => rfl
      | cons u us ihu => simp [ihu]
    rw [hfl]; simp
  | cons s ss ih =>
    have hsnd := List.nodup_cons.mp hS
    have hsmem : s ∈ U := hsub s (List.mem_cons_self ..)
    rcases list_split_mem hsmem with ⟨pre, post, rfl⟩
    have hrem := nodup_split_remove hU
    have hss_sub : ∀ x ∈ ss, x ∈ pre ++ post := fun x hx => by
      have hxU := hsub x (List.mem_cons_of_mem _ hx)
      have hxs : x ≠ s := fun heq => hsnd.1 (heq ▸ hx)
      rcases List.mem_append.mp hxU with hp | hq
      · exact List.mem_append.mpr (Or.inl hp)
      · cases hq with
        | head => exact False.elim (hxs rfl)
        | tail _ ht => exact List.mem_append.mpr (Or.inr ht)
    have hfilt_eq :
        ((pre ++ s :: post).filter (fun v => decide (v ∉ s :: ss))).length =
        ((pre ++ post).filter (fun v => decide (v ∉ ss))).length := by
      have hcongr : ∀ (L : List α), s ∉ L →
          L.filter (fun v => decide (v ∉ s :: ss)) = L.filter (fun v => decide (v ∉ ss)) := by
        intro L hsL
        induction L with
        | nil => rfl
        | cons y ys ihy =>
          have hys : y ≠ s := fun heq => hsL (heq ▸ List.mem_cons_self ..)
          have hrest : s ∉ ys := fun hm => hsL (List.mem_cons_of_mem _ hm)
          simp only [List.filter_cons, ihy hrest]
          have hiff : (y ∉ s :: ss) ↔ (y ∉ ss) := by
            simp only [List.mem_cons, not_or]
            exact ⟨fun h => h.2, fun h => ⟨hys, h⟩⟩
          have hdec : decide (y ∉ s :: ss) = decide (y ∉ ss) := by
            by_cases h : y ∉ ss
            · simp [h, hiff.mpr h]
            · have h2 : ¬ (y ∉ s :: ss) := fun ht => h (hiff.mp ht)
              simp [h, h2]
          rw [hdec]
      have hsp1 : s ∉ pre := fun hm => hrem.2 (List.mem_append.mpr (Or.inl hm))
      have hsp2 : s ∉ post := fun hm => hrem.2 (List.mem_append.mpr (Or.inr hm))
      have hsfalse : decide (s ∉ s :: ss) = false := by simp
      rw [List.filter_append, List.filter_cons, hsfalse, if_neg Bool.false_ne_true,
          hcongr pre hsp1, hcongr post hsp2, List.filter_append]
    rw [hfilt_eq, ih (pre ++ post) hrem.1 hsnd.2 hss_sub]
    simp only [List.length_append, List.length_cons]
    omega

-- Exact Falling Factorial `n * (n - 1) * ... * (n - k + 1)`
def fallingFact (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => fallingFact n k * (n - k)

theorem fallingFact_zero (n : Nat) : fallingFact n 0 = 1 := rfl
theorem fallingFact_one (n : Nat) : fallingFact n 1 = n := by simp [fallingFact]
theorem fallingFact_three (n : Nat) : fallingFact n 3 = n * (n - 1) * (n - 2) := by
  simp [fallingFact]

theorem fallingFact_add (n a b : Nat) :
    fallingFact n (a + b) = fallingFact n a * fallingFact (n - a) b := by
  induction b with
  | zero => simp [fallingFact]
  | succ k ih =>
    rw [Nat.add_succ, fallingFact, ih, fallingFact, Nat.mul_assoc]
    have hsub : n - (a + k) = (n - a) - k := by omega
    rw [hsub]

theorem fallingFact_succ_first (x k : Nat) :
    fallingFact (x + 1) (k + 1) = (x + 1) * fallingFact x k := by
  induction k with
  | zero => simp [fallingFact]
  | succ m ih =>
    rw [fallingFact, ih, fallingFact, Nat.mul_assoc]
    have hsub : x + 1 - (m + 1) = x - m := by omega
    rw [hsub]

theorem fallingFact_eq_zero_of_lt {x k : Nat} (h : x < k) : fallingFact x k = 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [fallingFact]
    by_cases hlt : x < m
    · rw [ih hlt, Nat.zero_mul]
    · have hsub : x - m = 0 := by omega
      rw [hsub, Nat.mul_zero]

theorem fallingFact_step_eq (x k : Nat) :
    fallingFact (x + 1) (k + 1) = fallingFact x (k + 1) + (k + 1) * fallingFact x k := by
  rw [fallingFact_succ_first, fallingFact]
  by_cases hlt : x < k
  · have h0 := fallingFact_eq_zero_of_lt hlt
    rw [h0]; simp
  · have hadd : x + 1 = (x - k) + (k + 1) := by omega
    calc (x + 1) * fallingFact x k
        = ((x - k) + (k + 1)) * fallingFact x k := by rw [hadd]
      _ = (x - k) * fallingFact x k + (k + 1) * fallingFact x k := Nat.add_mul _ _ _
      _ = fallingFact x k * (x - k) + (k + 1) * fallingFact x k := by rw [Nat.mul_comm (x - k)]

theorem fallingFact_mono {m n : Nat} (h : m ≤ n) (k : Nat) :
    fallingFact m k ≤ fallingFact n k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ r ih =>
    simp only [fallingFact]
    exact Nat.mul_le_mul ih (by omega)

theorem fallingFact_le_pow (n k : Nat) : fallingFact n k ≤ n ^ k := by
  induction k with
  | zero => simp [fallingFact]
  | succ r ih =>
    rw [fallingFact, Nat.pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le n r)

theorem fallingFact_shift_le (x j k : Nat) :
    fallingFact (x + j) (k + 1) ≤ fallingFact x (k + 1) + j * (k + 1) * fallingFact (x + j) k := by
  induction j with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, Nat.succ_eq_add_one, fallingFact_step_eq (x + r) k]
    have hm : fallingFact (x + r) k ≤ fallingFact (x + r + 1) k :=
      fallingFact_mono (by omega) k
    have hmul : r * (k + 1) * fallingFact (x + r) k ≤ r * (k + 1) * fallingFact (x + r + 1) k :=
      Nat.mul_le_mul_left _ hm
    have hstep : (k + 1) * fallingFact (x + r) k ≤ (k + 1) * fallingFact (x + r + 1) k :=
      Nat.mul_le_mul_left _ hm
    have hcomb : r * (k + 1) * fallingFact (x + r + 1) k + (k + 1) * fallingFact (x + r + 1) k =
        (r + 1) * (k + 1) * fallingFact (x + r + 1) k := by
      calc r * (k + 1) * fallingFact (x + r + 1) k + (k + 1) * fallingFact (x + r + 1) k
          = (r * (k + 1) + (k + 1)) * fallingFact (x + r + 1) k := (Nat.add_mul _ _ _).symm
        _ = (r + 1) * (k + 1) * fallingFact (x + r + 1) k := by rw [Nat.succ_mul]
    omega

theorem fallingFact_diff_le (m k : Nat) (hk : 1 ≤ k) :
    fallingFact m k - fallingFact (m - k) k ≤ k * k * fallingFact m (k - 1) := by
  cases k with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel]
    by_cases hmk : r + 1 ≤ m
    · have h := fallingFact_shift_le (m - (r + 1)) (r + 1) r
      have hadd : m - (r + 1) + (r + 1) = m := by omega
      rw [hadd] at h
      omega
    · have h0 : fallingFact m (r + 1) = 0 := fallingFact_eq_zero_of_lt (by omega)
      rw [h0]; simp

theorem pow_le_two_pow_mul_fallingFact (n N : Nat) (hn : 2 * N ≤ n) :
    n ^ N ≤ 2 ^ N * fallingFact n N := by
  have haux : ∀ k : Nat, k ≤ N → n ^ k ≤ 2 ^ k * fallingFact n k := by
    intro k hk
    induction k with
    | zero => simp [fallingFact]
    | succ r ih =>
      rw [Nat.pow_succ, Nat.pow_succ, fallingFact]
      have hih := ih (by omega)
      have h2 : n ≤ 2 * (n - r) := by omega
      have hmul := Nat.mul_le_mul hih h2
      calc n ^ r * n
          ≤ (2 ^ r * fallingFact n r) * (2 * (n - r)) := hmul
        _ = 2 ^ r * 2 * (fallingFact n r * (n - r)) := by
            rw [Nat.mul_assoc (2 ^ r), ← Nat.mul_assoc (fallingFact n r) 2,
                Nat.mul_comm (fallingFact n r) 2, Nat.mul_assoc 2, ← Nat.mul_assoc (2 ^ r)]
  exact haux N (Nat.le_refl N)

-- ============================================================================
-- 2. Exact Combinatorial 3-Uniform Hypergraphs (`Hyper3`), `IsK43Free`, & `edgeCount`
-- ============================================================================

/-- Finite 3-uniform hypergraph on `Fin n`: symmetric, irreflexive 3-edge predicate. -/
structure Hyper3 (n : Nat) where
  edge : Fin n → Fin n → Fin n → Bool
  irrefl_ab : ∀ a b c : Fin n, edge a b c = true → a ≠ b
  symm_ab   : ∀ a b c : Fin n, edge a b c = edge b a c
  symm_bc   : ∀ a b c : Fin n, edge a b c = edge a c b

namespace Hyper3

theorem symm_ac {n : Nat} (H : Hyper3 n) (a b c : Fin n) :
    H.edge a b c = H.edge c b a := by
  rw [H.symm_ab a b c, H.symm_bc b a c, H.symm_ab b c a]

theorem symm_bca {n : Nat} (H : Hyper3 n) (a b c : Fin n) :
    H.edge a b c = H.edge b c a := by
  rw [H.symm_ab a b c, H.symm_bc b a c]

theorem symm_cab {n : Nat} (H : Hyper3 n) (a b c : Fin n) :
    H.edge a b c = H.edge c a b := by
  rw [H.symm_bc a b c, H.symm_ab a c b]

theorem irrefl_bc {n : Nat} (H : Hyper3 n) (a b c : Fin n) (h : H.edge a b c = true) :
    b ≠ c := by
  rw [H.symm_bca] at h
  exact H.irrefl_ab b c a h

theorem irrefl_ac {n : Nat} (H : Hyper3 n) (a b c : Fin n) (h : H.edge a b c = true) :
    a ≠ c := by
  rw [H.symm_bc] at h
  exact H.irrefl_ab a c b h

theorem distinct_of_edge {n : Nat} (H : Hyper3 n) (a b c : Fin n) (h : H.edge a b c = true) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨H.irrefl_ab a b c h, H.irrefl_ac a b c h, H.irrefl_bc a b c h⟩

/-- Induced 3-graph on `Fin N` along a vertex map `f : Fin N → Fin n`. -/
def induce {n N : Nat} (H : Hyper3 n) (f : Fin N → Fin n) : Hyper3 N where
  edge a b c := H.edge (f a) (f b) (f c)
  irrefl_ab a b c h := fun hab => H.irrefl_ab (f a) (f b) (f c) h (congrArg f hab)
  symm_ab a b c := H.symm_ab (f a) (f b) (f c)
  symm_bc a b c := H.symm_bc (f a) (f b) (f c)

def edgeOpt {n : Nat} (H : Hyper3 n) : Option (Fin n) → Option (Fin n) → Option (Fin n) → Bool
  | some va, some vb, some vc => H.edge va vb vc
  | _, _, _ => false

/-- Induced 3-graph on `Fin N` along a vertex list `l : List (Fin n)`. -/
def induceList {n N : Nat} (H : Hyper3 n) (l : List (Fin n)) : Hyper3 N where
  edge a b c := edgeOpt H l[a.val]? l[b.val]? l[c.val]?
  irrefl_ab a b c h := by
    intro hab; subst hab
    cases h1 : l[a.val]? with
    | none => simp [edgeOpt, h1] at h
    | some va =>
      cases h3 : l[c.val]? with
      | none => simp [edgeOpt, h1, h3] at h
      | some vc =>
        simp [edgeOpt, h1, h3] at h
        exact H.irrefl_ab va va vc h rfl
  symm_ab a b c := by
    cases l[a.val]? <;> cases l[b.val]? <;> cases l[c.val]? <;> simp [edgeOpt, H.symm_ab]
  symm_bc a b c := by
    cases l[a.val]? <;> cases l[b.val]? <;> cases l[c.val]? <;> simp [edgeOpt, H.symm_bc]

end Hyper3

/-- Exact `K_4^{(3)}`-freeness: no 4 distinct vertices span all 4 triples. -/
def IsK43Free {n : Nat} (H : Hyper3 n) : Prop :=
  ∀ a b c d : Fin n,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬(H.edge a b c = true ∧ H.edge a b d = true ∧ H.edge a c d = true ∧ H.edge b c d = true)

theorem induce_isK43Free {n N : Nat} {H : Hyper3 n} (hH : IsK43Free H) (f : Fin N → Fin n) :
    IsK43Free (H.induce f) := by
  intro a b c d _ _ _ _ _ _ ⟨h1, h2, h3, h4⟩
  have d1 := H.distinct_of_edge _ _ _ h1
  have d2 := H.distinct_of_edge _ _ _ h2
  have d3 := H.distinct_of_edge _ _ _ h3
  exact hH (f a) (f b) (f c) (f d) d1.1 d1.2.1 d2.2.1 d1.2.2 d2.2.2 d3.2.2 ⟨h1, h2, h3, h4⟩

theorem induceList_isK43Free {n N : Nat} {H : Hyper3 n} (hH : IsK43Free H) (l : List (Fin n)) :
    IsK43Free (H.induceList (N := N) l) := by
  intro a b c d _ _ _ _ _ _ ⟨h1, h2, h3, h4⟩
  unfold Hyper3.induceList at h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4
  cases ha : l[a.val]? with
  | none => simp [Hyper3.edgeOpt, ha] at h1
  | some va =>
    cases hb : l[b.val]? with
    | none => simp [Hyper3.edgeOpt, ha, hb] at h1
    | some vb =>
      cases hc : l[c.val]? with
      | none => simp [Hyper3.edgeOpt, ha, hb, hc] at h1
      | some vc =>
        cases hd : l[d.val]? with
        | none => simp [Hyper3.edgeOpt, ha, hb, hd] at h2
        | some vd =>
          simp only [Hyper3.edgeOpt, ha, hb, hc, hd] at h1 h2 h3 h4
          have d1 := H.distinct_of_edge _ _ _ h1
          have d2 := H.distinct_of_edge _ _ _ h2
          have d3 := H.distinct_of_edge _ _ _ h3
          exact hH va vb vc vd d1.1 d1.2.1 d2.2.1 d1.2.2 d2.2.2 d3.2.2 ⟨h1, h2, h3, h4⟩

/-- Kernel-decidable Boolean checker for `IsK43Free`. -/
def isK43FreeB {n : Nat} (H : Hyper3 n) : Bool :=
  allFin n fun a =>
    allFin n fun b =>
      allFin n fun c =>
        allFin n fun d =>
          !(H.edge a b c && H.edge a b d && H.edge a c d && H.edge b c d)

theorem isK43FreeB_iff {n : Nat} (H : Hyper3 n) :
    isK43FreeB H = true ↔ IsK43Free H := by
  constructor
  · intro h a b c d _ _ _ _ _ _ ⟨h1, h2, h3, h4⟩
    have ha := (allFin_true_iff.mp h) a
    have hb := (allFin_true_iff.mp ha) b
    have hc := (allFin_true_iff.mp hb) c
    have hd := (allFin_true_iff.mp hc) d
    simp [h1, h2, h3, h4] at hd
  · intro hfree
    refine allFin_true_iff.mpr fun a => allFin_true_iff.mpr fun b =>
      allFin_true_iff.mpr fun c => allFin_true_iff.mpr fun d => ?_
    cases h1 : H.edge a b c <;> cases h2 : H.edge a b d <;>
      cases h3 : H.edge a c d <;> cases h4 : H.edge b c d <;> try rfl
    have d1 := H.distinct_of_edge a b c h1
    have d2 := H.distinct_of_edge a b d h2
    have d3 := H.distinct_of_edge a c d h3
    exact False.elim (hfree a b c d d1.1 d1.2.1 d2.2.1 d1.2.2 d2.2.2 d3.2.2 ⟨h1, h2, h3, h4⟩)

/-- Exact unordered 3-edge count `|{ {a, b, c} ⊆ Fin n : H.edge a b c = true }|`. -/
def edgeCount {n : Nat} (H : Hyper3 n) : Nat :=
  sumNat fun a : Fin n =>
    sumNat fun b : Fin n =>
      sumNat fun c : Fin n =>
        if a.val < b.val ∧ b.val < c.val ∧ H.edge a b c = true then 1 else 0

/-- Exact ordered 3-edge count `|{ (a, b, c) : H.edge a b c = true }|`. -/
def orderedEdgeCount {n : Nat} (H : Hyper3 n) : Nat :=
  sumNat fun a : Fin n =>
    sumNat fun b : Fin n =>
      sumNat fun c : Fin n =>
        if H.edge a b c = true then 1 else 0

theorem orderedEdgeCount_eq_six_mul_edgeCount {n : Nat} (H : Hyper3 n) :
    orderedEdgeCount H = 6 * edgeCount H := by
  let f1 : Fin n → Fin n → Fin n → Nat := fun a b c => if a.val < b.val ∧ b.val < c.val ∧ H.edge a b c = true then 1 else 0
  let f2 : Fin n → Fin n → Fin n → Nat := fun a b c => if a.val < c.val ∧ c.val < b.val ∧ H.edge a b c = true then 1 else 0
  let f3 : Fin n → Fin n → Fin n → Nat := fun a b c => if b.val < a.val ∧ a.val < c.val ∧ H.edge a b c = true then 1 else 0
  let f4 : Fin n → Fin n → Fin n → Nat := fun a b c => if b.val < c.val ∧ c.val < a.val ∧ H.edge a b c = true then 1 else 0
  let f5 : Fin n → Fin n → Fin n → Nat := fun a b c => if c.val < a.val ∧ a.val < b.val ∧ H.edge a b c = true then 1 else 0
  let f6 : Fin n → Fin n → Fin n → Nat := fun a b c => if c.val < b.val ∧ b.val < a.val ∧ H.edge a b c = true then 1 else 0
  have hpt : ∀ a b c : Fin n,
      (if H.edge a b c = true then 1 else 0) =
      f1 a b c + f2 a b c + f3 a b c + f4 a b c + f5 a b c + f6 a b c := by
    intro a b c
    by_cases he : H.edge a b c = true
    · have hd := H.distinct_of_edge a b c he
      have hab : a.val ≠ b.val := fun h => hd.1 (Fin.ext h)
      have hac : a.val ≠ c.val := fun h => hd.2.1 (Fin.ext h)
      have hbc : b.val ≠ c.val := fun h => hd.2.2 (Fin.ext h)
      simp only [f1, f2, f3, f4, f5, f6, he, and_true, ↓reduceIte]
      by_cases h1 : a.val < b.val
      · by_cases h2 : b.val < c.val
        · have h_ac : a.val < c.val := by omega
          have h_nba : ¬ b.val < a.val := by omega
          have h_ncb : ¬ c.val < b.val := by omega
          have h_nca : ¬ c.val < a.val := by omega
          simp [f1, f2, f3, f4, f5, f6, he, h1, h2, h_ac, h_nba, h_ncb, h_nca]
        · by_cases h3 : a.val < c.val
          · have h_cb : c.val < b.val := by omega
            have h_nba : ¬ b.val < a.val := by omega
            have h_nca : ¬ c.val < a.val := by omega
            simp [f1, f2, f3, f4, f5, f6, he, h1, h2, h3, h_cb, h_nba, h_nca]
          · have h_ca : c.val < a.val := by omega
            have h_cb : c.val < b.val := by omega
            have h_nba : ¬ b.val < a.val := by omega
            simp [f1, f2, f3, f4, f5, f6, he, h1, h2, h3, h_ca, h_cb, h_nba]
      · by_cases h3 : a.val < c.val
        · have h_ba : b.val < a.val := by omega
          have h_bc : b.val < c.val := by omega
          have h_ncb : ¬ c.val < b.val := by omega
          have h_nca : ¬ c.val < a.val := by omega
          simp [f1, f2, f3, f4, f5, f6, he, h1, h3, h_ba, h_bc, h_ncb, h_nca]
        · by_cases h2 : b.val < c.val
          · have h_ba : b.val < a.val := by omega
            have h_ca : c.val < a.val := by omega
            have h_ncb : ¬ c.val < b.val := by omega
            simp [f1, f2, f3, f4, f5, f6, he, h1, h2, h3, h_ba, h_ca, h_ncb]
          · have h_ba : b.val < a.val := by omega
            have h_cb : c.val < b.val := by omega
            have h_ca : c.val < a.val := by omega
            simp [f1, f2, f3, f4, f5, f6, he, h1, h2, h3, h_ba, h_cb, h_ca]
    · simp [f1, f2, f3, f4, f5, f6, he]
  have hsum : orderedEdgeCount H =
      (sumNat fun a => sumNat fun b => sumNat fun c => f1 a b c) +
      (sumNat fun a => sumNat fun b => sumNat fun c => f2 a b c) +
      (sumNat fun a => sumNat fun b => sumNat fun c => f3 a b c) +
      (sumNat fun a => sumNat fun b => sumNat fun c => f4 a b c) +
      (sumNat fun a => sumNat fun b => sumNat fun c => f5 a b c) +
      (sumNat fun a => sumNat fun b => sumNat fun c => f6 a b c) := by
    unfold orderedEdgeCount
    have hc : (sumNat fun a => sumNat fun b => sumNat fun c => if H.edge a b c = true then 1 else 0) =
              (sumNat fun a => sumNat fun b => sumNat fun c =>
                f1 a b c + f2 a b c + f3 a b c + f4 a b c + f5 a b c + f6 a b c) :=
      sumNat_congr fun a => sumNat_congr fun b => sumNat_congr fun c => hpt a b c
    rw [hc]
    simp only [sumNat_add]
  have s1 : (sumNat fun a => sumNat fun b => sumNat fun c => f1 a b c) = edgeCount H := rfl
  have s2 : (sumNat fun a => sumNat fun b => sumNat fun c => f2 a b c) = edgeCount H := by
    change (sumNat fun a => sumNat fun b => sumNat fun c => f2 a b c) =
           (sumNat fun a => sumNat fun c => sumNat fun b => f1 a c b)
    apply sumNat_congr; intro a
    rw [sumNat_swap]
    apply sumNat_congr; intro c
    apply sumNat_congr; intro b
    simp only [f1, f2, H.symm_bc a b c]
  have s3 : (sumNat fun a => sumNat fun b => sumNat fun c => f3 a b c) = edgeCount H := by
    rw [sumNat_swap]
    apply sumNat_congr; intro b
    apply sumNat_congr; intro a
    apply sumNat_congr; intro c
    simp only [f3, H.symm_ab a b c]
  have s4 : (sumNat fun a => sumNat fun b => sumNat fun c => f4 a b c) = edgeCount H := by
    rw [sumNat_swap]
    apply sumNat_congr; intro b
    rw [sumNat_swap]
    apply sumNat_congr; intro c
    apply sumNat_congr; intro a
    simp only [f4, H.symm_bca a b c]
  have s5 : (sumNat fun a => sumNat fun b => sumNat fun c => f5 a b c) = edgeCount H := by
    have hsw : (sumNat fun a => sumNat fun b => sumNat fun c => f5 a b c) =
               (sumNat fun a => sumNat fun c => sumNat fun b => f5 a b c) :=
      sumNat_congr fun a => sumNat_swap _
    rw [hsw, sumNat_swap]
    apply sumNat_congr; intro c
    apply sumNat_congr; intro a
    apply sumNat_congr; intro b
    simp only [f5, H.symm_cab a b c]
  have s6 : (sumNat fun a => sumNat fun b => sumNat fun c => f6 a b c) = edgeCount H := by
    have hsw : (sumNat fun a => sumNat fun b => sumNat fun c => f6 a b c) =
               (sumNat fun a => sumNat fun c => sumNat fun b => f6 a b c) :=
      sumNat_congr fun a => sumNat_swap _
    rw [hsw, sumNat_swap]
    apply sumNat_congr; intro c
    rw [sumNat_swap]
    apply sumNat_congr; intro b
    apply sumNat_congr; intro a
    simp only [f6, H.symm_ac a b c]
  rw [hsum, s1, s2, s3, s4, s5, s6]
  omega

theorem bne3_symm_ab (a b c : Nat) :
    ((a != b) && (b != c) && (a != c)) = ((b != a) && (a != c) && (b != c)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.symm, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.symm, h3⟩, h2⟩⟩

theorem bne3_symm_bc (a b c : Nat) :
    ((a != b) && (b != c) && (a != c)) = ((a != c) && (c != b) && (a != b)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h3, h2.symm⟩, h1⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h3, h2.symm⟩, h1⟩⟩

-- Negative-Control Witness: Complete Tetrahedron `K_4^{(3)}` FAILS `IsK43Free`!
def completeK43 : Hyper3 4 where
  edge a b c := (a.val != b.val) && (b.val != c.val) && (a.val != c.val)
  irrefl_ab a b c h := by
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact fun hab => h.1.1 (congrArg Fin.val hab)
  symm_ab a b c := bne3_symm_ab a.val b.val c.val
  symm_bc a b c := bne3_symm_bc a.val b.val c.val

theorem completeK43_edgeCount : edgeCount completeK43 = 4 := by decide
theorem completeK43_not_isK43FreeB : isK43FreeB completeK43 = false := by decide
theorem completeK43_not_isK43Free : ¬ IsK43Free completeK43 := by
  intro h
  have ht := (isK43FreeB_iff completeK43).mpr h
  rw [completeK43_not_isK43FreeB] at ht
  exact Bool.false_ne_true ht

-- ============================================================================
-- 3. THEOREM 1A — Turán's 1941 Lower Bound Construction (`π(K_4^{(3)}) ≥ 5/9`)
-- ============================================================================

/-- Balanced 3-part coloring of `Fin (3 * m)` via residue mod 3. -/
def turan3Part (x : Nat) : Nat := x % 3

/-- Valid ordered part-triple for Turán's 1941 3-graph:
    all 3 parts distinct `{0, 1, 2}`, OR cyclic `(2, 1)` triples `{0, 0, 1}, {1, 1, 2}, {2, 2, 0}`. -/
def turan3TripleOk (pa pb pc : Nat) : Bool :=
  ((pa != pb) && (pb != pc) && (pa != pc)) ||
  ((pa == pb) && (pc == (pa + 1) % 3)) ||
  ((pa == pc) && (pb == (pa + 1) % 3)) ||
  ((pb == pc) && (pa == (pb + 1) % 3))

theorem turan3TripleOk_symm_ab :
    ∀ pa pb pc : Fin 3, turan3TripleOk pa.val pb.val pc.val = turan3TripleOk pb.val pa.val pc.val := by
  decide

theorem turan3TripleOk_symm_bc :
    ∀ pa pb pc : Fin 3, turan3TripleOk pa.val pb.val pc.val = turan3TripleOk pa.val pc.val pb.val := by
  decide

/-- Exhaustive 81-case kernel proof: NO 4 vertices in 3 parts can form all 4 Turán triples! -/
theorem turan3TripleOk_no_k43 :
    ∀ pa pb pc pd : Fin 3,
      ¬(turan3TripleOk pa.val pb.val pc.val = true ∧
        turan3TripleOk pa.val pb.val pd.val = true ∧
        turan3TripleOk pa.val pc.val pd.val = true ∧
        turan3TripleOk pb.val pc.val pd.val = true) := by
  decide

/-- Turán's 1941 extremal 3-graph on `3 * m` vertices (infinite family for ALL `m : Nat`). -/
def turan3Graph (m : Nat) : Hyper3 (3 * m) where
  edge a b c :=
    (a.val != b.val) && (b.val != c.val) && (a.val != c.val) &&
    turan3TripleOk (turan3Part a.val) (turan3Part b.val) (turan3Part c.val)
  irrefl_ab a b c h := by
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact fun hab => h.1.1.1 (congrArg Fin.val hab)
  symm_ab a b c := by
    have htok := turan3TripleOk_symm_ab
      ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩
      ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩
      ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩
    dsimp only [turan3Part] at htok ⊢
    rw [htok, bne3_symm_ab a.val b.val c.val]
  symm_bc a b c := by
    have htok := turan3TripleOk_symm_bc
      ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩
      ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩
      ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩
    dsimp only [turan3Part] at htok ⊢
    rw [htok, bne3_symm_bc a.val b.val c.val]

/-- THEOREM 1A(i): Turán's 1941 construction `turan3Graph m` is `K_4^{(3)}`-free for EVERY `m : Nat`! -/
theorem turan3Graph_isK43Free : ∀ m : Nat, IsK43Free (turan3Graph m) := by
  intro m a b c d _ _ _ _ _ _ ⟨h1, h2, h3, h4⟩
  simp only [turan3Graph, Bool.and_eq_true] at h1 h2 h3 h4
  exact turan3TripleOk_no_k43
    ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩
    ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩
    ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩
    ⟨d.val % 3, Nat.mod_lt _ (by decide)⟩
    ⟨h1.2, h2.2, h3.2, h4.2⟩

theorem countMod3 (m : Nat) (r : Fin 3) :
    sumNat (fun x : Fin (3 * m) => if x.val % 3 = r.val then 1 else 0) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hstep : ∀ (f : Fin (3 * (k + 1)) → Nat),
        sumNat f =
        sumNat (fun x : Fin (3 * k) => f ⟨x.val, by omega⟩) +
        f ⟨3 * k, by omega⟩ + f ⟨3 * k + 1, by omega⟩ + f ⟨3 * k + 2, by omega⟩ := by
      intro f
      change sumNat (k := 3 * k + 3) f = _
      simp only [sumNat]
      have hc : sumNat (fun i : Fin (3 * k) => f i.castSucc.castSucc.castSucc) =
                sumNat (fun x : Fin (3 * k) => f ⟨x.val, by omega⟩) :=
        sumNat_congr fun _ => rfl
      rw [hc]; rfl
    rw [hstep]
    simp only [ih]
    have hr := r.isLt
    have h0 : (3 * k) % 3 = 0 := by omega
    have h1 : (3 * k + 1) % 3 = 1 := by omega
    have h2 : (3 * k + 2) % 3 = 2 := by omega
    rw [h0, h1, h2]
    rcases r with ⟨rv, hrv⟩
    match rv, hrv with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
    | _ + 3, h => omega

theorem countMod3Ne (m : Nat) (r : Fin 3) (a : Fin (3 * m)) (ha : a.val % 3 = r.val) :
    sumNat (fun b : Fin (3 * m) => if b.val % 3 = r.val ∧ a ≠ b then 1 else 0) = m - 1 := by
  have hsplit : ∀ b : Fin (3 * m),
      (if b.val % 3 = r.val ∧ a ≠ b then 1 else 0) + (if a = b then 1 else 0) =
      (if b.val % 3 = r.val then 1 else 0) := by
    intro b
    by_cases hab : a = b
    · subst hab; simp [ha]
    · by_cases hmod : b.val % 3 = r.val <;> simp [hab, hmod]
  have hsum := sumNat_congr hsplit
  rw [sumNat_add, sumNat_delta a, countMod3 m r] at hsum
  omega

theorem sumNat_split_mod3 {n : Nat} (f : Fin n → Nat) :
    sumNat f = sumNat (fun r : Fin 3 => sumNat (fun x : Fin n => if x.val % 3 = r.val then f x else 0)) := by
  rw [sumNat_swap]
  apply sumNat_congr; intro x
  simp only [sumNat, Fin.val_castSucc, Fin.val_last]
  have hx : x.val % 3 < 3 := Nat.mod_lt _ (by decide)
  by_cases h0 : x.val % 3 = 0
  · simp [h0]
  · by_cases h1 : x.val % 3 = 1
    · simp [h1]
    · have h2 : x.val % 3 = 2 := by omega
      simp [h2]

theorem turan3Graph_orderedEdgeCount (m : Nat) :
    orderedEdgeCount (turan3Graph m) = 6 * m ^ 3 + 9 * m * (m - 1) * m := by
  unfold orderedEdgeCount
  have hpart : ∀ pa pb pc : Fin 3,
      sumNat (fun a : Fin (3 * m) => if a.val % 3 = pa.val then
        sumNat (fun b : Fin (3 * m) => if b.val % 3 = pb.val then
          sumNat (fun c : Fin (3 * m) => if c.val % 3 = pc.val then
            if (turan3Graph m).edge a b c = true then 1 else 0 else 0) else 0) else 0) =
      if pa.val ≠ pb.val ∧ pb.val ≠ pc.val ∧ pa.val ≠ pc.val then m * m * m
      else if (pa.val = pb.val ∧ pc.val = (pa.val + 1) % 3) ∨
              (pa.val = pc.val ∧ pb.val = (pa.val + 1) % 3) ∨
              (pb.val = pc.val ∧ pa.val = (pb.val + 1) % 3) then m * (m - 1) * m
      else 0 := by
    intro pa pb pc
    by_cases h111 : pa.val ≠ pb.val ∧ pb.val ≠ pc.val ∧ pa.val ≠ pc.val
    · rw [if_pos h111]
      have htok : turan3TripleOk pa.val pb.val pc.val = true := by
        simp [turan3TripleOk, h111.1, h111.2.1, h111.2.2]
      have hev : ∀ a b c : Fin (3 * m),
          a.val % 3 = pa.val → b.val % 3 = pb.val → c.val % 3 = pc.val →
          (turan3Graph m).edge a b c = true := by
        intro a b c ha hb hc
        have hab : a.val ≠ b.val := fun h => h111.1 (by omega)
        have hbc : b.val ≠ c.val := fun h => h111.2.1 (by omega)
        have hac : a.val ≠ c.val := fun h => h111.2.2 (by omega)
        simp [turan3Graph, turan3Part, ha, hb, hc, htok, hab, hbc, hac]
      have h1 : (sumNat fun a : Fin (3 * m) => if a.val % 3 = pa.val then
                  sumNat fun b : Fin (3 * m) => if b.val % 3 = pb.val then
                    sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                      if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0 else 0) =
                (sumNat fun a : Fin (3 * m) => if a.val % 3 = pa.val then
                  sumNat fun b : Fin (3 * m) => if b.val % 3 = pb.val then
                    sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then 1 else 0 else 0 else 0) := by
        apply sumNat_congr; intro a
        by_cases ha : a.val % 3 = pa.val
        · rw [if_pos ha, if_pos ha]
          apply sumNat_congr; intro b
          by_cases hb : b.val % 3 = pb.val
          · rw [if_pos hb, if_pos hb]
            apply sumNat_congr; intro c
            by_cases hc : c.val % 3 = pc.val
            · rw [if_pos hc, if_pos hc, hev a b c ha hb hc]; rfl
            · rw [if_neg hc, if_neg hc]
          · rw [if_neg hb, if_neg hb]
        · rw [if_neg ha, if_neg ha]
      rw [h1]
      simp only [countMod3]
      have hmid : ∀ a : Fin (3 * m),
          (if a.val % 3 = pa.val then sumNat (fun b : Fin (3 * m) => if b.val % 3 = pb.val then m else 0) else 0) =
          (if a.val % 3 = pa.val then 1 else 0) * (m * m) := by
        intro a
        have hb : sumNat (fun b : Fin (3 * m) => if b.val % 3 = pb.val then m else 0) = m * m := by
          have : (fun b : Fin (3 * m) => if b.val % 3 = pb.val then m else 0) =
                 (fun b : Fin (3 * m) => (if b.val % 3 = pb.val then 1 else 0) * m) := by
            funext b; by_cases h : b.val % 3 = pb.val <;> simp [h]
          rw [this, sumNat_mul_right, countMod3]
        by_cases ha : a.val % 3 = pa.val <;> simp [ha, hb]
      rw [sumNat_congr hmid, sumNat_mul_right, countMod3, ← Nat.mul_assoc]
    · simp only [h111, ↓reduceIte]
      by_cases h21a : pa.val = pb.val ∧ pc.val = (pa.val + 1) % 3
      · have h21 : (pa.val = pb.val ∧ pc.val = (pa.val + 1) % 3) ∨
                   (pa.val = pc.val ∧ pb.val = (pa.val + 1) % 3) ∨
                   (pb.val = pc.val ∧ pa.val = (pb.val + 1) % 3) := Or.inl h21a
        simp only [h21, ↓reduceIte]
        have htok : turan3TripleOk pa.val pb.val pc.val = true := by
          simp [turan3TripleOk, h21a.1, h21a.2]
        have hpc_ne : pa.val ≠ pc.val := by have := pa.isLt; omega
        have hstep : (sumNat fun a : Fin (3 * m) => if a.val % 3 = pa.val then
            sumNat fun b : Fin (3 * m) => if b.val % 3 = pb.val then
              sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0 else 0) =
            sumNat (fun a : Fin (3 * m) => (if a.val % 3 = pa.val then 1 else 0) * ((m - 1) * m)) := by
          apply sumNat_congr; intro a
          by_cases ha : a.val % 3 = pa.val
          · simp only [ha, ↓reduceIte, Nat.one_mul]
            have hb_rw : ∀ b : Fin (3 * m),
                (if b.val % 3 = pb.val then
                  sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                    if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0) =
                (if b.val % 3 = pa.val ∧ a ≠ b then 1 else 0) * m := by
              intro b
              by_cases hb : b.val % 3 = pb.val
              · simp only [hb, ↓reduceIte]
                by_cases hab : a = b
                · subst hab
                  have h0 : ∀ c : Fin (3 * m), (if c.val % 3 = pc.val then if (turan3Graph m).edge a a c = true then 1 else 0 else 0) = 0 := by
                    intro c; by_cases hc : c.val % 3 = pc.val <;> simp [hc, turan3Graph]
                  rw [sumNat_congr h0, sumNat_zero]; simp
                · have hba : pb.val = pa.val := h21a.1.symm
                  have hcond : pb.val = pa.val ∧ a ≠ b := ⟨hba, hab⟩
                  rw [if_pos hcond, Nat.one_mul]
                  have hc_rw : ∀ c : Fin (3 * m),
                      (if c.val % 3 = pc.val then if (turan3Graph m).edge a b c = true then 1 else 0 else 0) =
                      (if c.val % 3 = pc.val then 1 else 0) := by
                    intro c
                    by_cases hc : c.val % 3 = pc.val
                    · simp only [hc, ↓reduceIte]
                      have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
                      have hacv : a.val ≠ c.val := fun h => hpc_ne (by omega)
                      have hbcv : b.val ≠ c.val := fun h => hpc_ne (by omega)
                      simp [turan3Graph, turan3Part, ha, hb, hc, htok, habv, hacv, hbcv]
                    · simp [hc]
                  rw [sumNat_congr hc_rw, countMod3]
              · have hba : ¬ (b.val % 3 = pa.val ∧ a ≠ b) := fun h => hb (by omega)
                simp [hb, hba]
            rw [sumNat_congr hb_rw, sumNat_mul_right, countMod3Ne m pa a ha]
          · simp [ha]
        rw [hstep, sumNat_mul_right, countMod3, Nat.mul_assoc]
      · by_cases h21b : pa.val = pc.val ∧ pb.val = (pa.val + 1) % 3
        · have h21 : (pa.val = pb.val ∧ pc.val = (pa.val + 1) % 3) ∨
                     (pa.val = pc.val ∧ pb.val = (pa.val + 1) % 3) ∨
                     (pb.val = pc.val ∧ pa.val = (pb.val + 1) % 3) := Or.inr (Or.inl h21b)
          simp only [h21, ↓reduceIte]
          have htok : turan3TripleOk pa.val pb.val pc.val = true := by
            simp [turan3TripleOk, h21b.1, h21b.2]
          have hpb_ne : pa.val ≠ pb.val := by have := pa.isLt; omega
          have hstep : (sumNat fun a : Fin (3 * m) => if a.val % 3 = pa.val then
              sumNat fun b : Fin (3 * m) => if b.val % 3 = pb.val then
                sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                  if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0 else 0) =
              sumNat (fun a : Fin (3 * m) => (if a.val % 3 = pa.val then 1 else 0) * (m * (m - 1))) := by
            apply sumNat_congr; intro a
            by_cases ha : a.val % 3 = pa.val
            · simp only [ha, ↓reduceIte, Nat.one_mul]
              have hb_rw : ∀ b : Fin (3 * m),
                  (if b.val % 3 = pb.val then
                    sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                      if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0) =
                  (if b.val % 3 = pb.val then 1 else 0) * (m - 1) := by
                intro b
                by_cases hb : b.val % 3 = pb.val
                · simp only [hb, ↓reduceIte, Nat.one_mul]
                  have hc_rw : ∀ c : Fin (3 * m),
                      (if c.val % 3 = pc.val then if (turan3Graph m).edge a b c = true then 1 else 0 else 0) =
                      (if c.val % 3 = pa.val ∧ a ≠ c then 1 else 0) := by
                    intro c
                    by_cases hc : c.val % 3 = pc.val
                    · have hca : c.val % 3 = pa.val := by omega
                      by_cases hac : a = c
                      · subst hac; simp [hc, turan3Graph]
                      · have hcond : c.val % 3 = pa.val ∧ a ≠ c := ⟨hca, hac⟩
                        rw [if_pos hc, if_pos hcond]
                        have habv : (a.val != b.val) = true := bne_iff_ne.mpr (fun h => hpb_ne (by omega))
                        have hacv : (a.val != c.val) = true := bne_iff_ne.mpr (fun h => hac (Fin.ext h))
                        have hbcv : (b.val != c.val) = true := bne_iff_ne.mpr (fun h => hpb_ne (by omega))
                        simp [turan3Graph, turan3Part, ha, hb, hc, htok, habv, hacv, hbcv]
                    · have hca : ¬ (c.val % 3 = pa.val ∧ a ≠ c) := fun h => hc (by omega)
                      simp [hc, hca]
                  rw [sumNat_congr hc_rw, countMod3Ne m pa a ha]
                · simp [hb]
              rw [sumNat_congr hb_rw, sumNat_mul_right, countMod3]
            · simp [ha]
          rw [hstep, sumNat_mul_right, countMod3]
          calc m * (m * (m - 1)) = m * m * (m - 1) := (Nat.mul_assoc m m (m - 1)).symm
            _ = m * (m - 1) * m := Nat.mul_right_comm m m (m - 1)
        · by_cases h21c : pb.val = pc.val ∧ pa.val = (pb.val + 1) % 3
          · have h21 : (pa.val = pb.val ∧ pc.val = (pa.val + 1) % 3) ∨
                       (pa.val = pc.val ∧ pb.val = (pa.val + 1) % 3) ∨
                       (pb.val = pc.val ∧ pa.val = (pb.val + 1) % 3) := Or.inr (Or.inr h21c)
            simp only [h21, ↓reduceIte]
            have htok : turan3TripleOk pa.val pb.val pc.val = true := by
              simp [turan3TripleOk, h21c.1, h21c.2]
            have hpa_ne : pa.val ≠ pb.val := by have := pb.isLt; omega
            have hstep : (sumNat fun a : Fin (3 * m) => if a.val % 3 = pa.val then
                sumNat fun b : Fin (3 * m) => if b.val % 3 = pb.val then
                  sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                    if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0 else 0) =
                sumNat (fun a : Fin (3 * m) => (if a.val % 3 = pa.val then 1 else 0) * (m * (m - 1))) := by
              apply sumNat_congr; intro a
              by_cases ha : a.val % 3 = pa.val
              · simp only [ha, ↓reduceIte, Nat.one_mul]
                have hb_rw : ∀ b : Fin (3 * m),
                    (if b.val % 3 = pb.val then
                      sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                        if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0) =
                    (if b.val % 3 = pb.val then 1 else 0) * (m - 1) := by
                  intro b
                  by_cases hb : b.val % 3 = pb.val
                  · simp only [hb, ↓reduceIte, Nat.one_mul]
                    have hc_rw : ∀ c : Fin (3 * m),
                        (if c.val % 3 = pc.val then if (turan3Graph m).edge a b c = true then 1 else 0 else 0) =
                        (if c.val % 3 = pb.val ∧ b ≠ c then 1 else 0) := by
                      intro c
                      by_cases hc : c.val % 3 = pc.val
                      · have hcb : c.val % 3 = pb.val := by omega
                        by_cases hbc : b = c
                        · subst hbc; simp [hc, turan3Graph]
                        · have hcond : c.val % 3 = pb.val ∧ b ≠ c := ⟨hcb, hbc⟩
                          rw [if_pos hc, if_pos hcond]
                          have habv : (a.val != b.val) = true := bne_iff_ne.mpr (fun h => hpa_ne (by omega))
                          have hbcv : (b.val != c.val) = true := bne_iff_ne.mpr (fun h => hbc (Fin.ext h))
                          have hacv : (a.val != c.val) = true := bne_iff_ne.mpr (fun h => hpa_ne (by omega))
                          simp [turan3Graph, turan3Part, ha, hb, hc, htok, habv, hacv, hbcv]
                      · have hcb : ¬ (c.val % 3 = pb.val ∧ b ≠ c) := fun h => hc (by omega)
                        simp [hc, hcb]
                    rw [sumNat_congr hc_rw, countMod3Ne m pb b hb]
                  · simp [hb]
                rw [sumNat_congr hb_rw, sumNat_mul_right, countMod3]
              · simp [ha]
            rw [hstep, sumNat_mul_right, countMod3]
            calc m * (m * (m - 1)) = m * m * (m - 1) := (Nat.mul_assoc m m (m - 1)).symm
              _ = m * (m - 1) * m := Nat.mul_right_comm m m (m - 1)
          · have hnone : ¬ ((pa.val = pb.val ∧ pc.val = (pa.val + 1) % 3) ∨
                            (pa.val = pc.val ∧ pb.val = (pa.val + 1) % 3) ∨
                            (pb.val = pc.val ∧ pa.val = (pb.val + 1) % 3)) := by
              rintro (h | h | h)
              · exact h21a h
              · exact h21b h
              · exact h21c h
            simp only [hnone, ↓reduceIte]
            have htok : turan3TripleOk pa.val pb.val pc.val = false := by
              unfold turan3TripleOk
              have h1 : ((pa.val != pb.val) && (pb.val != pc.val) && (pa.val != pc.val)) = false := by
                cases hbt : ((pa.val != pb.val) && (pb.val != pc.val) && (pa.val != pc.val)) with
                | false => rfl
                | true =>
                  simp only [Bool.and_eq_true, bne_iff_ne] at hbt
                  exact False.elim (h111 ⟨hbt.1.1, hbt.1.2, hbt.2⟩)
              have h2 : ((pa.val == pb.val) && (pc.val == (pa.val + 1) % 3)) = false := by
                cases hbt : ((pa.val == pb.val) && (pc.val == (pa.val + 1) % 3)) with
                | false => rfl
                | true =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hbt
                  exact False.elim (h21a hbt)
              have h3 : ((pa.val == pc.val) && (pb.val == (pa.val + 1) % 3)) = false := by
                cases hbt : ((pa.val == pc.val) && (pb.val == (pa.val + 1) % 3)) with
                | false => rfl
                | true =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hbt
                  exact False.elim (h21b hbt)
              have h4 : ((pb.val == pc.val) && (pa.val == (pb.val + 1) % 3)) = false := by
                cases hbt : ((pb.val == pc.val) && (pa.val == (pb.val + 1) % 3)) with
                | false => rfl
                | true =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hbt
                  exact False.elim (h21c hbt)
              simp [h1, h2, h3, h4]
            have h0 : ∀ a : Fin (3 * m),
                (if a.val % 3 = pa.val then
                  sumNat fun b : Fin (3 * m) => if b.val % 3 = pb.val then
                    sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                      if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0 else 0) = 0 := by
              intro a; by_cases ha : a.val % 3 = pa.val
              · rw [if_pos ha]
                refine Eq.trans ?_ (sumNat_zero (k := 3 * m))
                apply sumNat_congr; intro b
                by_cases hb : b.val % 3 = pb.val
                · rw [if_pos hb]
                  refine Eq.trans ?_ (sumNat_zero (k := 3 * m))
                  apply sumNat_congr; intro c
                  by_cases hc : c.val % 3 = pc.val
                  · rw [if_pos hc]; simp [turan3Graph, turan3Part, ha, hb, hc, htok]
                  · simp [hc]
                · simp [hb]
              · simp [ha]
            rw [sumNat_congr h0, sumNat_zero]
  -- Split all three vertex sums mod 3
  rw [sumNat_split_mod3]
  have h1 : ∀ pa : Fin 3,
      (sumNat fun a : Fin (3 * m) => if a.val % 3 = pa.val then
        sumNat fun b : Fin (3 * m) => sumNat fun c : Fin (3 * m) =>
          if (turan3Graph m).edge a b c = true then 1 else 0 else 0) =
      sumNat fun pb : Fin 3 => sumNat fun pc : Fin 3 =>
        sumNat fun a : Fin (3 * m) => if a.val % 3 = pa.val then
          sumNat fun b : Fin (3 * m) => if b.val % 3 = pb.val then
            sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
              if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0 else 0 := by
    intro pa
    have hinner : ∀ a : Fin (3 * m),
        (if a.val % 3 = pa.val then
          sumNat fun b : Fin (3 * m) => sumNat fun c : Fin (3 * m) =>
            if (turan3Graph m).edge a b c = true then 1 else 0 else 0) =
        sumNat fun pb : Fin 3 => sumNat fun pc : Fin 3 =>
          if a.val % 3 = pa.val then
            sumNat fun b : Fin (3 * m) => if b.val % 3 = pb.val then
              sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0 else 0 := by
      intro a
      by_cases ha : a.val % 3 = pa.val
      · simp only [ha, ↓reduceIte]
        rw [sumNat_split_mod3]
        apply sumNat_congr; intro pb
        have hb : ∀ b : Fin (3 * m),
            (if b.val % 3 = pb.val then
              sumNat fun c : Fin (3 * m) => if (turan3Graph m).edge a b c = true then 1 else 0 else 0) =
            sumNat fun pc : Fin 3 =>
              if b.val % 3 = pb.val then
                sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
                  if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0 := by
          intro b
          by_cases hbm : b.val % 3 = pb.val
          · simp only [hbm, ↓reduceIte]; exact sumNat_split_mod3 _
          · simp only [hbm, ↓reduceIte, sumNat_zero]
        rw [sumNat_congr hb, sumNat_swap]
      · simp only [ha, ↓reduceIte, sumNat_zero]
    rw [sumNat_congr hinner, sumNat_swap]
    apply sumNat_congr; intro pb
    exact sumNat_swap _
  rw [sumNat_congr h1]
  have h2 : (sumNat fun pa : Fin 3 => sumNat fun pb : Fin 3 => sumNat fun pc : Fin 3 =>
      sumNat fun a : Fin (3 * m) => if a.val % 3 = pa.val then
        sumNat fun b : Fin (3 * m) => if b.val % 3 = pb.val then
          sumNat fun c : Fin (3 * m) => if c.val % 3 = pc.val then
            if (turan3Graph m).edge a b c = true then 1 else 0 else 0 else 0 else 0) =
      sumNat fun pa : Fin 3 => sumNat fun pb : Fin 3 => sumNat fun pc : Fin 3 =>
        if pa.val ≠ pb.val ∧ pb.val ≠ pc.val ∧ pa.val ≠ pc.val then m * m * m
        else if (pa.val = pb.val ∧ pc.val = (pa.val + 1) % 3) ∨
                (pa.val = pc.val ∧ pb.val = (pa.val + 1) % 3) ∨
                (pb.val = pc.val ∧ pa.val = (pb.val + 1) % 3) then m * (m - 1) * m
        else 0 :=
    sumNat_congr fun pa => sumNat_congr fun pb => sumNat_congr fun pc => hpart pa pb pc
  rw [h2]
  -- Evaluate the 27-term finite sum over `Fin 3 × Fin 3 × Fin 3` cleanly!
  have hfin3 : ∀ f : Fin 3 → Nat, sumNat f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
    intro f
    change 0 + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ = _
    omega
  simp only [hfin3]
  have hp3 : m ^ 3 = m * m * m := by simp [Nat.pow_succ]
  have h9 : 9 * m * (m - 1) * m = 9 * (m * (m - 1) * m) := by
    rw [Nat.mul_assoc 9 m (m - 1), Nat.mul_assoc 9 (m * (m - 1)) m]
  rw [hp3, h9]
  simp only [show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 2 by decide,
    show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 0 by decide,
    ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false, and_true, true_and,
    or_self, or_false, false_or]
  omega

/-- THEOREM 1A(ii): Exact closed-form unordered edge count of Turán's 1941 3-graph for ALL `m : Nat`! -/
theorem turan3Graph_edgeCount (m : Nat) :
    edgeCount (turan3Graph m) = m ^ 3 + 3 * (m * (m - 1) / 2) * m := by
  have heven : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
    have hmod : (m * (m - 1)) % 2 = 0 := by
      cases m with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases h with h0 | h1
        · have hk : k = 2 * (k / 2) := by omega
          rw [hk, Nat.mul_comm _ (2 * (k / 2)), Nat.mul_assoc]
          exact Nat.mul_mod_right 2 _
        · have hk : k + 1 = 2 * ((k + 1) / 2) := by omega
          rw [hk, Nat.mul_assoc]
          exact Nat.mul_mod_right 2 _
    omega
  have hord := turan3Graph_orderedEdgeCount m
  rw [orderedEdgeCount_eq_six_mul_edgeCount] at hord
  have hrhs : 6 * (m ^ 3 + 3 * (m * (m - 1) / 2) * m) = 6 * m ^ 3 + 9 * m * (m - 1) * m := by
    calc 6 * (m ^ 3 + 3 * (m * (m - 1) / 2) * m)
        = 6 * m ^ 3 + 6 * (3 * (m * (m - 1) / 2) * m) := Nat.mul_add _ _ _
      _ = 6 * m ^ 3 + 9 * (2 * (m * (m - 1) / 2)) * m := by
          have : 6 * (3 * (m * (m - 1) / 2) * m) = 9 * (2 * (m * (m - 1) / 2)) * m := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
          rw [this]
      _ = 6 * m ^ 3 + 9 * (m * (m - 1)) * m := by rw [heven]
      _ = 6 * m ^ 3 + 9 * m * (m - 1) * m := by rw [Nat.mul_assoc 9 m (m - 1)]
  omega

/-- THEOREM 1A(iii) (Exact Margin Identity):
    For ALL `m ≥ 1`, `9 * (6 * edgeCount (turan3Graph m))` strictly exceeds `5 * (3m)(3m-1)(3m-2)`
    by the exact positive surplus `6 * m * (9 * m - 5)`! -/
theorem turan3Graph_density_strict_5over9 (m : Nat) (hm : 1 ≤ m) :
    9 * (6 * edgeCount (turan3Graph m)) =
      5 * (3 * m * (3 * m - 1) * (3 * m - 2)) + 6 * m * (9 * m - 5) := by
  have hord := turan3Graph_orderedEdgeCount m
  rw [orderedEdgeCount_eq_six_mul_edgeCount] at hord
  rw [hord]
  cases m with
  | zero => omega
  | succ k =>
    have hs1 : k + 1 - 1 = k := by omega
    have hs2 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    have hs3 : 3 * (k + 1) - 2 = 3 * k + 1 := by omega
    have hs4 : 9 * (k + 1) - 5 = 9 * k + 4 := by omega
    rw [hs1, hs2, hs3, hs4]
    have hp3 : (k + 1) ^ 3 = (k + 1) * (k + 1) * (k + 1) := by simp [Nat.pow_succ]
    rw [hp3]
    -- Pure polynomial identity in k : Nat (zero subtraction!)
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    have c1 : k * (k * k) = k * k * k := (Nat.mul_assoc k k k).symm
    have c2 : 3 * k * (3 * k) = 9 * (k * k) := by
      rw [Nat.mul_assoc 3 k (3 * k), Nat.mul_left_comm k 3 k, ← Nat.mul_assoc 3 3 (k * k)]
    have c3 : 3 * k * (3 * k) * (3 * k) = 27 * (k * k * k) := by
      rw [c2, Nat.mul_assoc 9 (k * k) (3 * k), Nat.mul_left_comm (k * k) 3 k, ← Nat.mul_assoc 9 3]
    -- Expand systematically via normalized monomials `k^3, k^2, k, 1`
    have hlhs : 9 * (6 * ((k + 1) * (k + 1) * (k + 1)) + 9 * (k + 1) * k * (k + 1)) =
        135 * (k * k * k) + 324 * (k * k) + 243 * k + 54 := by
      have hA : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
      have hB : (k + 1) * k * (k + 1) = k * k * k + 2 * (k * k) + k := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        have : k * (k * k) = k * k * k := (Nat.mul_assoc k k k).symm
        omega
      rw [hA, Nat.mul_assoc 9 (k + 1) k, Nat.mul_assoc 9 ((k + 1) * k) (k + 1), hB]
      omega
    have hrhs : 5 * (3 * (k + 1) * (3 * k + 2) * (3 * k + 1)) + 6 * (k + 1) * (9 * k + 4) =
        135 * (k * k * k) + 324 * (k * k) + 243 * k + 54 := by
      have hC : 3 * (k + 1) * (3 * k + 2) * (3 * k + 1) =
          27 * (k * k * k) + 54 * (k * k) + 33 * k + 6 := by
        have h1 : 3 * (k + 1) * (3 * k + 2) = 9 * (k * k) + 15 * k + 6 := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
          have : 3 * k * (3 * k) = 9 * (k * k) := c2
          omega
        rw [h1]
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        have t1 : 9 * (k * k) * (3 * k) = 27 * (k * k * k) := by
          rw [Nat.mul_assoc 9 (k * k) (3 * k), Nat.mul_left_comm (k * k) 3 k, ← Nat.mul_assoc 9 3]
        have t2 : 15 * k * (3 * k) = 45 * (k * k) := by
          rw [Nat.mul_assoc 15 k (3 * k), Nat.mul_left_comm k 3 k, ← Nat.mul_assoc 15 3]
        omega
      have hD : 6 * (k + 1) * (9 * k + 4) = 54 * (k * k) + 78 * k + 24 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        have t3 : 6 * k * (9 * k) = 54 * (k * k) := by
          rw [Nat.mul_assoc 6 k (9 * k), Nat.mul_left_comm k 9 k, ← Nat.mul_assoc 6 9]
        omega
      rw [hC, hD]
      omega
    -- Rewrite original goal via hlhs and hrhs
    have hlhs0 : 9 * (6 * ((k + 1) * (k + 1) * (k + 1)) + 9 * (k + 1) * k * (k + 1)) =
                 5 * (3 * (k + 1) * (3 * k + 2) * (3 * k + 1)) + 6 * (k + 1) * (9 * k + 4) := by
      rw [hlhs, hrhs]
    -- Note we expanded the goal earlier; re-prove directly without prior simp!
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at hlhs0
    exact hlhs0

/-- THEOREM 1A(iv) — TURÁN'S 1941 LOWER BOUND `π(K_4^{(3)}) ≥ 5/9` (End-to-End Pure Lean 4 Init!):
    For EVERY `m ≥ 1`, `turan3Graph m` is a `K_4^{(3)}`-free 3-graph on `3*m` vertices with
    exact edge density `edgeCount / C(3m, 3) ≥ 5/9` (strictly `> 5/9` and converging to `5/9`). -/
theorem turan3Graph_density_ge_5over9 (m : Nat) (hm : 1 ≤ m) :
    9 * (6 * edgeCount (turan3Graph m)) ≥ 5 * (3 * m * (3 * m - 1) * (3 * m - 2)) := by
  have h := turan3Graph_density_strict_5over9 m hm
  omega

-- ============================================================================
-- 4. THEOREM 1B — Finite Induced-Subgraph Averaging & Flag Cauchy-Schwarz Bridge
-- ============================================================================

/-- All ordered injective `k`-lists of vertices in `Fin n` (exact length `fallingFact n k`). -/
def injLists (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 =>
    (injLists n k).flatMap fun l =>
      ((finList n).filter (fun v => decide (v ∉ l))).map (fun v => l ++ [v])

/-- All ordered injective `k`-lists in `Fin n` disjoint from root list `θ`. -/
def extLists (n k : Nat) (θ : List (Fin n)) : List (List (Fin n)) :=
  (injLists n k).filter (fun A => A.all (fun v => decide (v ∉ θ)))

theorem injLists_mem_iff (n k : Nat) (l : List (Fin n)) :
    l ∈ injLists n k ↔ l.length = k ∧ l.Nodup := by
  induction k generalizing l with
  | zero =>
    simp only [injLists, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, List.nodup_nil⟩
    · rintro ⟨hlen, _⟩; cases l with | nil => rfl | cons _ _ => simp at hlen
  | succ m ih =>
    simp only [injLists, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨pre, hpre, v, ⟨_, hvnot⟩, rfl⟩
      have hp := (ih pre).mp hpre
      refine ⟨by simp [hp.1], list_nodup_append_iff.mpr ⟨hp.2, nodup_singleton v, ?_⟩⟩
      intro x hx hxv
      have hxeq : x = v := List.mem_singleton.mp hxv
      exact hvnot (hxeq ▸ hx)
    · rintro ⟨hlen, hnd⟩
      have hne : l ≠ [] := fun h => by subst h; simp at hlen
      have hsplit : ∃ pre v, l = pre ++ [v] := by
        cases hrev : l.reverse with
        | nil =>
          have : l = [] := by
            have := congrArg List.reverse hrev
            simpa using this
          exact False.elim (hne this)
        | cons v rest =>
          refine ⟨rest.reverse, v, ?_⟩
          have := congrArg List.reverse hrev
          simpa [List.reverse_cons] using this
      rcases hsplit with ⟨pre, v, rfl⟩
      have hnd' := list_nodup_append_iff.mp hnd
      have hplen : pre.length = m := by simp at hlen; omega
      have hvnot : v ∉ pre := fun hm => hnd'.2.2 v hm (List.mem_singleton.mpr rfl)
      exact ⟨pre, (ih pre).mpr ⟨hplen, hnd'.1⟩, v, ⟨mem_finList v, hvnot⟩, rfl⟩

theorem injLists_nodup (n k : Nat) : (injLists n k).Nodup := by
  induction k with
  | zero => exact nodup_singleton []
  | succ m ih =>
    simp only [injLists]
    refine list_nodup_flatMap ih ?_ ?_
    · intro l _
      refine list_nodup_map_inj (fun v => l ++ [v]) ?_ (list_nodup_filter _ (finList_nodup n))
      intro a b h
      have htail := List.append_cancel_left h
      exact List.cons.inj htail |>.1
    · intro l1 hl1 l2 hl2 hne z hz1 hz2
      rcases List.mem_map.mp hz1 with ⟨v1, _, rfl⟩
      rcases List.mem_map.mp hz2 with ⟨v2, _, heq⟩
      have hlen1 := ((injLists_mem_iff n m l1).mp hl1).1
      have hlen2 := ((injLists_mem_iff n m l2).mp hl2).1
      have hl_eq : l1 = l2 := by
        have ht := congrArg (List.take m) heq
        rw [List.take_left' hlen1, List.take_left' hlen2] at ht
        exact ht.symm
      exact hne hl_eq

theorem injLists_length (n k : Nat) : (injLists n k).length = fallingFact n k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [injLists, fallingFact]
    have hsum : ((injLists n m).flatMap fun l =>
        ((finList n).filter (fun v => decide (v ∉ l))).map (fun v => l ++ [v])).length =
        sumListNat (injLists n m) (fun l => (((finList n).filter (fun v => decide (v ∉ l))).map (fun v => l ++ [v])).length) := by
      have aux : ∀ {α β : Type} (L : List α) (g : α → List β),
          (L.flatMap g).length = sumListNat L (fun x => (g x).length) := by
        intro _ _ L g
        induction L with
        | nil => rfl
        | cons x xs ihx => simp [List.flatMap_cons, List.length_append, sumListNat, ihx]
      exact aux _ _
    rw [hsum]
    have hconst : ∀ l ∈ injLists n m,
        (((finList n).filter (fun v => decide (v ∉ l))).map (fun v => l ++ [v])).length = n - m := by
      intro l hl
      have hlp := (injLists_mem_iff n m l).mp hl
      rw [List.length_map, length_filter_not_mem (finList n) (finList_nodup n) l hlp.2 (fun x _ => mem_finList x),
          finList_length, hlp.1]
    rw [sumListNat_congr hconst, sumListNat_const, ih]

theorem extLists_mem_iff (n k : Nat) (θ A : List (Fin n)) :
    A ∈ extLists n k θ ↔ A.length = k ∧ A.Nodup ∧ (∀ v ∈ A, v ∉ θ) := by
  simp only [extLists, List.mem_filter, injLists_mem_iff, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hl, hnd⟩, hdisj⟩; exact ⟨hl, hnd, hdisj⟩
  · rintro ⟨hl, hnd, hdisj⟩; exact ⟨⟨hl, hnd⟩, hdisj⟩

theorem extLists_nodup (n k : Nat) (θ : List (Fin n)) : (extLists n k θ).Nodup :=
  list_nodup_filter _ (injLists_nodup n k)

/-- Exact prefix-suffix decomposition of `injLists n (a + b)` into `(θ, A)` pairs! -/
theorem sumListInt_injLists_add (n a b : Nat) (F : List (Fin n) → Int) :
    sumListInt (injLists n (a + b)) F =
    sumListInt (injLists n a) (fun θ => sumListInt (extLists n b θ) (fun A => F (θ ++ A))) := by
  let Lpairs := (injLists n a).flatMap (fun θ => (extLists n b θ).map (fun A => (θ, A)))
  have hnd_pairs : Lpairs.Nodup := by
    refine list_nodup_flatMap (injLists_nodup n a) ?_ ?_
    · intro θ _
      exact list_nodup_map_inj (fun A => (θ, A)) (fun x y h => (Prod.mk.inj h).2) (extLists_nodup n b θ)
    · intro θ1 _ θ2 _ hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨A1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨A2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hmem_pairs : ∀ p : List (Fin n) × List (Fin n),
      p ∈ Lpairs ↔ p.1.length = a ∧ p.1.Nodup ∧ p.2.length = b ∧ p.2.Nodup ∧ (∀ v ∈ p.2, v ∉ p.1) := by
    intro ⟨θ, A⟩
    simp only [Lpairs, List.mem_flatMap, List.mem_map, injLists_mem_iff, extLists_mem_iff]
    constructor
    · rintro ⟨θ', ⟨hl1, hnd1⟩, A', ⟨hl2, hnd2, hdisj⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨hl1, hnd1, hl2, hnd2, hdisj⟩
    · rintro ⟨hl1, hnd1, hl2, hnd2, hdisj⟩
      exact ⟨θ, ⟨hl1, hnd1⟩, A, ⟨hl2, hnd2, hdisj⟩, rfl⟩
  have hbij := sumListInt_bij Lpairs (injLists n (a + b)) hnd_pairs (injLists_nodup n (a + b))
    (fun p => p.1 ++ p.2) (fun l => (l.take a, l.drop a))
    (by
      intro p hp
      have hm := (hmem_pairs p).mp hp
      refine (injLists_mem_iff n (a + b) (p.1 ++ p.2)).mpr ⟨by simp [hm.1, hm.2.2.1], ?_⟩
      exact list_nodup_append_iff.mpr ⟨hm.2.1, hm.2.2.2.1, fun x hx1 hx2 => hm.2.2.2.2 x hx2 hx1⟩)
    (by
      intro l hl
      have hm := (injLists_mem_iff n (a + b) l).mp hl
      have htd : l.take a ++ l.drop a = l := List.take_append_drop a l
      have hnd' := list_nodup_append_iff.mp (htd ▸ hm.2)
      refine (hmem_pairs (l.take a, l.drop a)).mpr
        ⟨by simp [hm.1], hnd'.1, by simp [hm.1], hnd'.2.1,
         fun v hv hm1 => hnd'.2.2 v hm1 hv⟩)
    (by
      intro ⟨θ, A⟩ hp
      have hm := (hmem_pairs (θ, A)).mp hp
      simp [List.take_left' hm.1, List.drop_left' hm.1])
    (by intro l _; exact List.take_append_drop a l)
    F
  rw [← hbij]
  simp only [Lpairs, sumListInt_flatMap, sumListInt_map]

theorem sumListNat_injLists_add (n a b : Nat) (F : List (Fin n) → Nat) :
    sumListNat (injLists n (a + b)) F =
    sumListNat (injLists n a) (fun θ => sumListNat (extLists n b θ) (fun A => F (θ ++ A))) := by
  have h := sumListInt_injLists_add n a b (fun l => (F l : Int))
  rw [← sumListInt_cast_nat] at h
  have hrhs : sumListInt (injLists n a) (fun θ => sumListInt (extLists n b θ) (fun A => (F (θ ++ A) : Int))) =
              ((sumListNat (injLists n a) (fun θ => sumListNat (extLists n b θ) (fun A => F (θ ++ A))) : Nat) : Int) := by
    rw [sumListInt_cast_nat]
    apply sumListInt_congr; intro θ _
    rw [sumListInt_cast_nat]
  rw [hrhs] at h
  exact Int.ofNat.inj h

theorem extLists_length (n k : Nat) (θ : List (Fin n)) (hθ : θ.Nodup) :
    (extLists n k θ).length = fallingFact (n - θ.length) k := by
  induction k generalizing θ with
  | zero => simp [extLists, injLists, fallingFact, List.filter_cons]
  | succ r ih =>
    let Lext := (extLists n r θ).flatMap fun A =>
      ((finList n).filter (fun v => decide (v ∉ θ ++ A))).map (fun v => A ++ [v])
    have hnd_Lext : Lext.Nodup := by
      refine list_nodup_flatMap (extLists_nodup n r θ) ?_ ?_
      · intro A _
        refine list_nodup_map_inj (fun v => A ++ [v]) ?_ (list_nodup_filter _ (finList_nodup n))
        intro x y h; exact (List.cons.inj (List.append_cancel_left h)).1
      · intro A1 hA1 A2 hA2 hne z hz1 hz2
        rcases List.mem_map.mp hz1 with ⟨v1, _, rfl⟩
        rcases List.mem_map.mp hz2 with ⟨v2, _, heq⟩
        have hl1 := ((extLists_mem_iff n r θ A1).mp hA1).1
        have hl2 := ((extLists_mem_iff n r θ A2).mp hA2).1
        have ht := congrArg (List.take r) heq
        rw [List.take_left' hl1, List.take_left' hl2] at ht
        exact hne ht.symm
    have hmem_Lext : ∀ B, B ∈ Lext ↔ B ∈ extLists n (r + 1) θ := by
      intro B
      simp only [Lext, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
        extLists_mem_iff, List.mem_append, not_or]
      constructor
      · rintro ⟨A, ⟨hlA, hndA, hdisjA⟩, v, ⟨_, hvθ, hvA⟩, rfl⟩
        refine ⟨by simp [hlA], list_nodup_append_iff.mpr ⟨hndA, nodup_singleton v, ?_⟩, ?_⟩
        · intro x hx hxv; exact hvA (List.mem_singleton.mp hxv ▸ hx)
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hdisjA x hx1
          · exact (List.mem_singleton.mp hx2) ▸ hvθ
      · rintro ⟨hlB, hndB, hdisjB⟩
        have hne : B ≠ [] := fun h => by subst h; simp at hlB
        have hsp : ∃ A v, B = A ++ [v] := by
          cases hrev : B.reverse with
          | nil =>
            have : B = [] := by have := congrArg List.reverse hrev; simpa using this
            exact False.elim (hne this)
          | cons v rest =>
            refine ⟨rest.reverse, v, ?_⟩
            have := congrArg List.reverse hrev; simpa [List.reverse_cons] using this
        rcases hsp with ⟨A, v, rfl⟩
        have hnd' := list_nodup_append_iff.mp hndB
        have hlA : A.length = r := by simp at hlB; omega
        have hvA : v ∉ A := fun hm => hnd'.2.2 v hm (List.mem_singleton.mpr rfl)
        have hvθ : v ∉ θ := hdisjB v (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
        have hdisjA : ∀ x ∈ A, x ∉ θ := fun x hx => hdisjB x (List.mem_append.mpr (Or.inl hx))
        exact ⟨A, ⟨hlA, hnd'.1, hdisjA⟩, v, ⟨mem_finList v, hvθ, hvA⟩, rfl⟩
    have hsum_eq := sumListNat_bij Lext (extLists n (r + 1) θ) hnd_Lext (extLists_nodup n (r + 1) θ)
      id id (fun x hx => (hmem_Lext x).mp hx) (fun y hy => (hmem_Lext y).mpr hy)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => 1)
    simp only [id_eq, sumListNat_const, Nat.mul_one] at hsum_eq
    rw [← hsum_eq, fallingFact]
    have hfl : Lext.length = sumListNat (extLists n r θ)
        (fun A => ((finList n).filter (fun v => decide (v ∉ θ ++ A))).length) := by
      have aux : ∀ {α β : Type} (L : List α) (g : α → List β),
          (L.flatMap g).length = sumListNat L (fun x => (g x).length) := by
        intro _ _ L g
        induction L with
        | nil => rfl
        | cons x xs ihx => simp [List.flatMap_cons, List.length_append, sumListNat, ihx]
      rw [aux]
      apply sumListNat_congr; intro A _; rw [List.length_map]
    rw [hfl]
    have hconst : ∀ A ∈ extLists n r θ,
        ((finList n).filter (fun v => decide (v ∉ θ ++ A))).length = (n - θ.length) - r := by
      intro A hA
      have hm := (extLists_mem_iff n r θ A).mp hA
      have hnd_u : (θ ++ A).Nodup :=
        list_nodup_append_iff.mpr ⟨hθ, hm.2.1, fun x hx1 hx2 => hm.2.2 x hx2 hx1⟩
      rw [length_filter_not_mem (finList n) (finList_nodup n) (θ ++ A) hnd_u (fun x _ => mem_finList x),
          finList_length, List.length_append, hm.1]
      omega
    rw [sumListNat_congr hconst, sumListNat_const, ih θ hθ]

/-- Swap positions `i` and `j` of a list `l` (no-op if either is out of bounds). -/
def swapIdx {α : Type u} (i j : Nat) (l : List α) : List α :=
  match l[i]?, l[j]? with
  | some xi, some xj => (l.set i xj).set j xi
  | _, _ => l

theorem swapIdx_length {α : Type u} (i j : Nat) (l : List α) :
    (swapIdx i j l).length = l.length := by
  unfold swapIdx
  cases l[i]? <;> cases l[j]? <;> simp

theorem swapIdx_getElem? {α : Type u} (i j : Nat) (l : List α)
    (hi : i < l.length) (hj : j < l.length) (k : Nat) :
    (swapIdx i j l)[k]? =
      if k = j then l[i]? else if k = i then l[j]? else l[k]? := by
  unfold swapIdx
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  dsimp only
  by_cases hkj : k = j
  · subst k
    rw [if_pos rfl, List.getElem?_set_self (by simp [hj])]
  · by_cases hki : k = i
    · subst k
      have hne : j ≠ i := fun h => hkj h.symm
      rw [List.getElem?_set_ne hne, List.getElem?_set_self hi]
      simp [hkj, List.getElem?_eq_getElem hj]
    · have hne1 : j ≠ k := fun h => hkj h.symm
      have hne2 : i ≠ k := fun h => hki h.symm
      rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]
      simp [hkj, hki]

theorem list_eq_of_getElem?_eq {α : Type u} : ∀ {l1 l2 : List α},
    l1.length = l2.length → (∀ k : Nat, l1[k]? = l2[k]?) → l1 = l2
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hget => by
    have h0 := hget 0; simp at h0
    subst h0
    apply congrArg (x :: ·)
    exact list_eq_of_getElem?_eq (by simp at hlen; omega) (fun k => hget (k + 1))

theorem swapIdx_invol {α : Type u} (i j : Nat) (l : List α)
    (hi : i < l.length) (hj : j < l.length) :
    swapIdx i j (swapIdx i j l) = l := by
  apply list_eq_of_getElem?_eq
  · simp [swapIdx_length]
  · intro k
    have hi' : i < (swapIdx i j l).length := by rw [swapIdx_length]; exact hi
    have hj' : j < (swapIdx i j l).length := by rw [swapIdx_length]; exact hj
    rw [swapIdx_getElem? i j (swapIdx i j l) hi' hj' k]
    by_cases hkj : k = j
    · subst k; rw [if_pos rfl, swapIdx_getElem? i j l hi hj i]
      by_cases hij : i = j <;> simp [hij]
    · rw [if_neg hkj]
      by_cases hki : k = i
      · subst k; rw [if_pos rfl, swapIdx_getElem? i j l hi hj j]; simp
      · rw [if_neg hki, swapIdx_getElem? i j l hi hj k, if_neg hkj, if_neg hki]

theorem list_nodup_iff_getElem?_inj {α : Type u} (l : List α) :
    l.Nodup ↔ ∀ p q : Nat, p < l.length → q < l.length → l[p]? = l[q]? → p = q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.length_cons, ih]
    constructor
    · rintro ⟨hx, hxs⟩ p q hp hq heq
      cases p with
      | zero =>
        cases q with
        | zero => rfl
        | succ q' =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at heq
          rw [List.getElem?_eq_getElem (by omega)] at heq
          have hxq : x = xs[q'] := Option.some.inj heq
          exact False.elim (hx (hxq ▸ List.getElem_mem (by omega)))
      | succ p' =>
        cases q with
        | zero =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at heq
          rw [List.getElem?_eq_getElem (by omega)] at heq
          have hxp : xs[p'] = x := Option.some.inj heq
          exact False.elim (hx (hxp ▸ List.getElem_mem (by omega)))
        | succ q' =>
          simp only [List.getElem?_cons_succ] at heq
          exact congrArg Nat.succ (hxs p' q' (by omega) (by omega) heq)
    · intro hinj
      refine ⟨?_, fun p q hp hq heq => ?_⟩
      · intro hx
        rcases List.getElem_of_mem hx with ⟨q, hq, hxq⟩
        have h0 := hinj 0 (q + 1) (by omega) (by omega) (by
          simp [List.getElem?_eq_getElem hq, hxq])
        omega
      · have h := hinj (p + 1) (q + 1) (by omega) (by omega) (by simpa using heq)
        omega

theorem swapIdx_nodup {α : Type u} (i j : Nat) (l : List α)
    (hi : i < l.length) (hj : j < l.length) (hnd : l.Nodup) :
    (swapIdx i j l).Nodup := by
  rw [list_nodup_iff_getElem?_inj] at hnd ⊢
  intro p q hp hq heq
  rw [swapIdx_length] at hp hq
  rw [swapIdx_getElem? i j l hi hj p, swapIdx_getElem? i j l hi hj q] at heq
  by_cases hpj : p = j
  · simp only [hpj, ↓reduceIte] at heq
    by_cases hqj : q = j
    · omega
    · simp only [hqj, ↓reduceIte] at heq
      by_cases hqi : q = i
      · simp only [hqi, ↓reduceIte] at heq
        have := hnd i j hi hj heq; omega
      · simp only [hqi, ↓reduceIte] at heq
        have := hnd i q hi hq heq; omega
  · simp only [hpj, ↓reduceIte] at heq
    by_cases hpi : p = i
    · simp only [hpi, ↓reduceIte] at heq
      by_cases hqj : q = j
      · simp only [hqj, ↓reduceIte] at heq
        have := hnd j i hj hi heq; omega
      · simp only [hqj, ↓reduceIte] at heq
        by_cases hqi : q = i
        · omega
        · simp only [hqi, ↓reduceIte] at heq
          have := hnd j q hj hq heq; omega
    · simp only [hpi, ↓reduceIte] at heq
      by_cases hqj : q = j
      · simp only [hqj, ↓reduceIte] at heq
        have := hnd p i hp hi heq; omega
      · simp only [hqj, ↓reduceIte] at heq
        by_cases hqi : q = i
        · simp only [hqi, ↓reduceIte] at heq
          have := hnd p j hp hj heq; omega
        · simp only [hqi, ↓reduceIte] at heq
          exact hnd p q hp hq heq

theorem sumListNat_injLists_swap (n N : Nat) (i j : Fin N) (F : List (Fin n) → Nat) :
    sumListNat (injLists n N) (fun l => F (swapIdx i.val j.val l)) =
    sumListNat (injLists n N) F := by
  refine sumListNat_bij (injLists n N) (injLists n N) (injLists_nodup n N) (injLists_nodup n N)
    (swapIdx i.val j.val) (swapIdx i.val j.val) ?_ ?_ ?_ ?_ F
  · intro l hl
    have hm := (injLists_mem_iff n N l).mp hl
    exact (injLists_mem_iff n N _).mpr ⟨by rw [swapIdx_length, hm.1], swapIdx_nodup _ _ l (hm.1 ▸ i.isLt) (hm.1 ▸ j.isLt) hm.2⟩
  · intro l hl
    have hm := (injLists_mem_iff n N l).mp hl
    exact (injLists_mem_iff n N _).mpr ⟨by rw [swapIdx_length, hm.1], swapIdx_nodup _ _ l (hm.1 ▸ i.isLt) (hm.1 ▸ j.isLt) hm.2⟩
  · intro l hl
    have hm := (injLists_mem_iff n N l).mp hl
    exact swapIdx_invol _ _ l (hm.1 ▸ i.isLt) (hm.1 ▸ j.isLt)
  · intro l hl
    have hm := (injLists_mem_iff n N l).mp hl
    exact swapIdx_invol _ _ l (hm.1 ▸ i.isLt) (hm.1 ▸ j.isLt)

/-- Sum of edge indicator at ANY 3 distinct slots `(a, b, c)` equals the sum at slots `(0, 1, 2)`. -/
theorem sumListNat_edge_slot_invar {n N : Nat} (hN : 3 ≤ N) (H : Hyper3 n)
    (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge a b c = true then 1 else 0) =
    sumListNat (injLists n N) (fun l =>
      if (H.induceList (N := N) l).edge ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = true then 1 else 0) := by
  let f0 : Fin N := ⟨0, by omega⟩
  let f1 : Fin N := ⟨1, by omega⟩
  let f2 : Fin N := ⟨2, by omega⟩
  -- Step 1: swap slot `a` with slot `0`
  let b1 : Fin N := if b = f0 then a else b
  let c1 : Fin N := if c = f0 then a else c
  have hstep1 :
      sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge a b c = true then 1 else 0) =
      sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge f0 b1 c1 = true then 1 else 0) := by
    rw [← sumListNat_injLists_swap n N a f0]
    apply sumListNat_congr; intro l hl
    have hlen := ((injLists_mem_iff n N l).mp hl).1
    have hga := swapIdx_getElem? a.val 0 l (hlen ▸ a.isLt) (by omega) a.val
    have hgb := swapIdx_getElem? a.val 0 l (hlen ▸ a.isLt) (by omega) b.val
    have hgc := swapIdx_getElem? a.val 0 l (hlen ▸ a.isLt) (by omega) c.val
    have ha' : (swapIdx a.val 0 l)[a.val]? = l[0]? := by
      rw [hga]; by_cases h0 : a.val = 0 <;> simp [h0]
    have hb' : (swapIdx a.val 0 l)[b.val]? = l[b1.val]? := by
      rw [hgb]
      have hba : b.val ≠ a.val := fun h => hab (Fin.ext h.symm)
      by_cases hb0 : b = f0
      · subst hb0; simp [b1, f0]
      · have hbv0 : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
        simp [b1, hb0, hbv0, hba]
    have hc' : (swapIdx a.val 0 l)[c.val]? = l[c1.val]? := by
      rw [hgc]
      have hca : c.val ≠ a.val := fun h => hac (Fin.ext h.symm)
      by_cases hc0 : c = f0
      · subst hc0; simp [c1, f0]
      · have hcv0 : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
        simp [c1, hc0, hcv0, hca]
    change (if H.edgeOpt (swapIdx a.val 0 l)[a.val]? (swapIdx a.val 0 l)[b.val]? (swapIdx a.val 0 l)[c.val]? = true then 1 else 0) =
           (if H.edgeOpt l[0]? l[b1.val]? l[c1.val]? = true then 1 else 0)
    rw [ha', hb', hc']
  have hb1_ne0 : b1 ≠ f0 := by
    dsimp only [b1]; by_cases h : b = f0
    · rw [if_pos h]; exact fun heq => hab (by rw [h, heq])
    · rw [if_neg h]; exact h
  have hc1_ne0 : c1 ≠ f0 := by
    dsimp only [c1]; by_cases h : c = f0
    · rw [if_pos h]; exact fun heq => hac (by rw [h, heq])
    · rw [if_neg h]; exact h
  have hb1c1 : b1 ≠ c1 := by
    dsimp only [b1, c1]
    by_cases hb0 : b = f0 <;> by_cases hc0 : c = f0 <;> simp [hb0, hc0]
    · exact False.elim (hbc (by rw [hb0, hc0]))
    · exact hac
    · exact fun h => hab h.symm
    · exact hbc
  -- Step 2: swap slot `b1` with slot `1` (fixes slot `0` since `b1 ≠ 0` and `1 ≠ 0`!)
  let c2 : Fin N := if c1 = f1 then b1 else c1
  have hstep2 :
      sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge f0 b1 c1 = true then 1 else 0) =
      sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge f0 f1 c2 = true then 1 else 0) := by
    rw [← sumListNat_injLists_swap n N b1 f1]
    apply sumListNat_congr; intro l hl
    have hlen := ((injLists_mem_iff n N l).mp hl).1
    have hg0 := swapIdx_getElem? b1.val 1 l (hlen ▸ b1.isLt) (by omega) 0
    have hgb := swapIdx_getElem? b1.val 1 l (hlen ▸ b1.isLt) (by omega) b1.val
    have hgc := swapIdx_getElem? b1.val 1 l (hlen ▸ b1.isLt) (by omega) c1.val
    have h0' : (swapIdx b1.val 1 l)[0]? = l[0]? := by
      rw [hg0]
      have h0b : (0 : Nat) ≠ b1.val := fun h => hb1_ne0 (Fin.ext h.symm)
      simp [h0b]
    have hb' : (swapIdx b1.val 1 l)[b1.val]? = l[1]? := by
      rw [hgb]; by_cases h1 : b1.val = 1 <;> simp [h1]
    have hc' : (swapIdx b1.val 1 l)[c1.val]? = l[c2.val]? := by
      rw [hgc]
      have hcb : c1.val ≠ b1.val := fun h => hb1c1 (Fin.ext h.symm)
      by_cases hc1 : c1 = f1
      · have hcv : c1.val = 1 := congrArg Fin.val hc1
        rw [if_pos hcv]
        have hc2 : c2 = b1 := if_pos hc1
        rw [hc2]
      · have hcv1 : c1.val ≠ 1 := fun h => hc1 (Fin.ext h)
        rw [if_neg hcv1, if_neg hcb]
        have hc2 : c2 = c1 := if_neg hc1
        rw [hc2]
    change (if H.edgeOpt (swapIdx b1.val 1 l)[0]? (swapIdx b1.val 1 l)[b1.val]? (swapIdx b1.val 1 l)[c1.val]? = true then 1 else 0) =
           (if H.edgeOpt l[0]? l[1]? l[c2.val]? = true then 1 else 0)
    rw [h0', hb', hc']
  have hc2_ne0 : c2 ≠ f0 := by
    dsimp only [c2]; by_cases h : c1 = f1 <;> simp [h, hb1_ne0, hc1_ne0]
  have hc2_ne1 : c2 ≠ f1 := by
    dsimp only [c2]; by_cases h : c1 = f1
    · rw [if_pos h]; exact fun heq => hb1c1 (by rw [h, heq])
    · rw [if_neg h]; exact h
  -- Step 3: swap slot `c2` with slot `2` (fixes slots `0` and `1`!)
  have hstep3 :
      sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge f0 f1 c2 = true then 1 else 0) =
      sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge f0 f1 f2 = true then 1 else 0) := by
    rw [← sumListNat_injLists_swap n N c2 f2]
    apply sumListNat_congr; intro l hl
    have hlen := ((injLists_mem_iff n N l).mp hl).1
    have hg0 := swapIdx_getElem? c2.val 2 l (hlen ▸ c2.isLt) (by omega) 0
    have hg1 := swapIdx_getElem? c2.val 2 l (hlen ▸ c2.isLt) (by omega) 1
    have hgc := swapIdx_getElem? c2.val 2 l (hlen ▸ c2.isLt) (by omega) c2.val
    have h0' : (swapIdx c2.val 2 l)[0]? = l[0]? := by
      rw [hg0]; have : (0 : Nat) ≠ c2.val := fun h => hc2_ne0 (Fin.ext h.symm); simp [this]
    have h1' : (swapIdx c2.val 2 l)[1]? = l[1]? := by
      rw [hg1]; have : (1 : Nat) ≠ c2.val := fun h => hc2_ne1 (Fin.ext h.symm); simp [this]
    have hc' : (swapIdx c2.val 2 l)[c2.val]? = l[2]? := by
      rw [hgc]; by_cases h2 : c2.val = 2 <;> simp [h2]
    change (if H.edgeOpt (swapIdx c2.val 2 l)[0]? (swapIdx c2.val 2 l)[1]? (swapIdx c2.val 2 l)[c2.val]? = true then 1 else 0) =
           (if H.edgeOpt l[0]? l[1]? l[2]? = true then 1 else 0)
    rw [h0', h1', hc']
  rw [hstep1, hstep2, hstep3]

theorem sumListNat_injLists3_eq_orderedEdgeCount {n : Nat} (H : Hyper3 n) :
    sumListNat (injLists n 3) (fun l =>
      match l[0]?, l[1]?, l[2]? with
      | some a, some b, some c => if H.edge a b c = true then 1 else 0
      | _, _, _ => 0) = orderedEdgeCount H := by
  -- Biject `injLists n 3` with distinct triples `(a, b, c) ∈ finList n × finList n × finList n`!
  unfold orderedEdgeCount
  rw [sumNat_eq_sumListNat_finList]
  have h3 : (sumListNat (finList n) fun a => sumNat fun b => sumNat fun c => if H.edge a b c = true then 1 else 0) =
            sumListNat (finList n) fun a => sumListNat (finList n) fun b => sumListNat (finList n) fun c =>
              if H.edge a b c = true then 1 else 0 :=
    sumListNat_congr fun a _ => by
      rw [sumNat_eq_sumListNat_finList]
      exact sumListNat_congr fun b _ => sumNat_eq_sumListNat_finList _
  rw [h3]
  -- Expand `injLists n 3` directly via `sumListNat_flatMap` and `sumListNat_map`!
  have h01 : injLists n 1 = (finList n).map (fun a => [a]) := by
    simp only [injLists, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hf : (finList n).filter (fun v => decide (v ∉ ([] : List (Fin n)))) = finList n := by
      induction (finList n) with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hf]
    rfl
  have hexp : sumListNat (injLists n 3) (fun l =>
      match l[0]?, l[1]?, l[2]? with
      | some a, some b, some c => if H.edge a b c = true then 1 else 0
      | _, _, _ => 0) =
      sumListNat (finList n) fun a =>
        sumListNat ((finList n).filter (fun b => decide (b ∉ [a]))) fun b =>
          sumListNat ((finList n).filter (fun c => decide (c ∉ [a, b]))) fun c =>
            if H.edge a b c = true then 1 else 0 := by
    change sumListNat ((injLists n 2).flatMap fun l =>
        ((finList n).filter (fun v => decide (v ∉ l))).map (fun v => l ++ [v])) _ = _
    rw [sumListNat_flatMap]
    change sumListNat (((injLists n 1).flatMap fun l =>
        ((finList n).filter (fun v => decide (v ∉ l))).map (fun v => l ++ [v]))) _ = _
    rw [sumListNat_flatMap, h01, sumListNat_map]
    apply sumListNat_congr; intro a _
    rw [sumListNat_map]
    apply sumListNat_congr; intro b _
    rw [sumListNat_map]
    apply sumListNat_congr; intro c _
    rfl
  rw [hexp]
  apply sumListNat_congr; intro a _
  -- Replace filtered sums over `b ∉ [a]` and `c ∉ [a, b]` by full sums since `H.edge` is false on duplicates!
  have hfilt : ∀ (L : List (Fin n)) (p : Fin n → Bool) (g : Fin n → Nat),
      (∀ x ∈ L, p x = false → g x = 0) → sumListNat (L.filter p) g = sumListNat L g := by
    intro L p g hz
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, sumListNat]
      cases hp : p x
      · rw [hz x (List.mem_cons_self ..) hp, Nat.zero_add]
        exact ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))
      · simp only [sumListNat]
        exact congrArg (g x + ·) (ih (fun y hy => hz y (List.mem_cons_of_mem _ hy)))
  have hinner : ∀ b ∈ finList n,
      sumListNat ((finList n).filter (fun c => decide (c ∉ [a, b]))) (fun c => if H.edge a b c = true then 1 else 0) =
      sumListNat (finList n) (fun c => if H.edge a b c = true then 1 else 0) := by
    intro b _
    apply hfilt
    intro c _ hfalse
    have hmem : c ∈ [a, b] := by
      by_cases hm : c ∈ [a, b]
      · exact hm
      · simp [hm] at hfalse
    have hdisj : c = a ∨ c = b := by simpa using hmem
    rcases hdisj with rfl | rfl
    · by_cases he : H.edge c b c = true
      · exact False.elim (H.irrefl_ac c b c he rfl)
      · simp [he]
    · by_cases he : H.edge a c c = true
      · exact False.elim (H.irrefl_bc a c c he rfl)
      · simp [he]
  have hstep_b :
      sumListNat ((finList n).filter (fun b => decide (b ∉ [a])))
        (fun b => sumListNat ((finList n).filter (fun c => decide (c ∉ [a, b]))) (fun c => if H.edge a b c = true then 1 else 0)) =
      sumListNat ((finList n).filter (fun b => decide (b ∉ [a])))
        (fun b => sumListNat (finList n) (fun c => if H.edge a b c = true then 1 else 0)) :=
    sumListNat_congr fun b hb => hinner b (List.mem_filter.mp hb).1
  rw [hstep_b]
  apply hfilt
  intro b _ hfalse
  have hba : b = a := by
    by_cases hm : b = a
    · exact hm
    · simp [hm] at hfalse
  subst hba
  have h0 : ∀ c ∈ finList n, (if H.edge b b c = true then 1 else 0) = 0 := by
    intro c _
    by_cases he : H.edge b b c = true
    · exact False.elim (H.irrefl_ab b b c he rfl)
    · simp [he]
  rw [sumListNat_congr h0, sumListNat_const, Nat.mul_zero]

/-- THEOREM 1B(i) — EXACT FINITE DOUBLE-COUNTING IDENTITY (Ordered Edges):
    For ANY finite 3-graph `H : Hyper3 n` and ANY `3 ≤ N`:
      `∑_{l ∈ injLists n N} orderedEdgeCount (H.induceList l)
         = fallingFact N 3 * fallingFact (n - 3) (N - 3) * orderedEdgeCount H`. -/
theorem finite_ordered_double_counting {n N : Nat} (hN : 3 ≤ N) (H : Hyper3 n) :
    sumListNat (injLists n N) (fun l => orderedEdgeCount (H.induceList (N := N) l)) =
    fallingFact N 3 * fallingFact (n - 3) (N - 3) * orderedEdgeCount H := by
  -- Swap outer sum over `l ∈ injLists n N` with inner sum over `(a, b, c) : Fin N`
  have hswap :
      sumListNat (injLists n N) (fun l => orderedEdgeCount (H.induceList (N := N) l)) =
      sumNat fun a : Fin N => sumNat fun b : Fin N => sumNat fun c : Fin N =>
        sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge a b c = true then 1 else 0) := by
    unfold orderedEdgeCount
    rw [sumListNat_swap_fin]
    apply sumNat_congr; intro a
    rw [sumListNat_swap_fin]
    apply sumNat_congr; intro b
    exact sumListNat_swap_fin _ _
  rw [hswap]
  -- Evaluate the canonical slot `(0, 1, 2)` sum via prefix-suffix split `N = 3 + (N - 3)`
  have hcanon :
      sumListNat (injLists n N) (fun l =>
        if (H.induceList (N := N) l).edge ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = true then 1 else 0) =
      fallingFact (n - 3) (N - 3) * orderedEdgeCount H := by
    have hNeq : 3 + (N - 3) = N := by omega
    have hsplit := sumListNat_injLists_add n 3 (N - 3) (fun l =>
      match l[0]?, l[1]?, l[2]? with
      | some a, some b, some c => if H.edge a b c = true then 1 else 0
      | _, _, _ => 0)
    rw [hNeq] at hsplit
    have hLHS :
        sumListNat (injLists n N) (fun l =>
          if (H.induceList (N := N) l).edge ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = true then 1 else 0) =
        sumListNat (injLists n N) (fun l =>
          match l[0]?, l[1]?, l[2]? with
          | some a, some b, some c => if H.edge a b c = true then 1 else 0
          | _, _, _ => 0) := by
      apply sumListNat_congr; intro l _
      change (if H.edgeOpt l[0]? l[1]? l[2]? = true then 1 else 0) = _
      cases l[0]? <;> cases l[1]? <;> cases l[2]? <;> simp [Hyper3.edgeOpt] <;> rfl
    rw [hLHS, hsplit]
    have hinner : ∀ θ ∈ injLists n 3,
        sumListNat (extLists n (N - 3) θ) (fun A =>
          match (θ ++ A)[0]?, (θ ++ A)[1]?, (θ ++ A)[2]? with
          | some a, some b, some c => if H.edge a b c = true then 1 else 0
          | _, _, _ => 0) =
        fallingFact (n - 3) (N - 3) *
          (match θ[0]?, θ[1]?, θ[2]? with
           | some a, some b, some c => if H.edge a b c = true then 1 else 0
           | _, _, _ => 0) := by
      intro θ hθ
      have hm := (injLists_mem_iff n 3 θ).mp hθ
      have hsame : ∀ A ∈ extLists n (N - 3) θ,
          (match (θ ++ A)[0]?, (θ ++ A)[1]?, (θ ++ A)[2]? with
           | some a, some b, some c => if H.edge a b c = true then 1 else 0
           | _, _, _ => 0) =
          (match θ[0]?, θ[1]?, θ[2]? with
           | some a, some b, some c => if H.edge a b c = true then 1 else 0
           | _, _, _ => 0) := by
        intro A _
        rw [List.getElem?_append_left (by omega : 0 < θ.length),
            List.getElem?_append_left (by omega : 1 < θ.length),
            List.getElem?_append_left (by omega : 2 < θ.length)]
      rw [sumListNat_congr hsame, sumListNat_const, extLists_length n (N - 3) θ hm.2, hm.1]
    rw [sumListNat_congr hinner, sumListNat_mul_left, sumListNat_injLists3_eq_orderedEdgeCount]
  -- Each distinct `(a, b, c) : Fin N` contributes `fallingFact (n - 3) (N - 3) * orderedEdgeCount H`; duplicates contribute `0`!
  have hterm : ∀ a b c : Fin N,
      sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge a b c = true then 1 else 0) =
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) * (fallingFact (n - 3) (N - 3) * orderedEdgeCount H) := by
    intro a b c
    by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rw [if_pos hd, Nat.one_mul]
      rw [sumListNat_edge_slot_invar hN H a b c hd.1 hd.2.1 hd.2.2, hcanon]
    · rw [if_neg hd, Nat.zero_mul]
      have h0 : ∀ l ∈ injLists n N, (if (H.induceList (N := N) l).edge a b c = true then 1 else 0) = 0 := by
        intro l _
        by_cases he : (H.induceList (N := N) l).edge a b c = true
        · exact False.elim (hd ((H.induceList (N := N) l).distinct_of_edge a b c he))
        · simp [he]
      rw [sumListNat_congr h0, sumListNat_const, Nat.mul_zero]
  have hrewrite :
      (sumNat fun a : Fin N => sumNat fun b : Fin N => sumNat fun c : Fin N =>
        sumListNat (injLists n N) (fun l => if (H.induceList (N := N) l).edge a b c = true then 1 else 0)) =
      (sumNat fun a : Fin N => sumNat fun b : Fin N => sumNat fun c : Fin N =>
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) *
      (fallingFact (n - 3) (N - 3) * orderedEdgeCount H) := by
    have h1 := sumNat_congr fun a => sumNat_congr fun b => sumNat_congr fun c => hterm a b c
    rw [h1]
    simp only [sumNat_mul_right]
  rw [hrewrite]
  -- Count distinct ordered triples in `Fin N`: equals `fallingFact N 3`!
  have hcount_N : (sumNat fun a : Fin N => sumNat fun b : Fin N => sumNat fun c : Fin N =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) = fallingFact N 3 := by
    -- Apply `sumListNat_injLists3_eq_orderedEdgeCount` to the complete 3-graph on `Fin N`!
    let K_N : Hyper3 N := {
      edge := fun a b c => (a.val != b.val) && (b.val != c.val) && (a.val != c.val)
      irrefl_ab := fun a b c h => by
        simp only [Bool.and_eq_true, bne_iff_ne] at h
        exact fun hab => h.1.1 (congrArg Fin.val hab)
      symm_ab := fun a b c => bne3_symm_ab a.val b.val c.val
      symm_bc := fun a b c => bne3_symm_bc a.val b.val c.val
    }
    have hK : orderedEdgeCount K_N =
        sumNat fun a : Fin N => sumNat fun b : Fin N => sumNat fun c : Fin N =>
          if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0 := by
      unfold orderedEdgeCount
      apply sumNat_congr; intro a; apply sumNat_congr; intro b; apply sumNat_congr; intro c
      have hiff : K_N.edge a b c = true ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
        simp only [K_N, Bool.and_eq_true, bne_iff_ne]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨fun h => h1 (congrArg Fin.val h), fun h => h3 (congrArg Fin.val h), fun h => h2 (congrArg Fin.val h)⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨fun h => h1 (Fin.ext h), fun h => h3 (Fin.ext h)⟩, fun h => h2 (Fin.ext h)⟩
      by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
      · simp [h, hiff.mpr h]
      · have hf : K_N.edge a b c ≠ true := fun ht => h (hiff.mp ht)
        simp [h, hf]
    rw [← hK, ← sumListNat_injLists3_eq_orderedEdgeCount K_N]
    have hall1 : ∀ l ∈ injLists N 3,
        (match l[0]?, l[1]?, l[2]? with
         | some a, some b, some c => if K_N.edge a b c = true then 1 else 0
         | _, _, _ => 0) = 1 := by
      intro l hl
      have hm := (injLists_mem_iff N 3 l).mp hl
      have h0 : 0 < l.length := by omega
      have h1 : 1 < l.length := by omega
      have h2 : 2 < l.length := by omega
      rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
      dsimp only
      have hinj := (list_nodup_iff_getElem?_inj l).mp hm.2
      have hab : l[0] ≠ l[1] := fun h => by
        have := hinj 0 1 h0 h1 (by rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, h]); omega
      have hac : l[0] ≠ l[2] := fun h => by
        have := hinj 0 2 h0 h2 (by rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h2, h]); omega
      have hbc : l[1] ≠ l[2] := fun h => by
        have := hinj 1 2 h1 h2 (by rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, h]); omega
      have habv : l[0].val ≠ l[1].val := fun h => hab (Fin.ext h)
      have hacv : l[0].val ≠ l[2].val := fun h => hac (Fin.ext h)
      have hbcv : l[1].val ≠ l[2].val := fun h => hbc (Fin.ext h)
      simp [K_N, habv, hacv, hbcv]
    rw [sumListNat_congr hall1, sumListNat_const, injLists_length, Nat.mul_one]
  rw [hcount_N, Nat.mul_assoc]

/-- THEOREM 1B(ii) — EXACT FINITE DOUBLE-COUNTING IDENTITY (Unordered Edges):
    `∑_{l ∈ injLists n N} edgeCount (H.induceList l) = fallingFact N 3 * fallingFact (n - 3) (N - 3) * edgeCount H`. -/
theorem finite_edgeCount_double_counting {n N : Nat} (hN : 3 ≤ N) (H : Hyper3 n) :
    sumListNat (injLists n N) (fun l => edgeCount (H.induceList (N := N) l)) =
    fallingFact N 3 * fallingFact (n - 3) (N - 3) * edgeCount H := by
  have h := finite_ordered_double_counting hN H
  have hLHS : sumListNat (injLists n N) (fun l => orderedEdgeCount (H.induceList (N := N) l)) =
              6 * sumListNat (injLists n N) (fun l => edgeCount (H.induceList (N := N) l)) := by
    rw [← sumListNat_mul_left]
    exact sumListNat_congr fun l _ => orderedEdgeCount_eq_six_mul_edgeCount _
  rw [hLHS, orderedEdgeCount_eq_six_mul_edgeCount] at h
  have hrhs : fallingFact N 3 * fallingFact (n - 3) (N - 3) * (6 * edgeCount H) =
              6 * (fallingFact N 3 * fallingFact (n - 3) (N - 3) * edgeCount H) := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ 6, Nat.mul_assoc]
  rw [hrhs] at h
  omega

/-- Exact count of ordered injective `N`-tuples of `H` falling in isomorphism class `g : Fin G`. -/
def inducedClassCount {n N G : Nat} (H : Hyper3 n) (cls : Hyper3 N → Fin G) (g : Fin G) : Nat :=
  sumListNat (injLists n N) (fun l => if cls (H.induceList (N := N) l) = g then 1 else 0)

theorem sum_inducedClassCount {n N G : Nat} (H : Hyper3 n) (cls : Hyper3 N → Fin G) :
    sumNat (inducedClassCount H cls) = fallingFact n N := by
  unfold inducedClassCount
  rw [← sumListNat_swap_fin]
  have h1 : ∀ l ∈ injLists n N,
      sumNat (fun g : Fin G => if cls (H.induceList (N := N) l) = g then 1 else 0) = 1 :=
    fun l _ => sumNat_delta (cls (H.induceList (N := N) l))
  rw [sumListNat_congr h1, sumListNat_const, injLists_length, Nat.mul_one]

/-- THEOREM 1B(iii) — EXACT FINITE EDGE-DENSITY AVERAGING IDENTITY:
    For ANY finite `K_4^{(3)}`-free 3-graph `H` on `n ≥ N ≥ 3` vertices and any isomorphism-class
    classifier `cls : Hyper3 N → Fin G` agreeing with `obj : Fin G → Nat` on `K_4^{(3)}`-free `N`-graphs:
      `fallingFact n 3 * (∑_g p_g(H) * obj g) = fallingFact N 3 * fallingFact n N * edgeCount H`
    (equivalently `edgeDensity H = ∑_g (p_g(H) / fallingFact n N) * (obj g / C(N, 3))`!). -/
theorem finite_edgeDensity_averaging {n N G : Nat} (hN : 3 ≤ N) (H : Hyper3 n) (hH : IsK43Free H)
    (cls : Hyper3 N → Fin G) (obj : Fin G → Nat)
    (hobj : ∀ M : Hyper3 N, IsK43Free M → edgeCount M = obj (cls M)) :
    fallingFact n 3 * sumNat (fun g : Fin G => inducedClassCount H cls g * obj g) =
    fallingFact N 3 * fallingFact n N * edgeCount H := by
  have hsum_obj : sumNat (fun g : Fin G => inducedClassCount H cls g * obj g) =
      sumListNat (injLists n N) (fun l => edgeCount (H.induceList (N := N) l)) := by
    unfold inducedClassCount
    have h1 : sumNat (fun g : Fin G =>
        sumListNat (injLists n N) (fun l => if cls (H.induceList (N := N) l) = g then 1 else 0) * obj g) =
        sumNat (fun g : Fin G =>
          sumListNat (injLists n N) (fun l => if cls (H.induceList (N := N) l) = g then obj g else 0)) := by
      apply sumNat_congr; intro g
      rw [Nat.mul_comm, ← sumListNat_mul_left]
      apply sumListNat_congr; intro l _
      by_cases hc : cls (H.induceList (N := N) l) = g <;> simp [hc]
    rw [h1, ← sumListNat_swap_fin]
    apply sumListNat_congr; intro l _
    have hcl := hobj (H.induceList (N := N) l) (induceList_isK43Free hH l)
    rw [hcl]
    have hdelta : sumNat (fun g : Fin G => if cls (H.induceList (N := N) l) = g then obj g else 0) =
        obj (cls (H.induceList (N := N) l)) := by
      have hrw : ∀ g : Fin G,
          (if cls (H.induceList (N := N) l) = g then obj g else 0) =
          (if cls (H.induceList (N := N) l) = g then 1 else 0) * obj (cls (H.induceList (N := N) l)) := by
        intro g
        by_cases h : cls (H.induceList (N := N) l) = g
        · subst h; simp
        · simp [h]
      rw [sumNat_congr hrw, sumNat_mul_right, sumNat_delta, Nat.one_mul]
    exact hdelta
  rw [hsum_obj, finite_edgeCount_double_counting hN H]
  have hff : fallingFact n N = fallingFact n 3 * fallingFact (n - 3) (N - 3) := by
    have hadd : 3 + (N - 3) = N := by omega
    have hrew : fallingFact n N = fallingFact n (3 + (N - 3)) := by rw [hadd]
    rw [hrew, fallingFact_add]
  rw [hff]
  calc fallingFact n 3 * (fallingFact N 3 * fallingFact (n - 3) (N - 3) * edgeCount H)
      = fallingFact N 3 * (fallingFact n 3 * fallingFact (n - 3) (N - 3)) * edgeCount H := by
        rw [← Nat.mul_assoc, Nat.mul_left_comm (fallingFact n 3) (fallingFact N 3), Nat.mul_assoc]

-- ============================================================================
-- 5. Exact Finite Flag Cauchy-Schwarz Positivity & Explicit O(1/n) Bridge
-- ============================================================================

/-- Exact integer extension count of typed flag coordinate `i` above root `θ`. -/
def flagExtCount {n t k d : Nat} (H : Hyper3 n) (φ : Fin d → Hyper3 (t + k) → Int)
    (i : Fin d) (θ : List (Fin n)) : Int :=
  sumListInt (extLists n k θ) (fun A => φ i (H.induceList (N := t + k) (θ ++ A)))

/-- Exact Full Finite Flag Gram Matrix `G_full(i, j) = ∑_{θ ∈ σ} count_i(θ) * count_j(θ)`. -/
def flagGramFull {n t k d : Nat} (H : Hyper3 n)
    (typeMatch : Hyper3 t → Bool) (φ : Fin d → Hyper3 (t + k) → Int) (i j : Fin d) : Int :=
  sumListInt (injLists n t) (fun θ =>
    if typeMatch (H.induceList (N := t) θ) = true then
      flagExtCount H φ i θ * flagExtCount H φ j θ
    else 0)

/-- Disjoint-pair Flag Product Matrix `G_disj(i, j) = ∑_{θ ∈ σ} ∑_{A, B disjoint} φ_i(θ, A) φ_j(θ, B)`. -/
def flagGramDisj {n t k d : Nat} (H : Hyper3 n)
    (typeMatch : Hyper3 t → Bool) (φ : Fin d → Hyper3 (t + k) → Int) (i j : Fin d) : Int :=
  sumListInt (injLists n t) (fun θ =>
    if typeMatch (H.induceList (N := t) θ) = true then
      sumListInt (extLists n k θ) (fun A =>
        sumListInt (extLists n k (θ ++ A)) (fun B =>
          φ i (H.induceList (N := t + k) (θ ++ A)) * φ j (H.induceList (N := t + k) (θ ++ B))))
    else 0)

/-- Exact Finite Overlap Matrix `G_ov = G_full - G_disj` (supported ONLY on overlapping `(A, B)` pairs!). -/
def flagGramOverlap {n t k d : Nat} (H : Hyper3 n)
    (typeMatch : Hyper3 t → Bool) (φ : Fin d → Hyper3 (t + k) → Int) (i j : Fin d) : Int :=
  flagGramFull H typeMatch φ i j - flagGramDisj H typeMatch φ i j

/-- Exact number of overlapping triples `(θ, A, B)` in `Fin n`. -/
def ovCount (n t k : Nat) : Nat :=
  fallingFact n t * (fallingFact (n - t) k * fallingFact (n - t) k - fallingFact (n - t) (2 * k))

/-- THEOREM 1B(iv) — FINITE FLAG CAUCHY-SCHWARZ POSITIVITY LEMMA (`finite_flag_cs_nonneg`):
    For ANY finite 3-graph `H`, ANY root type `typeMatch`, ANY flag basis `φ`, and ANY vector `v : Fin d → Int`:
      `∑_{i, j} v_i v_j G_full(i, j) = ∑_{θ ∈ σ} (∑_i v_i * count_i(θ))^2 ≥ 0`! -/
theorem finite_flag_cs_nonneg {n t k d : Nat} (H : Hyper3 n)
    (typeMatch : Hyper3 t → Bool) (φ : Fin d → Hyper3 (t + k) → Int) (v : Fin d → Int) :
    0 ≤ sumInt (fun i : Fin d => sumInt (fun j : Fin d =>
          v i * v j * flagGramFull H typeMatch φ i j)) := by
  have heq :
      sumInt (fun i : Fin d => sumInt (fun j : Fin d =>
        v i * v j * flagGramFull H typeMatch φ i j)) =
      sumListInt (injLists n t) (fun θ =>
        if typeMatch (H.induceList (N := t) θ) = true then
          let s := sumInt (fun i : Fin d => v i * flagExtCount H φ i θ)
          s * s
        else 0) := by
    have hstep1 :
        sumInt (fun i : Fin d => sumInt (fun j : Fin d =>
          v i * v j * flagGramFull H typeMatch φ i j)) =
        sumListInt (injLists n t) (fun θ =>
          sumInt (fun i : Fin d => sumInt (fun j : Fin d =>
            v i * v j * (if typeMatch (H.induceList (N := t) θ) = true then
              flagExtCount H φ i θ * flagExtCount H φ j θ else 0)))) := by
      have hi : ∀ i : Fin d,
          sumInt (fun j : Fin d => v i * v j * flagGramFull H typeMatch φ i j) =
          sumListInt (injLists n t) (fun θ =>
            sumInt (fun j : Fin d => v i * v j *
              (if typeMatch (H.induceList (N := t) θ) = true then
                flagExtCount H φ i θ * flagExtCount H φ j θ else 0))) := by
        intro i
        rw [sumListInt_swap_fin]
        apply sumInt_congr; intro j
        unfold flagGramFull
        rw [← sumListInt_mul_left]
      rw [sumInt_congr hi, ← sumListInt_swap_fin]
    rw [hstep1]
    apply sumListInt_congr; intro θ _
    by_cases ht : typeMatch (H.induceList (N := t) θ) = true
    · simp only [ht, ↓reduceIte]
      have hsq :
          sumInt (fun i : Fin d => sumInt (fun j : Fin d =>
            v i * v j * (flagExtCount H φ i θ * flagExtCount H φ j θ))) =
          sumInt (fun i : Fin d => v i * flagExtCount H φ i θ) *
          sumInt (fun j : Fin d => v j * flagExtCount H φ j θ) := by
        rw [← sumInt_mul_right]
        apply sumInt_congr; intro i
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro j
        calc v i * v j * (flagExtCount H φ i θ * flagExtCount H φ j θ)
            = v i * (v j * (flagExtCount H φ i θ * flagExtCount H φ j θ)) := Int.mul_assoc _ _ _
          _ = v i * (flagExtCount H φ i θ * (v j * flagExtCount H φ j θ)) := by
              rw [← Int.mul_assoc (v j), Int.mul_comm (v j), Int.mul_assoc]
          _ = (v i * flagExtCount H φ i θ) * (v j * flagExtCount H φ j θ) := (Int.mul_assoc _ _ _).symm
      exact hsq
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ i : Fin d, sumInt (fun j : Fin d => v i * v j * 0) = 0 := fun i => by
        rw [sumInt_congr (fun j => Int.mul_zero _), sumInt_zero]
      rw [sumInt_congr h0, sumInt_zero]
  rw [heq]
  apply sumListInt_nonneg; intro θ _
  by_cases ht : typeMatch (H.induceList (N := t) θ) = true
  · simp only [ht, ↓reduceIte]; exact int_sq_nonneg _
  · simp only [ht, ↓reduceIte]; exact Int.le_refl 0

/-- Exact LDL^T Trace Positivity against `flagGramFull`:
    For ANY PSD factor `Q = L D L^T` with `D r ≥ 0`, `Tr(Q * G_full) ≥ 0`! -/
theorem finite_flag_ldlt_trace_nonneg {n t k d rank : Nat} (H : Hyper3 n)
    (typeMatch : Hyper3 t → Bool) (φ : Fin d → Hyper3 (t + k) → Int)
    (D : Fin rank → Int) (L : Fin d → Fin rank → Int) (hD : ∀ r : Fin rank, 0 ≤ D r) :
    0 ≤ sumInt (fun i : Fin d => sumInt (fun j : Fin d =>
          sumInt (fun r : Fin rank => D r * L i r * L j r) * flagGramFull H typeMatch φ i j)) := by
  have heq :
      sumInt (fun i : Fin d => sumInt (fun j : Fin d =>
        sumInt (fun r : Fin rank => D r * L i r * L j r) * flagGramFull H typeMatch φ i j)) =
      sumInt (fun r : Fin rank => D r *
        sumInt (fun i : Fin d => sumInt (fun j : Fin d =>
          L i r * L j r * flagGramFull H typeMatch φ i j))) := by
    have h1 :
        sumInt (fun i : Fin d => sumInt (fun j : Fin d =>
          sumInt (fun r : Fin rank => D r * L i r * L j r) * flagGramFull H typeMatch φ i j)) =
        sumInt (fun i : Fin d => sumInt (fun j : Fin d => sumInt (fun r : Fin rank =>
          D r * (L i r * L j r * flagGramFull H typeMatch φ i j)))) := by
      apply sumInt_congr; intro i; apply sumInt_congr; intro j
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro r
      rw [Int.mul_assoc (D r), Int.mul_assoc (D r)]
    rw [h1]
    have h2 : sumInt (fun i : Fin d => sumInt (fun j : Fin d => sumInt (fun r : Fin rank =>
          D r * (L i r * L j r * flagGramFull H typeMatch φ i j)))) =
        sumInt (fun i : Fin d => sumInt (fun r : Fin rank => sumInt (fun j : Fin d =>
          D r * (L i r * L j r * flagGramFull H typeMatch φ i j)))) :=
      sumInt_congr fun i => sumInt_swap _
    rw [h2, sumInt_swap]
    apply sumInt_congr; intro r
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro i
    rw [← sumInt_mul_left]
  rw [heq]
  apply sumInt_nonneg; intro r
  exact int_mul_nonneg (hD r) (finite_flag_cs_nonneg H typeMatch φ (fun i => L i r))

/-- Exact Identity: `flagGramDisj` equals the sum over all injective `(t + 2k)`-tuples `injLists n (t + k + k)`! -/
theorem flagGramDisj_eq_injLists {n t k d : Nat} (H : Hyper3 n)
    (typeMatch : Hyper3 t → Bool) (φ : Fin d → Hyper3 (t + k) → Int) (i j : Fin d) :
    flagGramDisj H typeMatch φ i j =
    sumListInt (injLists n (t + k + k)) (fun l =>
      let θ := l.take t
      let A := (l.drop t).take k
      let B := l.drop (t + k)
      if typeMatch (H.induceList (N := t) θ) = true then
        φ i (H.induceList (N := t + k) (θ ++ A)) * φ j (H.induceList (N := t + k) (θ ++ B))
      else 0) := by
  rw [sumListInt_injLists_add n (t + k) k, sumListInt_injLists_add n t k]
  unfold flagGramDisj
  apply sumListInt_congr; intro θ hθ
  have hθp := (injLists_mem_iff n t θ).mp hθ
  by_cases ht : typeMatch (H.induceList (N := t) θ) = true
  · simp only [ht, ↓reduceIte]
    apply sumListInt_congr; intro A hA
    have hAp := (extLists_mem_iff n k θ A).mp hA
    apply sumListInt_congr; intro B _
    have htake : ((θ ++ A) ++ B).take t = θ := by
      rw [List.append_assoc, List.take_left' hθp.1]
    have hA' : (((θ ++ A) ++ B).drop t).take k = A := by
      rw [List.append_assoc, List.drop_left' hθp.1, List.take_left' hAp.1]
    have hB' : ((θ ++ A) ++ B).drop (t + k) = B := by
      have hlen : (θ ++ A).length = t + k := by simp [hθp.1, hAp.1]
      rw [List.drop_left' hlen]
    simp only [htake, hA', hB', ht, ↓reduceIte]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    have h0 : ∀ A ∈ extLists n k θ,
        sumListInt (extLists n k (θ ++ A)) (fun B =>
          if typeMatch (H.induceList (N := t) (((θ ++ A) ++ B).take t)) = true then
            φ i (H.induceList (N := t + k) ((((θ ++ A) ++ B).take t) ++ ((((θ ++ A) ++ B).drop t).take k))) *
            φ j (H.induceList (N := t + k) ((((θ ++ A) ++ B).take t) ++ (((θ ++ A) ++ B).drop (t + k))))
          else 0) = 0 := by
      intro A _
      have hb0 : ∀ B ∈ extLists n k (θ ++ A),
          (if typeMatch (H.induceList (N := t) (((θ ++ A) ++ B).take t)) = true then
            φ i (H.induceList (N := t + k) ((((θ ++ A) ++ B).take t) ++ ((((θ ++ A) ++ B).drop t).take k))) *
            φ j (H.induceList (N := t + k) ((((θ ++ A) ++ B).take t) ++ (((θ ++ A) ++ B).drop (t + k))))
          else 0) = 0 := by
        intro B _
        have htake : ((θ ++ A) ++ B).take t = θ := by
          rw [List.append_assoc, List.take_left' hθp.1]
        rw [htake, if_neg ht]
      rw [sumListInt_congr hb0, sumListInt_zero]
    rw [sumListInt_congr h0, sumListInt_zero]

/-- Exact Entrywise Bound on the Finite Overlap Matrix `flagGramOverlap`! -/
theorem flagGramOverlap_bound {n t k d : Nat} (H : Hyper3 n)
    (typeMatch : Hyper3 t → Bool) (φ : Fin d → Hyper3 (t + k) → Int)
    (boundPhi : Nat) (hφ : ∀ i M, Int.natAbs (φ i M) ≤ boundPhi) (i j : Fin d) :
    Int.natAbs (flagGramOverlap H typeMatch φ i j) ≤ boundPhi * boundPhi * ovCount n t k := by
  -- Express `flagGramOverlap` explicitly as sum over overlapping `(A, B)` pairs!
  have hdiff : flagGramOverlap H typeMatch φ i j =
      sumListInt (injLists n t) (fun θ =>
        if typeMatch (H.induceList (N := t) θ) = true then
          sumListInt (extLists n k θ) (fun A =>
            sumListInt ((extLists n k θ).filter (fun B => !(B.all (fun v => decide (v ∉ A))))) (fun B =>
              φ i (H.induceList (N := t + k) (θ ++ A)) * φ j (H.induceList (N := t + k) (θ ++ B))))
        else 0) := by
    unfold flagGramOverlap flagGramFull flagGramDisj
    rw [← sumListInt_sub]
    apply sumListInt_congr; intro θ hθ
    by_cases ht : typeMatch (H.induceList (N := t) θ) = true
    · simp only [ht, ↓reduceIte]
      -- Expand `flagExtCount i θ * flagExtCount j θ` as double sum over `A, B ∈ extLists n k θ`
      have hprod : flagExtCount H φ i θ * flagExtCount H φ j θ =
          sumListInt (extLists n k θ) (fun A =>
            sumListInt (extLists n k θ) (fun B =>
              φ i (H.induceList (N := t + k) (θ ++ A)) * φ j (H.induceList (N := t + k) (θ ++ B)))) := by
        unfold flagExtCount
        rw [← sumListInt_mul_right]
        apply sumListInt_congr; intro A _
        rw [← sumListInt_mul_left]
      rw [hprod, ← sumListInt_sub]
      apply sumListInt_congr; intro A _
      -- Split `B ∈ extLists n k θ` into disjoint from `A` (`= extLists n k (θ ++ A)`) vs overlapping `A`!
      have hsplit := sumListInt_filter_split (extLists n k θ)
        (fun B => B.all (fun v => decide (v ∉ A)))
        (fun B => φ i (H.induceList (N := t + k) (θ ++ A)) * φ j (H.induceList (N := t + k) (θ ++ B)))
      have hdisj_eq : (extLists n k θ).filter (fun B => B.all (fun v => decide (v ∉ A))) =
          extLists n k (θ ++ A) := by
        unfold extLists
        have aux : ∀ (L : List (List (Fin n))),
            (L.filter (fun B => B.all (fun v => decide (v ∉ θ)))).filter (fun B => B.all (fun v => decide (v ∉ A))) =
            L.filter (fun B => B.all (fun v => decide (v ∉ θ ++ A))) := by
          intro L
          induction L with
          | nil => rfl
          | cons B Bs ih =>
            simp only [List.filter_cons]
            have hpred : (B.all (fun v => decide (v ∉ θ)) && B.all (fun v => decide (v ∉ A))) =
                         B.all (fun v => decide (v ∉ θ ++ A)) := by
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append, not_or]
              exact ⟨fun ⟨h1, h2⟩ v hv => ⟨h1 v hv, h2 v hv⟩,
                     fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩⟩
            cases h1 : B.all (fun v => decide (v ∉ θ)) <;> cases h2 : B.all (fun v => decide (v ∉ A))
            · rw [← hpred]; simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
            · rw [← hpred]; simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
            · rw [← hpred]; simp only [h1, h2, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]
            · rw [← hpred]; simp only [h1, h2, Bool.true_and, ↓reduceIte, List.filter_cons, ih]
        exact aux (injLists n k)
      rw [hsplit, hdisj_eq]
      omega
    · simp [ht]
  rw [hdiff]
  refine Nat.le_trans (sumListInt_natAbs_le (injLists n t) _) ?_
  have hbound : sumListNat (injLists n t) (fun θ =>
      Int.natAbs (if typeMatch (H.induceList (N := t) θ) = true then
        sumListInt (extLists n k θ) (fun A =>
          sumListInt ((extLists n k θ).filter (fun B => !(B.all (fun v => decide (v ∉ A))))) (fun B =>
            φ i (H.induceList (N := t + k) (θ ++ A)) * φ j (H.induceList (N := t + k) (θ ++ B))))
      else 0)) ≤ boundPhi * boundPhi * ovCount n t k := by
    have hθ_le : ∀ θ ∈ injLists n t,
        Int.natAbs (if typeMatch (H.induceList (N := t) θ) = true then
          sumListInt (extLists n k θ) (fun A =>
            sumListInt ((extLists n k θ).filter (fun B => !(B.all (fun v => decide (v ∉ A))))) (fun B =>
              φ i (H.induceList (N := t + k) (θ ++ A)) * φ j (H.induceList (N := t + k) (θ ++ B))))
        else 0) ≤
        boundPhi * boundPhi * (fallingFact (n - t) k * fallingFact (n - t) k - fallingFact (n - t) (2 * k)) := by
      intro θ hθ
      have hθp := (injLists_mem_iff n t θ).mp hθ
      by_cases ht : typeMatch (H.induceList (N := t) θ) = true
      · simp only [ht, ↓reduceIte]
        refine Nat.le_trans (sumListInt_natAbs_le (extLists n k θ) _) ?_
        have hA2 : sumListNat (extLists n k θ) (fun A =>
            Int.natAbs (sumListInt ((extLists n k θ).filter (fun B => !(B.all (fun v => decide (v ∉ A))))) (fun B =>
              φ i (H.induceList (N := t + k) (θ ++ A)) * φ j (H.induceList (N := t + k) (θ ++ B))))) ≤
            sumListNat (extLists n k θ) (fun A =>
              boundPhi * boundPhi * (fallingFact (n - t) k - fallingFact (n - t - k) k)) := by
          apply sumListNat_le; intro A hA
          have hAp := (extLists_mem_iff n k θ A).mp hA
          refine Nat.le_trans (sumListInt_natAbs_le ((extLists n k θ).filter (fun B => !(B.all (fun v => decide (v ∉ A))))) _) ?_
          have hB2 : sumListNat ((extLists n k θ).filter (fun B => !(B.all (fun v => decide (v ∉ A))))) (fun B =>
              Int.natAbs (φ i (H.induceList (N := t + k) (θ ++ A)) * φ j (H.induceList (N := t + k) (θ ++ B)))) ≤
              ((extLists n k θ).filter (fun B => !(B.all (fun v => decide (v ∉ A))))).length * (boundPhi * boundPhi) := by
            rw [← sumListNat_const]
            apply sumListNat_le; intro B _
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul (hφ i _) (hφ j _)
          -- Exact length of overlapping `B` list!
          have hlen_ov : ((extLists n k θ).filter (fun B => !(B.all (fun v => decide (v ∉ A))))).length =
              fallingFact (n - t) k - fallingFact (n - t - k) k := by
            have hspl : ∀ {α : Type} (L : List α) (p : α → Bool),
                (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
              intro _ L p
              induction L with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.filter_cons, List.length_cons]
                cases p x <;> simp [List.length_cons] <;> omega
            have htot := hspl (extLists n k θ) (fun B => B.all (fun v => decide (v ∉ A)))
            have hdisj_eq : (extLists n k θ).filter (fun B => B.all (fun v => decide (v ∉ A))) =
                extLists n k (θ ++ A) := by
              unfold extLists
              have aux : ∀ (L : List (List (Fin n))),
                  (L.filter (fun B => B.all (fun v => decide (v ∉ θ)))).filter (fun B => B.all (fun v => decide (v ∉ A))) =
                  L.filter (fun B => B.all (fun v => decide (v ∉ θ ++ A))) := by
                intro L
                induction L with
                | nil => rfl
                | cons B Bs ih =>
                  simp only [List.filter_cons]
                  have hpred : (B.all (fun v => decide (v ∉ θ)) && B.all (fun v => decide (v ∉ A))) =
                               B.all (fun v => decide (v ∉ θ ++ A)) := by
                    apply Bool.eq_iff_iff.mpr
                    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append, not_or]
                    exact ⟨fun ⟨h1, h2⟩ v hv => ⟨h1 v hv, h2 v hv⟩,
                           fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩⟩
                  cases h1 : B.all (fun v => decide (v ∉ θ)) <;> cases h2 : B.all (fun v => decide (v ∉ A))
                  · rw [← hpred]; simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
                  · rw [← hpred]; simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
                  · rw [← hpred]; simp only [h1, h2, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]
                  · rw [← hpred]; simp only [h1, h2, Bool.true_and, ↓reduceIte, List.filter_cons, ih]
              exact aux (injLists n k)
            rw [hdisj_eq] at htot
            have hnd_u : (θ ++ A).Nodup :=
              list_nodup_append_iff.mpr ⟨hθp.2, hAp.2.1, fun x hx1 hx2 => hAp.2.2 x hx2 hx1⟩
            rw [extLists_length n k (θ ++ A) hnd_u, extLists_length n k θ hθp.2,
                List.length_append, hθp.1, hAp.1] at htot
            have hsub : n - (t + k) = n - t - k := by omega
            rw [hsub] at htot
            omega
          rw [hlen_ov, Nat.mul_comm] at hB2
          exact hB2
        rw [sumListNat_const, extLists_length n k θ hθp.2, hθp.1] at hA2
        have hff2k : fallingFact (n - t) (2 * k) = fallingFact (n - t) k * fallingFact (n - t - k) k := by
          have : 2 * k = k + k := by omega
          rw [this, fallingFact_add]
        have hmul_sub : fallingFact (n - t) k * (boundPhi * boundPhi * (fallingFact (n - t) k - fallingFact (n - t - k) k)) =
            boundPhi * boundPhi * (fallingFact (n - t) k * fallingFact (n - t) k - fallingFact (n - t) (2 * k)) := by
          rw [hff2k, ← Nat.mul_sub_left_distrib, Nat.mul_left_comm]
        rw [hmul_sub] at hA2
        exact hA2
      · simp [ht]
    have hsum_le := sumListNat_le hθ_le
    rw [sumListNat_const, injLists_length] at hsum_le
    unfold ovCount
    have hcomm : fallingFact n t * (boundPhi * boundPhi * (fallingFact (n - t) k * fallingFact (n - t) k - fallingFact (n - t) (2 * k))) =
        boundPhi * boundPhi * (fallingFact n t * (fallingFact (n - t) k * fallingFact (n - t) k - fallingFact (n - t) (2 * k))) := by
      rw [Nat.mul_left_comm]
    rw [hcomm] at hsum_le
    exact hsum_le
  exact hbound

/-- Explicit `O(n^{t + 2k - 1})` upper bound on `ovCount n t k`. -/
theorem ovCount_le_explicit (n t k : Nat) (hk : 1 ≤ k) :
    ovCount n t k ≤ k * k * n ^ (t + 2 * k - 1) := by
  unfold ovCount
  have hff2k : fallingFact (n - t) (2 * k) = fallingFact (n - t) k * fallingFact (n - t - k) k := by
    have : 2 * k = k + k := by omega
    rw [this, fallingFact_add]
  rw [hff2k, ← Nat.mul_sub_left_distrib]
  have hd := fallingFact_diff_le (n - t) k hk
  have h1 : fallingFact n t * (fallingFact (n - t) k * (fallingFact (n - t) k - fallingFact (n - t - k) k)) ≤
      fallingFact n t * (fallingFact (n - t) k * (k * k * fallingFact (n - t) (k - 1))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
  have hp1 : fallingFact n t ≤ n ^ t := fallingFact_le_pow n t
  have hp2 : fallingFact (n - t) k ≤ n ^ k :=
    Nat.le_trans (fallingFact_mono (Nat.sub_le n t) k) (fallingFact_le_pow n k)
  have hp3 : fallingFact (n - t) (k - 1) ≤ n ^ (k - 1) :=
    Nat.le_trans (fallingFact_mono (Nat.sub_le n t) (k - 1)) (fallingFact_le_pow n (k - 1))
  have h2 : fallingFact n t * (fallingFact (n - t) k * (k * k * fallingFact (n - t) (k - 1))) ≤
      n ^ t * (n ^ k * (k * k * n ^ (k - 1))) :=
    Nat.mul_le_mul hp1 (Nat.mul_le_mul hp2 (Nat.mul_le_mul_left _ hp3))
  have hpow : n ^ t * (n ^ k * (k * k * n ^ (k - 1))) = k * k * n ^ (t + 2 * k - 1) := by
    have hexp : t + (k + (k - 1)) = t + 2 * k - 1 := by omega
    calc n ^ t * (n ^ k * (k * k * n ^ (k - 1)))
        = n ^ t * (k * k * (n ^ k * n ^ (k - 1))) := by rw [Nat.mul_left_comm (n ^ k) (k * k)]
      _ = k * k * (n ^ t * (n ^ k * n ^ (k - 1))) := by rw [Nat.mul_left_comm (n ^ t) (k * k)]
      _ = k * k * n ^ (t + (k + (k - 1))) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = k * k * n ^ (t + 2 * k - 1) := by rw [hexp]
  rw [hpow] at h2
  exact Nat.le_trans h1 h2

/-- Explicit `O(1/n)` overlap ratio bound: for ALL `n ≥ 2 * N` (`N = t + 2 * k`, `k ≥ 1`),
    `n * ovCount n t k ≤ k^2 * 2^N * fallingFact n N`! -/
theorem ovCount_O_inv_n (n t k : Nat) (hk : 1 ≤ k) (hn : 2 * (t + 2 * k) ≤ n) :
    n * ovCount n t k ≤ k * k * 2 ^ (t + 2 * k) * fallingFact n (t + 2 * k) := by
  have h1 := Nat.mul_le_mul_left n (ovCount_le_explicit n t k hk)
  have hpow : n * (k * k * n ^ (t + 2 * k - 1)) = k * k * n ^ (t + 2 * k) := by
    have hexp : (t + 2 * k - 1) + 1 = t + 2 * k := by omega
    calc n * (k * k * n ^ (t + 2 * k - 1))
        = k * k * (n ^ (t + 2 * k - 1) * n) := by rw [Nat.mul_left_comm n (k * k), Nat.mul_comm n]
      _ = k * k * n ^ ((t + 2 * k - 1) + 1) := by rw [← Nat.pow_succ]
      _ = k * k * n ^ (t + 2 * k) := by rw [hexp]
  rw [hpow] at h1
  have h2 := Nat.mul_le_mul_left (k * k) (pow_le_two_pow_mul_fallingFact n (t + 2 * k) hn)
  rw [← Nat.mul_assoc] at h2
  exact Nat.le_trans h1 h2

-- ============================================================================
-- 6. Closing the Finite Combinatorial Bridge Directly to `CoreKernel`!
-- ============================================================================

/-- Perturbed Gram PSD witness: exact moment matrix `sum_g p_g * A_g` equals a Gram-PSD matrix
    minus an explicit error matrix whose trace against `Q = L D L^T` is at most `errBound`. -/
def IsPerturbedGramPSD {G : Nat} (b : LdltMatBlock G) (p : Fin G → Int) (errBound : Int) : Prop :=
  ∃ (Gfull : Fin b.dim → Fin b.dim → Int),
    (0 ≤ sumInt (fun i => sumInt (fun j => matBlockQ b i j * Gfull i j))) ∧
    (sumInt (fun i => sumInt (fun j =>
      matBlockQ b i j * (Gfull i j - sumInt (fun g => p g * b.A g i j)))) ≤ errBound)

theorem matBlockTrace_perturbed_lower {G : Nat} (b : LdltMatBlock G) (p : Fin G → Int)
    (errBound : Int) (hpert : IsPerturbedGramPSD b p errBound) :
    -errBound ≤ sumInt (fun g => p g * matBlockTrace b g) := by
  rcases hpert with ⟨Gfull, hnn, herr⟩
  have hrew :
      sumInt (fun g => p g * matBlockTrace b g) =
      sumInt (fun i : Fin b.dim => sumInt (fun j : Fin b.dim =>
        matBlockQ b i j * sumInt (fun g => p g * b.A g i j))) := by
    have h1 : sumInt (fun g => p g * matBlockTrace b g) =
              sumInt (fun g => sumInt (fun i => sumInt (fun j =>
                matBlockQ b i j * (p g * b.A g i j)))) := by
      apply sumInt_congr; intro g
      unfold matBlockTrace
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro i
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro j
      rw [← Int.mul_assoc, Int.mul_comm (p g) (matBlockQ b i j), Int.mul_assoc]
    rw [h1, sumInt_swap]
    apply sumInt_congr; intro i
    rw [sumInt_swap]
    apply sumInt_congr; intro j
    rw [sumInt_mul_left]
  rw [hrew]
  have hsub :
      sumInt (fun i : Fin b.dim => sumInt (fun j : Fin b.dim =>
        matBlockQ b i j * (Gfull i j - sumInt (fun g => p g * b.A g i j)))) =
      sumInt (fun i : Fin b.dim => sumInt (fun j : Fin b.dim => matBlockQ b i j * Gfull i j)) -
      sumInt (fun i : Fin b.dim => sumInt (fun j : Fin b.dim =>
        matBlockQ b i j * sumInt (fun g => p g * b.A g i j))) := by
    rw [← sumInt_sub]
    apply sumInt_congr; intro i
    rw [← sumInt_sub]
    apply sumInt_congr; intro j
    exact Int.mul_sub _ _ _
  rw [hsub] at herr
  omega

/-- Exact finite `CoreKernel` multi-block SDP upper bound with explicit overlap error `E`!
    When `E = 0` (`G_ov = 0`), this specializes to `CoreKernel.sdp_gram_upper_bound`;
    on any finite `n`-vertex 3-graph `H`, `E = O(n^{N-1})` yields `edgeDensity H ≤ B + O(1/n)`! -/
theorem finite_sdp_gram_upper_bound_with_err {G : Nat}
    (B denom : Int) (obj : Fin G → Int)
    (blocks : List (LdltMatBlock G))
    (hslack : ∀ g : Fin G, sumMatBlockTrace blocks g ≤ B * denom - obj g)
    (p : Fin G → Int) (hp : ∀ g : Fin G, 0 ≤ p g)
    (errFn : LdltMatBlock G → Int)
    (hpert : ∀ b ∈ blocks, IsPerturbedGramPSD b p (errFn b)) :
    sumInt (fun g => p g * obj g) ≤
      (B * denom) * sumInt p + sumListInt blocks errFn := by
  have htrace_lb : ∀ (bs : List (LdltMatBlock G)),
      (∀ b ∈ bs, IsPerturbedGramPSD b p (errFn b)) →
      -(sumListInt bs errFn) ≤ sumInt (fun g => p g * sumMatBlockTrace bs g) := by
    intro bs hbs
    induction bs with
    | nil =>
      simp only [sumListInt, sumMatBlockTrace]
      have h0 : sumInt (fun g : Fin G => p g * 0) = 0 := by
        rw [sumInt_congr (fun g => Int.mul_zero _), sumInt_zero]
      rw [h0]; omega
    | cons b rest ih =>
      simp only [sumListInt]
      have hb := matBlockTrace_perturbed_lower b p (errFn b) (hbs b (List.mem_cons_self ..))
      have hrest := ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
      have hsp : sumInt (fun g => p g * sumMatBlockTrace (b :: rest) g) =
                 sumInt (fun g => p g * matBlockTrace b g) +
                 sumInt (fun g => p g * sumMatBlockTrace rest g) := by
        rw [← sumInt_add]
        apply sumInt_congr; intro g
        simp only [sumMatBlockTrace, Int.mul_add]
      rw [hsp]; omega
  have hlb := htrace_lb blocks hpert
  have hslack_nn : 0 ≤ sumInt (fun g => p g * (B * denom - obj g - sumMatBlockTrace blocks g)) := by
    apply sumInt_nonneg; intro g
    exact int_mul_nonneg (hp g) (by have := hslack g; omega)
  have hexp :
      sumInt (fun g => p g * (B * denom - obj g - sumMatBlockTrace blocks g)) =
      (B * denom) * sumInt p - sumInt (fun g => p g * obj g) -
      sumInt (fun g => p g * sumMatBlockTrace blocks g) := by
    have h1 : sumInt (fun g => p g * (B * denom - obj g - sumMatBlockTrace blocks g)) =
              sumInt (fun g => (B * denom) * p g - p g * obj g - p g * sumMatBlockTrace blocks g) := by
      apply sumInt_congr; intro g
      rw [Int.mul_sub, Int.mul_sub, Int.mul_comm (p g) (B * denom)]
    rw [h1, sumInt_sub, sumInt_sub, sumInt_mul_left]
  rw [hexp] at hslack_nn
  omega

/-- Construct `IsPerturbedGramPSD` directly from `finite_flag_ldlt_trace_nonneg` + `flagGramOverlap_bound`
    for ANY finite 3-graph `H : Hyper3 n` and ANY `CoreKernel.LdltMatBlock` whose basis matrices
    `A_g` match the finite disjoint flag product `c_scale * flagGramDisj`! -/
theorem flagBlock_isPerturbedGramPSD {n t k G : Nat} (H : Hyper3 n)
    (b : LdltMatBlock G) (hD : ∀ r : Fin b.rank, 0 ≤ b.D r)
    (typeMatch : Hyper3 t → Bool) (φ : Fin b.dim → Hyper3 (t + k) → Int)
    (boundPhi : Nat) (hφ : ∀ i M, Int.natAbs (φ i M) ≤ boundPhi)
    (cScale : Nat) (p : Fin G → Int)
    (hmatch : ∀ i j : Fin b.dim,
      sumInt (fun g => p g * b.A g i j) = (cScale : Int) * flagGramDisj H typeMatch φ i j) :
    IsPerturbedGramPSD b p
      ((cScale : Int) *
        (sumNat fun i : Fin b.dim => sumNat fun j : Fin b.dim => Int.natAbs (matBlockQ b i j)) *
        ((boundPhi * boundPhi * ovCount n t k : Nat) : Int)) := by
  refine ⟨fun i j => (cScale : Int) * flagGramFull H typeMatch φ i j, ?_, ?_⟩
  · have hmul :
        sumInt (fun i : Fin b.dim => sumInt (fun j : Fin b.dim =>
          matBlockQ b i j * ((cScale : Int) * flagGramFull H typeMatch φ i j))) =
        (cScale : Int) * sumInt (fun i : Fin b.dim => sumInt (fun j : Fin b.dim =>
          matBlockQ b i j * flagGramFull H typeMatch φ i j)) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro i
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro j
      rw [← Int.mul_assoc, Int.mul_comm (matBlockQ b i j), Int.mul_assoc]
    rw [hmul]
    exact int_mul_nonneg (Int.natCast_nonneg cScale)
      (finite_flag_ldlt_trace_nonneg H typeMatch φ b.D b.L hD)
  · have hrew :
        sumInt (fun i : Fin b.dim => sumInt (fun j : Fin b.dim =>
          matBlockQ b i j * ((cScale : Int) * flagGramFull H typeMatch φ i j - sumInt (fun g => p g * b.A g i j)))) =
        (cScale : Int) * sumInt (fun i : Fin b.dim => sumInt (fun j : Fin b.dim =>
          matBlockQ b i j * flagGramOverlap H typeMatch φ i j)) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro i
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro j
      rw [hmatch i j, ← Int.mul_sub]
      unfold flagGramOverlap
      rw [← Int.mul_assoc, Int.mul_comm (matBlockQ b i j), Int.mul_assoc]
    rw [hrew]
    have hinner :
        sumInt (fun i : Fin b.dim => sumInt (fun j : Fin b.dim =>
          matBlockQ b i j * flagGramOverlap H typeMatch φ i j)) ≤
        ((sumNat fun i : Fin b.dim => sumNat fun j : Fin b.dim => Int.natAbs (matBlockQ b i j) : Nat) : Int) *
        ((boundPhi * boundPhi * ovCount n t k : Nat) : Int) := by
      rw [sumNat_cast_int, ← sumInt_mul_right]
      apply sumInt_le; intro i
      rw [sumNat_cast_int, ← sumInt_mul_right]
      apply sumInt_le; intro j
      have hterm : matBlockQ b i j * flagGramOverlap H typeMatch φ i j ≤
          ((Int.natAbs (matBlockQ b i j) * Int.natAbs (flagGramOverlap H typeMatch φ i j) : Nat) : Int) := by
        rw [← Int.natAbs_mul]
        exact Int.le_natAbs
      have hle_ov : Int.natAbs (matBlockQ b i j) * Int.natAbs (flagGramOverlap H typeMatch φ i j) ≤
          Int.natAbs (matBlockQ b i j) * (boundPhi * boundPhi * ovCount n t k) :=
        Nat.mul_le_mul_left _ (flagGramOverlap_bound H typeMatch φ boundPhi hφ i j)
      have hcast : ((Int.natAbs (matBlockQ b i j) * Int.natAbs (flagGramOverlap H typeMatch φ i j) : Nat) : Int) ≤
          ((Int.natAbs (matBlockQ b i j) : Nat) : Int) * ((boundPhi * boundPhi * ovCount n t k : Nat) : Int) := by
        rw [← Int.natCast_mul]
        exact Int.ofNat_le.mpr hle_ov
      exact Int.le_trans hterm hcast
    rw [Int.mul_assoc]
    exact int_mul_le_mul_left (Int.natCast_nonneg cScale) hinner

/-- THEOREM 1B(v) — END-TO-END FINITE HYPERGRAPH FLAG-ALGEBRA UPPER BOUND:
    Combines:
      (1) `finite_edgeDensity_averaging` (global edge density = weighted N-subgraph average),
      (2) `finite_sdp_gram_upper_bound_with_err` (certified `CoreKernel` LDL^T slacks),
      (3) `flagBlock_isPerturbedGramPSD` (finite Flag Cauchy-Schwarz + explicit overlap error `E(n)`),
    yielding the exact finite cross-multiplied inequality for EVERY `K_4^{(3)}`-free `H : Hyper3 n`:
      `scaleObj * fallingFact N 3 * fallingFact n N * edgeCount H
         ≤ fallingFact n 3 * ((B * denom) * fallingFact n N + E(n))`!
    Dividing by `scaleObj * fallingFact N 3 * fallingFact n 3 * fallingFact n N`:
      `edgeDensity H ≤ (B * denom) / (scaleObj * C(N, 3)) + E(n) / (scaleObj * C(N, 3) * fallingFact n N)`
      `= B_rat + O(1 / n)`! -/
theorem finite_hyper3_flag_upper_bound {n N G : Nat} (hN : 3 ≤ N)
    (H : Hyper3 n) (hH : IsK43Free H)
    (cls : Hyper3 N → Fin G) (objEdge : Fin G → Nat)
    (hobjEdge : ∀ M : Hyper3 N, IsK43Free M → edgeCount M = objEdge (cls M))
    (scaleObj : Nat) (B denom : Int) (obj : Fin G → Int)
    (hobj_scale : ∀ g : Fin G, obj g = ((scaleObj * objEdge g : Nat) : Int))
    (blocks : List (LdltMatBlock G))
    (hslack : ∀ g : Fin G, sumMatBlockTrace blocks g ≤ B * denom - obj g)
    (errFn : LdltMatBlock G → Int)
    (hpert : ∀ b ∈ blocks, IsPerturbedGramPSD b (fun g => (inducedClassCount H cls g : Int)) (errFn b)) :
    ((scaleObj * fallingFact N 3 * fallingFact n N * edgeCount H : Nat) : Int) ≤
      (fallingFact n 3 : Int) * ((B * denom) * (fallingFact n N : Int) + sumListInt blocks errFn) := by
  let p : Fin G → Int := fun g => (inducedClassCount H cls g : Int)
  have hp : ∀ g : Fin G, 0 ≤ p g := fun g => Int.natCast_nonneg _
  have hsdp := finite_sdp_gram_upper_bound_with_err B denom obj blocks hslack p hp errFn hpert
  have hsump : sumInt p = (fallingFact n N : Int) := by
    dsimp only [p]
    rw [← sumNat_cast_int, sum_inducedClassCount H cls]
  rw [hsump] at hsdp
  have hobj_sum : sumInt (fun g => p g * obj g) =
      ((scaleObj * sumNat (fun g => inducedClassCount H cls g * objEdge g) : Nat) : Int) := by
    rw [Int.natCast_mul, sumNat_cast_int, ← sumInt_mul_left]
    apply sumInt_congr; intro g
    dsimp only [p]
    rw [hobj_scale g, Int.natCast_mul, Int.natCast_mul]
    rw [← Int.mul_assoc, Int.mul_comm (inducedClassCount H cls g : Int) (scaleObj : Int), Int.mul_assoc]
  rw [hobj_sum] at hsdp
  have hmul := int_mul_le_mul_left (Int.natCast_nonneg (fallingFact n 3)) hsdp
  have havg := finite_edgeDensity_averaging hN H hH cls objEdge hobjEdge
  have hLHS :
      (fallingFact n 3 : Int) * ((scaleObj * sumNat (fun g => inducedClassCount H cls g * objEdge g) : Nat) : Int) =
      ((scaleObj * fallingFact N 3 * fallingFact n N * edgeCount H : Nat) : Int) := by
    rw [← Int.natCast_mul]
    apply congrArg Int.ofNat
    calc fallingFact n 3 * (scaleObj * sumNat (fun g => inducedClassCount H cls g * objEdge g))
        = scaleObj * (fallingFact n 3 * sumNat (fun g => inducedClassCount H cls g * objEdge g)) :=
          Nat.mul_left_comm _ _ _
      _ = scaleObj * (fallingFact N 3 * fallingFact n N * edgeCount H) := by rw [havg]
      _ = scaleObj * fallingFact N 3 * fallingFact n N * edgeCount H := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [← hLHS]
  exact hmul

-- ============================================================================
-- 7. Shared O(nnz) Sparse Symmetric Matrix & Range-Check Kernel Utilities
-- ============================================================================

/-- Upper-triangular sparse symmetric matrix entry `(r, c, v)` with `r ≤ c`. -/
structure SE where
  r : Nat
  c : Nat
  v : Int

def symEntry (e : SE) (i j : Nat) : Int :=
  (if e.r = i ∧ e.c = j then e.v else 0) +
  (if e.r = e.c then 0 else if e.c = i ∧ e.r = j then e.v else 0)

def sparseSymAt : List SE → Nat → Nat → Int
  | [], _, _ => 0
  | e :: rest, i, j => symEntry e i j + sparseSymAt rest i j

def sparseSymDot (d : Nat) (Q : Fin d → Fin d → Int) : List SE → Int
  | [] => 0
  | e :: rest =>
    (if hr : e.r < d then
      (if hc : e.c < d then
        Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * (if e.r = e.c then e.v else 2 * e.v)
       else 0)
     else 0) +
    sparseSymDot d Q rest

theorem sumInt_delta_1d {d : Nat} (f : Fin d → Int) (r : Nat) :
    sumInt (fun i : Fin d => if r = i.val then f i else 0) =
    if hr : r < d then f ⟨r, hr⟩ else 0 := by
  have aux : ∀ (k : Nat) (hk : k ≤ d),
      sumInt (k := k) (fun i : Fin k => if r = i.val then f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ else 0) =
      if hr : r < k then f ⟨r, Nat.lt_of_lt_of_le hr hk⟩ else 0 := by
    intro k hk
    induction k with
    | zero => simp [sumInt]
    | succ m ih =>
      simp only [sumInt, Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : r < m
      · have hne : ¬ r = m := by omega
        have hlt1 : r < m + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : r = m
        · have hlt1 : r < m + 1 := by omega
          have hfin : (⟨m, hk⟩ : Fin d) = ⟨r, Nat.lt_of_lt_of_le hlt1 hk⟩ := Fin.ext heq.symm
          simp [hlt, heq, hlt1, hfin]
        · have hge1 : ¬ r < m + 1 := by omega
          simp [hlt, heq, hge1]
  exact aux d (Nat.le_refl d)

theorem sumInt_delta_2d {d : Nat} (Q : Fin d → Fin d → Int) (r c : Nat) (v : Int) :
    sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * (if r = i.val ∧ c = j.val then v else 0))) =
    if hr : r < d then (if hc : c < d then Q ⟨r, hr⟩ ⟨c, hc⟩ * v else 0) else 0 := by
  have hinner : ∀ i : Fin d,
      sumInt (fun j : Fin d => Q i j * (if r = i.val ∧ c = j.val then v else 0)) =
      if r = i.val then (if hc : c < d then Q i ⟨c, hc⟩ * v else 0) else 0 := by
    intro i
    by_cases hri : r = i.val
    · simp only [hri, true_and, ↓reduceIte]
      have hrewrite :
          sumInt (fun j : Fin d => Q i j * (if c = j.val then v else 0)) =
          sumInt (fun j : Fin d => if c = j.val then Q i j * v else 0) := by
        apply sumInt_congr; intro j
        by_cases hcj : c = j.val <;> simp [hcj]
      rw [hrewrite]
      exact sumInt_delta_1d (fun j => Q i j * v) c
    · simp only [hri, false_and, ↓reduceIte]
      have h0 : sumInt (fun j : Fin d => Q i j * 0) = sumInt (k := d) (fun _ => 0) := by
        apply sumInt_congr; intro j; exact Int.mul_zero _
      rw [h0, sumInt_zero]
  rw [sumInt_congr hinner]
  exact sumInt_delta_1d (fun i => if hc : c < d then Q i ⟨c, hc⟩ * v else 0) r

theorem sumInt_symEntry {d : Nat} (Q : Fin d → Fin d → Int) (hQsym : ∀ i j : Fin d, Q i j = Q j i) (e : SE) :
    sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * symEntry e i.val j.val)) =
    if hr : e.r < d then
      (if hc : e.c < d then Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * (if e.r = e.c then e.v else 2 * e.v) else 0)
    else 0 := by
  have hsplit :
      sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * symEntry e i.val j.val)) =
      sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * (if e.r = i.val ∧ e.c = j.val then e.v else 0))) +
      sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * (if e.r = e.c then 0 else if e.c = i.val ∧ e.r = j.val then e.v else 0))) := by
    rw [← sumInt_add]
    apply sumInt_congr; intro i
    rw [← sumInt_add]
    apply sumInt_congr; intro j
    unfold symEntry
    exact Int.mul_add _ _ _
  rw [hsplit, sumInt_delta_2d Q e.r e.c e.v]
  by_cases hrc : e.r = e.c
  · simp only [hrc, ↓reduceIte]
    have h0 : sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * 0)) = sumInt (k := d) (fun _ => 0) := by
      apply sumInt_congr; intro i
      have hi : sumInt (fun j : Fin d => Q i j * 0) = sumInt (k := d) (fun _ => 0) := by
        apply sumInt_congr; intro j; exact Int.mul_zero _
      rw [hi, sumInt_zero]
    rw [h0, sumInt_zero, Int.add_zero]
  · simp only [hrc, ↓reduceIte]
    rw [sumInt_delta_2d Q e.c e.r e.v]
    by_cases hr : e.r < d
    · by_cases hc : e.c < d
      · simp only [hr, hc, ↓reduceDIte]
        rw [hQsym ⟨e.c, hc⟩ ⟨e.r, hr⟩]
        have h2 : Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * (2 * e.v) = Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * e.v + Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * e.v := by
          have : 2 * e.v = e.v + e.v := by omega
          rw [this, Int.mul_add]
        exact h2.symm
      · simp [hr, hc]
    · by_cases hc : e.c < d <;> simp [hr, hc]

theorem sumInt_sparseSymAt {d : Nat} (Q : Fin d → Fin d → Int) (hQsym : ∀ i j : Fin d, Q i j = Q j i) :
    ∀ (l : List SE),
      sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * sparseSymAt l i.val j.val)) =
      sparseSymDot d Q l
  | [] => by
    simp only [sparseSymAt, sparseSymDot]
    have h0 : sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * 0)) = sumInt (k := d) (fun _ => 0) := by
      apply sumInt_congr; intro i
      have hi : sumInt (fun j : Fin d => Q i j * 0) = sumInt (k := d) (fun _ => 0) := by
        apply sumInt_congr; intro j; exact Int.mul_zero _
      rw [hi, sumInt_zero]
    rw [h0, sumInt_zero]
  | e :: rest => by
    simp only [sparseSymAt, sparseSymDot]
    have hsplit :
        sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * (symEntry e i.val j.val + sparseSymAt rest i.val j.val))) =
        sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * symEntry e i.val j.val)) +
        sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * sparseSymAt rest i.val j.val)) := by
      rw [← sumInt_add]
      apply sumInt_congr; intro i
      rw [← sumInt_add]
      apply sumInt_congr; intro j
      exact Int.mul_add _ _ _
    rw [hsplit, sumInt_symEntry Q hQsym e, sumInt_sparseSymAt Q hQsym rest]

theorem matBlockQ_symm {G : Nat} (b : LdltMatBlock G) (i j : Fin b.dim) :
    matBlockQ b i j = matBlockQ b j i := by
  unfold matBlockQ
  apply sumInt_congr; intro k
  rw [Int.mul_assoc, Int.mul_comm (b.L i k) (b.L j k), ← Int.mul_assoc]

def checkRange {G : Nat} (P : Fin G → Prop) [DecidablePred P]
    (lo len : Nat) (hle : lo + len ≤ G) : Bool :=
  allFin len (fun t => decide (P ⟨lo + t.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt lo) hle⟩))

theorem checkRange_sound {G : Nat} (P : Fin G → Prop) [DecidablePred P]
    (lo len : Nat) (hle : lo + len ≤ G)
    (hchk : checkRange P lo len hle = true)
    (g : Fin G) (h1 : lo ≤ g.val) (h2 : g.val < lo + len) : P g := by
  unfold checkRange at hchk
  have ht := of_decide_eq_true ((allFin_true_iff.mp hchk) ⟨g.val - lo, by omega⟩)
  have hfin : (⟨lo + (g.val - lo), Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega : g.val - lo < len) lo) hle⟩ : Fin G) = g := by
    apply Fin.ext; dsimp; omega
  rwa [hfin] at ht

end GodelAscension.TuranK43Kernel
