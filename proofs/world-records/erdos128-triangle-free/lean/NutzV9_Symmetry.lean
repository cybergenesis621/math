/-
  Erdős #128 Pure Lean 4 Certificate: Unified Tuple Summation, S_m Permutation Invariance,
  Canonical Extension Soundness, and PSD Sum-of-Squares Non-Negativity.
  ZERO Mathlib, ZERO sorry, ZERO native_decide!
-/

import NutzV9_Types
import NutzV9_FiniteReduction

namespace NutzV9.Symmetry

open NutzV9 NutzV9.Finite

/-- Prepend a vertex `x` to a tuple `t : Fin m → Fin n` to form `Fin (m + 1) → Fin n`. -/
def consFin {m n : Nat} (x : Fin n) (t : Fin m → Fin n) : Fin (m + 1) → Fin n :=
  fun i => if h : i.val = 0 then x else t ⟨i.val - 1, by omega⟩

/-- Exact integer summation over all `n^m` tuples `Fin m → Fin n` (sampling WITH replacement). -/
def sumTuple : (m n : Nat) → ((Fin m → Fin n) → Int) → Int
  | 0, _, f => f Fin.elim0
  | m + 1, n, f => finSum n fun x => sumTuple m n fun t => f (consFin x t)

theorem sumTuple_congr {m n : Nat} {f g : (Fin m → Fin n) → Int} (h : ∀ t, f t = g t) :
    sumTuple m n f = sumTuple m n g := by
  induction m with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [sumTuple]
    exact finSum_congr fun x => ih fun t => h (consFin x t)

theorem sumTuple_zero (m n : Nat) : sumTuple m n (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumTuple]
    rw [finSum_congr (fun _ => ih), finSum_zero]

theorem sumTuple_add {m n : Nat} (f g : (Fin m → Fin n) → Int) :
    sumTuple m n (fun t => f t + g t) = sumTuple m n f + sumTuple m n g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumTuple]
    rw [finSum_congr (fun x => ih (fun t => f (consFin x t)) (fun t => g (consFin x t))), finSum_add]

theorem sumTuple_mul_left {m n : Nat} (c : Int) (f : (Fin m → Fin n) → Int) :
    sumTuple m n (fun t => c * f t) = c * sumTuple m n f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumTuple]
    rw [finSum_congr (fun x => ih (fun t => f (consFin x t))), finSum_mul_left]

theorem sumTuple_mul_right {m n : Nat} (f : (Fin m → Fin n) → Int) (c : Int) :
    sumTuple m n (fun t => f t * c) = sumTuple m n f * c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumTuple]
    rw [finSum_congr (fun x => ih (fun t => f (consFin x t))), finSum_mul_right]

theorem sumTuple_nonneg {m n : Nat} {f : (Fin m → Fin n) → Int} (h : ∀ t, 0 ≤ f t) :
    0 ≤ sumTuple m n f := by
  induction m with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [sumTuple]
    exact finSum_nonneg fun x => ih fun t => h (consFin x t)

theorem sumTuple_le {m n : Nat} {f g : (Fin m → Fin n) → Int} (h : ∀ t, f t ≤ g t) :
    sumTuple m n f ≤ sumTuple m n g := by
  induction m with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [sumTuple]
    exact finSum_le fun x => ih fun t => h (consFin x t)

theorem sumTuple_const (m n : Nat) (c : Int) : sumTuple m n (fun _ => c) = ((n ^ m : Nat) : Int) * c := by
  induction m with
  | zero => simp [sumTuple]
  | succ m ih =>
    simp only [sumTuple]
    rw [finSum_congr (fun _ => ih), finSum_const, Nat.pow_succ, Int.natCast_mul]
    ac_rfl

theorem sumTuple_ite_const {m n : Nat} (c : Bool) (f : (Fin m → Fin n) → Int) :
    sumTuple m n (fun t => if c then f t else 0) = if c then sumTuple m n f else 0 := by
  cases c <;> simp [sumTuple_zero]

/-- Concatenate `t1 : Fin a → Fin n` and `t2 : Fin b → Fin n` into `Fin (a + b) → Fin n`. -/
def appendFin {a b n : Nat} (t1 : Fin a → Fin n) (t2 : Fin b → Fin n) : Fin (a + b) → Fin n :=
  fun i => if h : i.val < a then t1 ⟨i.val, h⟩ else t2 ⟨i.val - a, by omega⟩

theorem sumTuple_cast {m1 m2 n : Nat} (h : m1 = m2) (f : (Fin m2 → Fin n) → Int) :
    sumTuple m1 n (fun t => f (fun i => t ⟨i.val, by omega⟩)) = sumTuple m2 n f := by
  subst h
  exact sumTuple_congr fun _ => rfl

theorem sumTuple_split {a b n : Nat} (f : (Fin (a + b) → Fin n) → Int) :
    sumTuple (a + b) n f = sumTuple a n (fun t1 => sumTuple b n (fun t2 => f (appendFin t1 t2))) := by
  induction a with
  | zero =>
    have h0 : 0 + b = b := Nat.zero_add b
    rw [sumTuple_cast h0 (fun t => f (fun i => t ⟨i.val, by omega⟩))]
    simp only [sumTuple]
    apply sumTuple_congr; intro t2
    exact congrArg f (funext fun i => by simp [appendFin])
  | succ a ih =>
    have hadd : (a + 1) + b = (a + b) + 1 := by omega
    rw [sumTuple_cast hadd (fun t => f (fun i => t ⟨i.val, by omega⟩))]
    simp only [sumTuple]
    apply finSum_congr; intro x
    rw [ih (fun t => f (fun i => consFin x t ⟨i.val, by omega⟩))]
    apply sumTuple_congr; intro t1
    apply sumTuple_congr; intro t2
    congr 1; funext i
    by_cases h0 : i.val = 0
    · simp [consFin, appendFin, h0]
    · simp only [consFin, appendFin, h0, ↓reduceDIte]
      by_cases hlt : i.val < a + 1
      · have hlt' : i.val - 1 < a := by omega
        simp [hlt, hlt', consFin, h0]
      · have hlt' : ¬ (i.val - 1 < a) := by omega
        have hsub : i.val - 1 - a = i.val - (a + 1) := by omega
        simp [hlt, hlt', hsub]

theorem sumTuple_prod {a b n : Nat} (f : (Fin a → Fin n) → Int) (g : (Fin b → Fin n) → Int) :
    sumTuple a n (fun t1 => sumTuple b n (fun t2 => f t1 * g t2)) = sumTuple a n f * sumTuple b n g := by
  rw [sumTuple_congr (fun t1 => sumTuple_mul_left (f t1) g), sumTuple_mul_right]

/-- Adjacent transposition swapping positions `k` and `k + 1` in `Fin m`. -/
def swapAdj {m : Nat} (k : Nat) (hk : k + 1 < m) (i : Fin m) : Fin m :=
  if h1 : i.val = k then ⟨k + 1, hk⟩
  else if h2 : i.val = k + 1 then ⟨k, by omega⟩
  else i

theorem sumTuple_swap_adj {m n : Nat} (k : Nat) (hk : k + 1 < m) (f : (Fin m → Fin n) → Int) :
    sumTuple m n (fun t => f (fun i => t (swapAdj k hk i))) = sumTuple m n f := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      cases m with
      | zero => omega
      | succ m =>
        simp only [sumTuple]
        rw [finSum_comm]
        apply finSum_congr; intro x
        apply finSum_congr; intro y
        apply sumTuple_congr; intro t
        congr 1; funext i
        cases hi : i.val with
        | zero => simp [swapAdj, consFin, hi]
        | succ v =>
          cases v with
          | zero => simp [swapAdj, consFin, hi]
          | succ v' => simp [swapAdj, consFin, hi]
    | succ k' =>
      simp only [sumTuple]
      apply finSum_congr; intro x
      have hk' : k' + 1 < m := by omega
      rw [← ih k' hk' (fun t => f (consFin x t))]
      apply sumTuple_congr; intro t
      congr 1; funext i
      cases hi : i.val with
      | zero => simp [swapAdj, consFin, hi]
      | succ v =>
        have hv0 : v + 1 ≠ 0 := by omega
        dsimp [swapAdj, consFin]
        simp only [hi, hv0, ↓reduceDIte]
        by_cases h1 : v = k'
        · have h1' : v + 1 = k' + 1 := by omega
          simp [h1, h1']
        · by_cases h2 : v = k' + 1
          · have h2' : v + 1 = k' + 1 + 1 := by omega
            have hne : v + 1 ≠ k' + 1 := by omega
            simp [h1, h2, h2', hne]
          · have hne1 : v + 1 ≠ k' + 1 := by omega
            have hne2 : v + 1 ≠ k' + 1 + 1 := by omega
            simp [h1, h2, hne1, hne2, hi, hv0]

/-- Every injective map `p : Fin m → Fin m` is surjective (pigeonhole by induction on `m`). -/
theorem fin_surj_of_inj : ∀ {m : Nat} (p : Fin m → Fin m),
    (∀ a b : Fin m, p a = p b → a = b) → ∀ y : Fin m, ∃ x : Fin m, p x = y := by
  intro m
  induction m with
  | zero => intro _ _ y; exact Fin.elim0 y
  | succ m ih =>
    intro p hinj y
    by_cases hlast : p (Fin.last m) = y
    · exact ⟨Fin.last m, hlast⟩
    · by_cases hlv : p (Fin.last m) = Fin.last m
      · have hlt : ∀ i : Fin m, (p i.castSucc).val < m := by
          intro i
          have hne : p i.castSucc ≠ Fin.last m := by
            intro heq; rw [← hlv] at heq
            exact castSucc_ne_last i (hinj i.castSucc (Fin.last m) heq)
          have h1 := (p i.castSucc).isLt
          have h2 : (p i.castSucc).val ≠ m := fun hv => hne (Fin.ext hv)
          omega
        let q : Fin m → Fin m := fun i => ⟨(p i.castSucc).val, hlt i⟩
        have hqinj : ∀ a b : Fin m, q a = q b → a = b := by
          intro a b hab
          have hv1 : (q a).val = (q b).val := congrArg (Fin.val : Fin m → Nat) hab
          have h2 := hinj a.castSucc b.castSucc (Fin.ext hv1)
          have hv2 : a.castSucc.val = b.castSucc.val := congrArg (Fin.val : Fin (m + 1) → Nat) h2
          exact Fin.ext hv2
        have hylt : y.val < m := by
          have hne : y ≠ Fin.last m := fun heq => hlast (hlv.trans heq.symm)
          have h2 : y.val ≠ m := fun hv => hne (Fin.ext hv)
          have h1 := y.isLt; omega
        obtain ⟨x, hx⟩ := ih q hqinj ⟨y.val, hylt⟩
        have hv : (q x).val = y.val := congrArg (Fin.val : Fin m → Nat) hx
        exact ⟨x.castSucc, Fin.ext hv⟩
      · have hlv_lt : (p (Fin.last m)).val < m := by
          have h1 := (p (Fin.last m)).isLt
          have h2 : (p (Fin.last m)).val ≠ m := fun hv => hlv (Fin.ext hv)
          omega
        let q : Fin m → Fin m := fun i =>
          if h : (p i.castSucc).val < m then ⟨(p i.castSucc).val, h⟩
          else ⟨(p (Fin.last m)).val, hlv_lt⟩
        have hqinj : ∀ a b : Fin m, q a = q b → a = b := by
          intro a b hab
          have hv1 : (q a).val = (q b).val := congrArg (Fin.val : Fin m → Nat) hab
          dsimp [q] at hv1
          by_cases ha : (p a.castSucc).val < m <;> by_cases hb : (p b.castSucc).val < m
          · simp only [ha, hb, ↓reduceDIte] at hv1
            have h2 := hinj a.castSucc b.castSucc (Fin.ext hv1)
            have hv2 : a.castSucc.val = b.castSucc.val := congrArg (Fin.val : Fin (m + 1) → Nat) h2
            exact Fin.ext hv2
          · simp only [ha, hb, ↓reduceDIte] at hv1
            exact (castSucc_ne_last a (hinj a.castSucc (Fin.last m) (Fin.ext hv1))).elim
          · simp only [ha, hb, ↓reduceDIte] at hv1
            exact (castSucc_ne_last b (hinj b.castSucc (Fin.last m) (Fin.ext hv1.symm))).elim
          · have hpa : p a.castSucc = Fin.last m := Fin.ext (by have hlt := (p a.castSucc).isLt; simp [Fin.last]; omega)
            have hpb : p b.castSucc = Fin.last m := Fin.ext (by have hlt := (p b.castSucc).isLt; simp [Fin.last]; omega)
            have h2 := hinj a.castSucc b.castSucc (hpa.trans hpb.symm)
            have hv2 : a.castSucc.val = b.castSucc.val := congrArg (Fin.val : Fin (m + 1) → Nat) h2
            exact Fin.ext hv2
        by_cases hy : y = Fin.last m
        · subst hy
          obtain ⟨x, hx⟩ := ih q hqinj ⟨(p (Fin.last m)).val, hlv_lt⟩
          have hv1 : (q x).val = (p (Fin.last m)).val := congrArg (Fin.val : Fin m → Nat) hx
          dsimp [q] at hv1
          by_cases hlt : (p x.castSucc).val < m
          · simp only [hlt, ↓reduceDIte] at hv1
            exact (castSucc_ne_last x (hinj x.castSucc (Fin.last m) (Fin.ext hv1))).elim
          · exact ⟨x.castSucc, Fin.ext (by have hxl := (p x.castSucc).isLt; simp [Fin.last]; omega)⟩
        · have hylt : y.val < m := by
            have h1 := y.isLt; have h2 : y.val ≠ m := fun hv => hy (Fin.ext hv); omega
          obtain ⟨x, hx⟩ := ih q hqinj ⟨y.val, hylt⟩
          have hv1 : (q x).val = y.val := congrArg (Fin.val : Fin m → Nat) hx
          dsimp [q] at hv1
          by_cases hlt : (p x.castSucc).val < m
          · simp only [hlt, ↓reduceDIte] at hv1
            exact ⟨x.castSucc, Fin.ext hv1⟩
          · simp only [hlt, ↓reduceDIte] at hv1
            exact (hlast (Fin.ext hv1)).elim

/-- Bubble-sort induction on values: `sumTuple` is invariant under ANY bijection `π : Fin m → Fin m`! -/
theorem sumTuple_perm {m n : Nat} (π : Fin m → Fin m)
    (hinj : ∀ a b : Fin m, π a = π b → a = b)
    (f : (Fin m → Fin n) → Int) :
    sumTuple m n (fun t => f (fun i => t (π i))) = sumTuple m n f := by
  let invVal : (Fin m → Fin m) → Int := fun p =>
    finSum m fun i => finSum m fun j =>
      if j.val < i.val ∧ (p i).val < (p j).val then 1 else 0
  have hinv_nn : ∀ p : Fin m → Fin m, 0 ≤ invVal p := fun p =>
    finSum_nonneg fun i => finSum_nonneg fun j => by split <;> omega
  -- If `p` is not `id`, find `k` with `k + 1` appearing strictly BEFORE `k` in `p` (`a < b, p a = k+1, p b = k`)!
  have hex_adj_val : ∀ (p : Fin m → Fin m),
      (∀ a b : Fin m, p a = p b → a = b) →
      (∃ i : Fin m, p i ≠ i) →
      ∃ (k : Nat) (hk : k + 1 < m) (a b : Fin m),
        a.val < b.val ∧ p a = ⟨k + 1, hk⟩ ∧ p b = ⟨k, by omega⟩ := by
    intro p hp_inj hnotid
    -- If for every `k + 1 < m`, `pos(k) < pos(k+1)`, then `pos` is strictly increasing -> `pos = id` -> `p = id`!
    apply Classical.byContradiction; intro hno
    have hsurj := fin_surj_of_inj p hp_inj
    have hpos_le : ∀ (k : Nat) (hk : k + 1 < m) (a b : Fin m),
        p a = ⟨k + 1, hk⟩ → p b = ⟨k, by omega⟩ → b.val < a.val := by
      intro k hk a b ha hb
      have hne : a ≠ b := by
        intro heq; subst heq; rw [ha] at hb
        have hv : k + 1 = k := congrArg (Fin.val : Fin m → Nat) hb
        omega
      have hne_v : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
      have hnotlt : ¬ (a.val < b.val) := fun hlt => hno ⟨k, hk, a, b, hlt, ha, hb⟩
      omega
    -- By induction on `k`, `p ⟨k, _⟩ = ⟨k, _⟩`? Even simpler: prove `∀ x, (p x).val ≤ x.val`?
    -- Actually prove `∀ k (hk : k < m), ∃ x, p x = ⟨k, hk⟩ ∧ k ≤ x.val`!
    have hge : ∀ (k : Nat) (hk : k < m) (x : Fin m), p x = ⟨k, hk⟩ → k ≤ x.val := by
      intro k
      induction k with
      | zero => intro _ _ _; omega
      | succ k ih =>
        intro hk x hx
        obtain ⟨y, hy⟩ := hsurj ⟨k, by omega⟩
        have h1 := ih (by omega) y hy
        have h2 := hpos_le k hk x y hx hy
        omega
    -- Wait: `∀ x, (p x).val ≤ x.val` AND `∑ (p x).val = ∑ x.val`? Even simpler: reverse induction gives `x.val ≤ (p x).val`!
    have hle : ∀ (d k : Nat) (hk : k < m), m - 1 - k = d → ∀ x : Fin m, p x = ⟨k, hk⟩ → x.val ≤ k := by
      intro d
      induction d with
      | zero =>
        intro k hk hd x _; have := x.isLt; omega
      | succ d ih =>
        intro k hk hd x hx
        have hk1 : k + 1 < m := by omega
        obtain ⟨y, hy⟩ := hsurj ⟨k + 1, hk1⟩
        have h1 := ih (k + 1) hk1 (by omega) y hy
        have h2 := hpos_le k hk1 y x hy hx
        omega
    obtain ⟨i, hi⟩ := hnotid
    have h1 := hge (p i).val (p i).isLt i rfl
    have h2 := hle (m - 1 - (p i).val) (p i).val (p i).isLt rfl i rfl
    exact hi (Fin.ext (by omega))
  -- Swapping adjacent VALUES `k` and `k+1` via `p' i = swapAdj k hk (p i)` drops `invVal` by EXACTLY 1!
  have hval_drop : ∀ (p : Fin m → Fin m) (hp_inj : ∀ a b, p a = p b → a = b)
      (k : Nat) (hk : k + 1 < m) (a b : Fin m),
      a.val < b.val → p a = ⟨k + 1, hk⟩ → p b = ⟨k, by omega⟩ →
      invVal (fun i => swapAdj k hk (p i)) = invVal p - 1 := by
    intro p hp_inj k hk a b hab ha hb
    let p' : Fin m → Fin m := fun i => swapAdj k hk (p i)
    have hpa : (p a).val = k + 1 := congrArg (Fin.val : Fin m → Nat) ha
    have hpb : (p b).val = k := congrArg (Fin.val : Fin m → Nat) hb
    have hp'a : (p' a).val = k := by dsimp [p', swapAdj]; rw [ha]; simp
    have hp'b : (p' b).val = k + 1 := by dsimp [p', swapAdj]; rw [hb]; simp
    have hpt : ∀ i j : Fin m,
        (if j.val < i.val ∧ (p' i).val < (p' j).val then (1 : Int) else 0) =
        (if j.val < i.val ∧ (p i).val < (p j).val then 1 else 0) -
        (if i = b then if j = a then 1 else 0 else 0) := by
      intro i j
      by_cases hib : i = b
      · rw [hib]
        by_cases hja : j = a
        · rw [hja]; simp [hab, hpa, hpb, hp'a, hp'b]
        · have hne_a : p j ≠ ⟨k + 1, hk⟩ := fun heq => hja (hp_inj j a (heq.trans ha.symm))
          have hne_av : (p j).val ≠ k + 1 := fun hv => hne_a (Fin.ext hv)
          by_cases hjb : j = b
          · rw [hjb]
            have hba : b ≠ a := fun h => hja (hjb.trans h)
            simp [hba, Nat.lt_irrefl]
          · have hne_b : p j ≠ ⟨k, by omega⟩ := fun heq => hjb (hp_inj j b (heq.trans hb.symm))
            have hne_bv : (p j).val ≠ k := fun hv => hne_b (Fin.ext hv)
            have hp'j : (p' j).val = (p j).val := by dsimp [p', swapAdj]; simp [hne_bv, hne_av]
            have hiff : (k + 1 < (p j).val) ↔ (k < (p j).val) := by omega
            simp only [↓reduceIte, hja, Int.sub_zero, hpb, hp'b, hp'j]
            by_cases hc : j.val < b.val ∧ k < (p j).val
            · rw [if_pos ⟨hc.1, hiff.mpr hc.2⟩, if_pos hc]
            · rw [if_neg (fun h => hc ⟨h.1, hiff.mp h.2⟩), if_neg hc]
      · simp only [hib, ↓reduceIte, Int.sub_zero]
        have hne_bi : p i ≠ ⟨k, by omega⟩ := fun heq => hib (hp_inj i b (heq.trans hb.symm))
        have hne_biv : (p i).val ≠ k := fun hv => hne_bi (Fin.ext hv)
        by_cases hia : i = a
        · rw [hia]
          by_cases hjb : j = b
          · rw [hjb]
            have : ¬ (b.val < a.val) := by omega
            simp [this]
          · by_cases hja : j = a
            · rw [hja]; simp
            · have hne_aj : (p j).val ≠ k + 1 := fun hv => hja (hp_inj j a ((Fin.ext hv).trans ha.symm))
              have hne_bj : (p j).val ≠ k := fun hv => hjb (hp_inj j b ((Fin.ext hv).trans hb.symm))
              have hp'j : (p' j).val = (p j).val := by dsimp [p', swapAdj]; simp [hne_bj, hne_aj]
              have hiff : (k < (p j).val) ↔ (k + 1 < (p j).val) := by omega
              simp only [hpa, hp'a, hp'j]
              by_cases hc : j.val < a.val ∧ k + 1 < (p j).val
              · rw [if_pos ⟨hc.1, hiff.mpr hc.2⟩, if_pos hc]
              · rw [if_neg (fun h => hc ⟨h.1, hiff.mp h.2⟩), if_neg hc]
        · have hne_aiv : (p i).val ≠ k + 1 := fun hv => hia (hp_inj i a ((Fin.ext hv).trans ha.symm))
          have hp'i : (p' i).val = (p i).val := by dsimp [p', swapAdj]; simp [hne_biv, hne_aiv]
          have hiff : ((p i).val < (p' j).val) ↔ ((p i).val < (p j).val) := by
            dsimp [p', swapAdj]
            by_cases h1 : (p j).val = k
            · simp [h1]; omega
            · by_cases h2 : (p j).val = k + 1
              · simp [h1, h2]; omega
              · simp [h1, h2]
          simp only [hp'i]
          by_cases hc : j.val < i.val ∧ (p i).val < (p j).val
          · rw [if_pos ⟨hc.1, hiff.mpr hc.2⟩, if_pos hc]
          · rw [if_neg (fun h => hc ⟨h.1, hiff.mp h.2⟩), if_neg hc]
    dsimp [invVal]
    rw [finSum_congr (fun i => by rw [finSum_congr (fun j => hpt i j), finSum_sub]), finSum_sub]
    have h1 : finSum m (fun i => finSum m (fun j => if i = b then if j = a then (1 : Int) else 0 else 0)) = 1 := by
      have ha_eq : ∀ i : Fin m, finSum m (fun j => if i = b then if j = a then (1 : Int) else 0 else 0) =
          if i = b then 1 else 0 := by
        intro i; by_cases hi : i = b
        · subst hi; simp [finSum_ite_eq]
        · simp [hi, finSum_zero]
      rw [finSum_congr ha_eq, finSum_ite_eq]
    rw [h1]
  -- Strong induction on `K : Nat` with `invVal p ≤ K`!
  have strong : ∀ (K : Nat) (p : Fin m → Fin m),
      invVal p ≤ (K : Int) → (∀ a b : Fin m, p a = p b → a = b) →
      sumTuple m n (fun t => f (fun i => t (p i))) = sumTuple m n f := by
    intro K
    induction K with
    | zero =>
      intro p hK hp_inj
      by_cases hid : ∀ i : Fin m, p i = i
      · exact sumTuple_congr fun t => congrArg f (funext fun i => congrArg t (hid i))
      · have hnotid : ∃ i : Fin m, p i ≠ i := by
          apply Classical.byContradiction; intro hno; apply hid; intro i; apply Decidable.byContradiction; intro hne; exact hno ⟨i, hne⟩
        obtain ⟨k, hk, a, b, hab, ha, hb⟩ := hex_adj_val p hp_inj hnotid
        have hd := hval_drop p hp_inj k hk a b hab ha hb
        have hnn := hinv_nn (fun i => swapAdj k hk (p i))
        omega
    | succ K ih =>
      intro p hK hp_inj
      by_cases hid : ∀ i : Fin m, p i = i
      · exact sumTuple_congr fun t => congrArg f (funext fun i => congrArg t (hid i))
      · have hnotid : ∃ i : Fin m, p i ≠ i := by
          apply Classical.byContradiction; intro hno; apply hid; intro i; apply Decidable.byContradiction; intro hne; exact hno ⟨i, hne⟩
        obtain ⟨k, hk, a, b, hab, ha, hb⟩ := hex_adj_val p hp_inj hnotid
        let p' : Fin m → Fin m := fun i => swapAdj k hk (p i)
        have hp'_inj : ∀ x y : Fin m, p' x = p' y → x = y := by
          intro x y hxy
          have hsw_inv : ∀ z : Fin m, swapAdj k hk (swapAdj k hk z) = z := by
            intro z; dsimp [swapAdj]
            by_cases c1 : z.val = k
            · have hne : k + 1 ≠ k := by omega
              simp only [c1, hne, ↓reduceDIte]
              exact Fin.ext (by simp [c1])
            · by_cases c2 : z.val = k + 1
              · simp only [c1, c2, ↓reduceDIte]
                exact Fin.ext (by simp [c2])
              · simp [c1, c2]
          have h1 := congrArg (swapAdj k hk) hxy
          rw [hsw_inv (p x), hsw_inv (p y)] at h1
          exact hp_inj x y h1
        have hd := hval_drop p hp_inj k hk a b hab ha hb
        change invVal p' = invVal p - 1 at hd
        have hih := ih p' (by omega) hp'_inj
        have hsw := sumTuple_swap_adj k hk (fun t => f (fun i => t (p i)))
        rw [← hsw]
        exact hih
  exact strong (invVal π).toNat π (by have := hinv_nn π; omega) hinj

end NutzV9.Symmetry
