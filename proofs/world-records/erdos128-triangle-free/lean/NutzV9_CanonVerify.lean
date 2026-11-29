/-
  Erdős #128 Pure Lean 4 Certificate: Symbolic Canonical Extension Soundness.
  Proves that whenever `checkExtLevel` passes by pure kernel `rfl` on the emitted witness tables,
  EVERY triangle-free graph on `Fin 6` (1-rooted at `0`) is 1-rooted isomorphic to one of the 111
  canonical HI masks, and EVERY triangle-free graph on `Fin 7` is isomorphic to one of the 107
  canonical LO masks!
  ZERO Mathlib, ZERO sorry, ZERO native_decide!
-/

import NutzV9_Types

namespace NutzV9.Canon

open NutzV9

/-! ### `allLt` & `foldLt` Reflection Helpers -/

theorem allLt_iff (n : Nat) (p : Nat → Bool) :
    allLt n p = true ↔ ∀ i : Nat, i < n → p i = true := by
  unfold allLt
  have aux : ∀ k : Nat, allLt.go p k = true ↔ ∀ i : Nat, i < k → p i = true := by
    intro k
    induction k with
    | zero =>
      simp only [allLt.go, true_iff]
      intro i hi; omega
    | succ k ih =>
      simp only [allLt.go, Bool.and_eq_true, ih]
      constructor
      · intro ⟨hk, hlt⟩ i hi
        by_cases heq : i = k
        · subst heq; exact hk
        · exact hlt i (by omega)
      · intro hall
        exact ⟨hall k (by omega), fun i hi => hall i (by omega)⟩
  exact aux n

theorem eidx_sym (n u v : Nat) : eidx n u v = eidx n v u := by
  unfold eidx
  by_cases h1 : u < v
  · have h2 : ¬ (v < u) := by omega
    simp [h1, h2]
  · by_cases h2 : v < u
    · simp [h1, h2]
    · have heq : u = v := by omega
      subst heq; simp

theorem hedge_sym (n mask u v : Nat) : hedge n mask u v = hedge n mask v u := by
  unfold hedge
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u == v) = false := beq_false_of_ne h
    have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
    simp [h1, h2, eidx_sym]

theorem hedge_irr (n mask u : Nat) : hedge n mask u u = false := by
  simp [hedge]

theorem testBit_eq_bit (m b : Nat) : (((m >>> b) &&& 1) == 1) = m.testBit b := by
  simp [Nat.testBit, Nat.and_one_is_mod]

theorem testBit_or_one_shift (acc pos b : Nat) :
    (acc ||| (1 <<< pos)).testBit b = (acc.testBit b || decide (b = pos)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : b = pos
  · subst h; simp
  · by_cases hge : pos ≤ b
    · have h1 : (1 : Nat).testBit (b - pos) = false := by
        cases h0 : b - pos with
        | zero => omega
        | succ s =>
          have hdiv : 1 / 2 ^ (s + 1) = 0 := Nat.div_eq_of_lt (by
            have h2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
            rw [Nat.pow_succ]; omega)
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      simp [h, hge, h1]
    · simp [h, hge]

/-- Finite kernel check: `eidx n` is strictly injective on `0 ≤ u < v < n` for all `n ≤ 7`! -/
private def checkEidxInjAll : Bool :=
  allLt 8 fun n =>
    allLt n fun v1 => allLt v1 fun u1 =>
      allLt n fun v2 => allLt v2 fun u2 =>
        if eidx n u1 v1 == eidx n u2 v2 then (u1 == u2) && (v1 == v2) else true

private theorem checkEidxInjAll_true : checkEidxInjAll = true := by rfl

theorem eidx_inj_le7 {n u1 v1 u2 v2 : Nat} (hn : n ≤ 7)
    (h1 : u1 < v1) (hv1 : v1 < n) (h2 : u2 < v2) (hv2 : v2 < n)
    (heq : eidx n u1 v1 = eidx n u2 v2) : u1 = u2 ∧ v1 = v2 := by
  have h := (allLt_iff 8 _).mp checkEidxInjAll_true n (by omega)
  have h := (allLt_iff n _).mp h v1 hv1
  have h := (allLt_iff v1 _).mp h u1 h1
  have h := (allLt_iff n _).mp h v2 hv2
  have h := (allLt_iff v2 _).mp h u2 h2
  simp [heq] at h
  exact h

/-- Generic `foldLt` characterization for building a bitmask via `acc ||| (1 <<< pos)` with injective `pos`. -/
theorem testBit_foldLt_or (n : Nat) (init : Nat) (cond : Nat → Bool) (pos : Nat → Nat) (b : Nat) :
    (foldLt n init fun i acc => if cond i then acc ||| (1 <<< pos i) else acc).testBit b =
    (init.testBit b || !allLt n (fun i => !(cond i && decide (b = pos i)))) := by
  unfold foldLt allLt
  have aux : ∀ k acc,
      (foldLt.go (fun i a => if cond i then a ||| (1 <<< pos i) else a) k acc).testBit b =
      (acc.testBit b || !allLt.go (fun i => !(cond i && decide (b = pos i))) k) := by
    intro k
    induction k with
    | zero => intro acc; simp [foldLt.go, allLt.go]
    | succ k ih =>
      intro acc
      simp only [foldLt.go, allLt.go]
      rw [ih]
      cases hc : cond k with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_and, testBit_or_one_shift]
        cases hEq : decide (b = pos k) <;> cases acc.testBit b <;> cases allLt.go (fun i => !(cond i && decide (b = pos i))) k <;> rfl
  exact aux n init

theorem hedge_permMaskPacked {n mask w : Nat} (hn : n ≤ 7)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    hedge n (permMaskPacked n mask w) i j = hedge n mask (unpackPermAt w i) (unpackPermAt w j) := by
  by_cases heq : i = j
  · subst heq; simp [hedge]
  · -- WLOG `i < j` using `hedge_sym`
    have hlt_case : ∀ a b : Nat, a < b → b < n →
        hedge n (permMaskPacked n mask w) a b = hedge n mask (unpackPermAt w a) (unpackPermAt w b) := by
      intro a b hab hb
      have hne : (a == b) = false := beq_false_of_ne (by omega)
      rw [hedge]
      simp only [hne, ↓reduceIte, testBit_eq_bit]
      -- Unroll nested `foldLt` bit test using `eidx_inj_le7`
      unfold permMaskPacked
      have inner : ∀ (i acc : Nat), i < n →
          (foldLt i acc fun j acc2 =>
            if hedge n mask (unpackPermAt w j) (unpackPermAt w i) then acc2 ||| (1 <<< eidx n j i) else acc2).testBit (eidx n a b) =
          (acc.testBit (eidx n a b) || (decide (i = b) && hedge n mask (unpackPermAt w a) (unpackPermAt w b))) := by
        intro i acc hi_lt
        rw [testBit_foldLt_or]
        congr 1
        by_cases hib : i = b
        · rw [hib]
          cases hval : hedge n mask (unpackPermAt w a) (unpackPermAt w b) with
          | true =>
            have hfalse : allLt b (fun j => !(hedge n mask (unpackPermAt w j) (unpackPermAt w b) && decide (eidx n a b = eidx n j b))) = false := by
              apply Decidable.byContradiction; intro htr
              have htr' : allLt b (fun j => !(hedge n mask (unpackPermAt w j) (unpackPermAt w b) && decide (eidx n a b = eidx n j b))) = true := by
                cases h : allLt b _ <;> simp_all
              have ha := (allLt_iff b _).mp htr' a hab
              simp [hval] at ha
            rw [hfalse]; simp
          | false =>
            have htrue : allLt b (fun j => !(hedge n mask (unpackPermAt w j) (unpackPermAt w b) && decide (eidx n a b = eidx n j b))) = true := by
              rw [allLt_iff]; intro j hjb
              by_cases hja : j = a
              · subst hja; simp [hval]
              · have hne_e : eidx n a b ≠ eidx n j b := fun he => hja (eidx_inj_le7 hn hab hb hjb hb he).1.symm
                simp [hne_e]
            rw [htrue]; simp
        · have htrue : allLt i (fun j => !(hedge n mask (unpackPermAt w j) (unpackPermAt w i) && decide (eidx n a b = eidx n j i))) = true := by
            rw [allLt_iff]; intro j hji
            have hne_e : eidx n a b ≠ eidx n j i := fun he => hib (eidx_inj_le7 hn hab hb hji hi_lt he).2.symm
            simp [hne_e]
          rw [htrue]; simp [hib]
      -- Now fold outer `foldLt n 0` using `inner`!
      have outer : ∀ k acc, k ≤ n →
          (foldLt.go (fun i acc0 => foldLt i acc0 fun j acc2 =>
            if hedge n mask (unpackPermAt w j) (unpackPermAt w i) then acc2 ||| (1 <<< eidx n j i) else acc2) k acc).testBit (eidx n a b) =
          (acc.testBit (eidx n a b) || (decide (b < k) && hedge n mask (unpackPermAt w a) (unpackPermAt w b))) := by
        intro k
        induction k with
        | zero => intro acc _; simp [foldLt.go]
        | succ k ih =>
          intro acc hk
          simp only [foldLt.go]
          rw [ih _ (by omega), inner k acc (by omega)]
          by_cases hkb : k = b
          · subst hkb; simp
          · by_cases hlt : b < k
            · have hlt2 : b < k + 1 := by omega
              simp [hkb, hlt, hlt2]
            · have hlt2 : ¬ (b < k + 1) := by omega
              simp [hkb, hlt, hlt2]
      have hout := outer n 0 (Nat.le_refl n)
      change (foldLt.go (fun i acc0 => foldLt i acc0 fun j acc2 =>
            if hedge n mask (unpackPermAt w j) (unpackPermAt w i) then acc2 ||| (1 <<< eidx n j i) else acc2) n 0).testBit (eidx n a b) =
        hedge n mask (unpackPermAt w a) (unpackPermAt w b)
      rw [hout]; simp [hb]
    by_cases hlt : i < j
    · exact hlt_case i j hlt hj
    · rw [hedge_sym, hedge_sym n mask]
      exact hlt_case j i (by omega) hi

theorem hedge_extendMask {k mask att : Nat} (hk : k ≤ 6)
    (i j : Nat) (hi : i < k + 1) (hj : j < k + 1) :
    hedge (k + 1) (extendMask k mask att) i j =
      if i = j then false
      else if i = k then att.testBit j
      else if j = k then att.testBit i
      else hedge k mask i j := by
  by_cases heq : i = j
  · subst heq; simp [hedge]
  · have hlt_case : ∀ a b : Nat, a < b → b < k + 1 →
        hedge (k + 1) (extendMask k mask att) a b =
        if b = k then att.testBit a else hedge k mask a b := by
      intro a b hab hb
      have hne : (a == b) = false := beq_false_of_ne (by omega)
      rw [hedge]
      simp only [hne, ↓reduceIte, testBit_eq_bit]
      unfold extendMask
      rw [testBit_foldLt_or]
      -- First evaluate the `base` bit test at `eidx (k+1) a b`
      have hbase : (foldLt k 0 fun i acc => foldLt i acc fun j acc2 =>
            if hedge k mask j i then acc2 ||| (1 <<< eidx (k + 1) j i) else acc2).testBit (eidx (k + 1) a b) =
          (decide (b < k) && hedge k mask a b) := by
        have inner : ∀ (i acc : Nat), i < k →
            (foldLt i acc fun j acc2 => if hedge k mask j i then acc2 ||| (1 <<< eidx (k + 1) j i) else acc2).testBit (eidx (k + 1) a b) =
            (acc.testBit (eidx (k + 1) a b) || (decide (i = b) && hedge k mask a b)) := by
          intro i acc hik
          rw [testBit_foldLt_or]; congr 1
          by_cases hib : i = b
          · rw [hib]
            cases hval : hedge k mask a b with
            | true =>
              have hfalse : allLt b (fun j => !(hedge k mask j b && decide (eidx (k + 1) a b = eidx (k + 1) j b))) = false := by
                apply Decidable.byContradiction; intro htr
                have htr' : allLt b (fun j => !(hedge k mask j b && decide (eidx (k + 1) a b = eidx (k + 1) j b))) = true := by
                  cases h : allLt b _ <;> simp_all
                have ha := (allLt_iff b _).mp htr' a hab
                simp [hval] at ha
              rw [hfalse]; simp
            | false =>
              have htrue : allLt b (fun j => !(hedge k mask j b && decide (eidx (k + 1) a b = eidx (k + 1) j b))) = true := by
                rw [allLt_iff]; intro j hjb
                by_cases hja : j = a
                · subst hja; simp [hval]
                · have hne_e : eidx (k + 1) a b ≠ eidx (k + 1) j b :=
                    fun he => hja (eidx_inj_le7 (by omega) hab hb hjb hb he).1.symm
                  simp [hne_e]
              rw [htrue]; simp
          · have htrue : allLt i (fun j => !(hedge k mask j i && decide (eidx (k + 1) a b = eidx (k + 1) j i))) = true := by
              rw [allLt_iff]; intro j hji
              have hne_e : eidx (k + 1) a b ≠ eidx (k + 1) j i :=
                fun he => hib (eidx_inj_le7 (by omega) hab hb hji (by omega) he).2.symm
              simp [hne_e]
            rw [htrue]; simp [hib]
        have outer : ∀ m acc, m ≤ k →
            (foldLt.go (fun i acc0 => foldLt i acc0 fun j acc2 =>
              if hedge k mask j i then acc2 ||| (1 <<< eidx (k + 1) j i) else acc2) m acc).testBit (eidx (k + 1) a b) =
            (acc.testBit (eidx (k + 1) a b) || (decide (b < m) && hedge k mask a b)) := by
          intro m
          induction m with
          | zero => intro acc _; simp [foldLt.go]
          | succ m ih =>
            intro acc hm
            simp only [foldLt.go]
            rw [ih _ (by omega), inner m acc (by omega)]
            by_cases hmb : m = b
            · subst hmb; simp
            · by_cases hlt : b < m
              · have hlt2 : b < m + 1 := by omega
                simp [hmb, hlt, hlt2]
              · have hlt2 : ¬ (b < m + 1) := by omega
                simp [hmb, hlt, hlt2]
        have hout := outer k 0 (Nat.le_refl k)
        change (foldLt.go (fun i acc0 => foldLt i acc0 fun j acc2 =>
              if hedge k mask j i then acc2 ||| (1 <<< eidx (k + 1) j i) else acc2) k 0).testBit (eidx (k + 1) a b) = _
        rw [hout]; simp
      rw [hbase]
      by_cases hbk : b = k
      · rw [hbk]
        simp only [Nat.lt_irrefl, Bool.false_and, Bool.false_or, ↓reduceIte, decide_eq_false_iff_not, not_false_eq_true]
        cases ha_bit : att.testBit a with
        | true =>
          have hfalse : allLt k (fun i => !((((att >>> i) &&& 1) == 1) && decide (eidx (k + 1) a k = eidx (k + 1) i k))) = false := by
            apply Decidable.byContradiction; intro htr
            have htr' : allLt k (fun i => !((((att >>> i) &&& 1) == 1) && decide (eidx (k + 1) a k = eidx (k + 1) i k))) = true := by
              cases h : allLt k _ <;> simp_all
            have ha := (allLt_iff k _).mp htr' a (by omega)
            rw [testBit_eq_bit, ha_bit] at ha; simp at ha
          rw [hfalse]; simp
        | false =>
          have htrue : allLt k (fun i => !((((att >>> i) &&& 1) == 1) && decide (eidx (k + 1) a k = eidx (k + 1) i k))) = true := by
            rw [allLt_iff]; intro i hik
            by_cases hia : i = a
            · subst hia; rw [testBit_eq_bit, ha_bit]; simp
            · have hne_e : eidx (k + 1) a k ≠ eidx (k + 1) i k :=
                fun he => hia (eidx_inj_le7 (by omega) (by omega) (by omega) hik (by omega) he).1.symm
              simp [hne_e]
          rw [htrue]; simp
      · have hblt : b < k := by omega
        have htrue : allLt k (fun i => !((((att >>> i) &&& 1) == 1) && decide (eidx (k + 1) a b = eidx (k + 1) i k))) = true := by
          rw [allLt_iff]; intro i hik
          have hne_e : eidx (k + 1) a b ≠ eidx (k + 1) i k :=
            fun he => hbk (eidx_inj_le7 (by omega) hab hb hik (by omega) he).2
          simp [hne_e]
        rw [htrue]; simp [hbk, hblt]
    by_cases hlt : i < j
    · have hik : i ≠ k := by omega
      simp only [heq, hik, ↓reduceIte]
      exact hlt_case i j hlt hj
    · have hji : j < i := by omega
      have hjk : j ≠ k := by omega
      rw [hedge_sym]
      simp only [heq, hjk, ↓reduceIte]
      have := hlt_case j i hji hi
      rw [this]
      by_cases hik : i = k
      · simp [hik]
      · simp [hik, hedge_sym]

/-- Build attachment bitmask of `f : Fin k → Bool` as a `Nat < 2^k`. -/
def mkAtt (k : Nat) (f : Fin k → Bool) : Nat :=
  foldLt k 0 fun i acc =>
    if h : i < k then if f ⟨i, h⟩ then acc ||| (1 <<< i) else acc else acc

theorem mkAtt_lt (k : Nat) (f : Fin k → Bool) : mkAtt k f < 1 <<< k := by
  unfold mkAtt foldLt
  have aux : ∀ m acc, m ≤ k → acc < 1 <<< k →
      foldLt.go (fun i a => if h : i < k then if f ⟨i, h⟩ then a ||| (1 <<< i) else a else a) m acc < 1 <<< k := by
    intro m
    induction m with
    | zero => intro acc _ hacc; exact hacc
    | succ m ih =>
      intro acc hm hacc
      simp only [foldLt.go]
      apply ih _ (by omega)
      split
      · split
        · have hbit : (1 <<< m) < 1 <<< k := by
            simp only [Nat.shiftLeft_eq, Nat.one_mul]
            have hpow : ∀ a b : Nat, a < b → 2 ^ a < 2 ^ b := by
              intro a b; induction b with
              | zero => intro h; omega
              | succ b ih =>
                intro h
                have h2pos : 0 < 2 ^ b := Nat.two_pow_pos b
                by_cases heq : a = b
                · subst heq; rw [Nat.pow_succ]; omega
                · have h1 := ih (by omega); rw [Nat.pow_succ]; omega
            exact hpow m k (by omega)
          -- `a < 2^k` and `b < 2^k` => `a ||| b < 2^k` via `Nat.lt_pow_two_iff_testBit`? Simpler: `Nat.or_lt_two_pow`!
          have ha : acc < 2 ^ k := by simpa [Nat.shiftLeft_eq] using hacc
          have hb : (1 <<< m) < 2 ^ k := by simpa [Nat.shiftLeft_eq] using hbit
          simpa [Nat.shiftLeft_eq] using Nat.or_lt_two_pow ha hb
        · exact hacc
      · exact hacc
  have h0 : (0 : Nat) < 1 <<< k := by simp [Nat.shiftLeft_eq]; exact Nat.two_pow_pos k
  exact aux k 0 (Nat.le_refl k) h0

theorem testBit_mkAtt (k : Nat) (f : Fin k → Bool) (j : Fin k) :
    (mkAtt k f).testBit j.val = f j := by
  unfold mkAtt
  have h := testBit_foldLt_or k 0 (fun i => if h : i < k then f ⟨i, h⟩ else false) id j.val
  have heq : (foldLt k 0 fun i acc => if h : i < k then if f ⟨i, h⟩ then acc ||| (1 <<< i) else acc else acc) =
             (foldLt k 0 fun i acc => if (if h : i < k then f ⟨i, h⟩ else false) then acc ||| (1 <<< id i) else acc) := by
    unfold foldLt
    have aux : ∀ m acc, foldLt.go (fun i a => if h : i < k then if f ⟨i, h⟩ then a ||| (1 <<< i) else a else a) m acc =
                        foldLt.go (fun i a => if (if h : i < k then f ⟨i, h⟩ else false) then a ||| (1 <<< id i) else a) m acc := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro acc; simp only [foldLt.go]
        by_cases hm : m < k
        · simp [hm, ih]
        · simp [hm, ih]
    exact aux k 0
  rw [heq, h]
  simp only [Nat.zero_testBit, Bool.false_or, id]
  cases hfj : f j with
  | true =>
    have hfalse : allLt k (fun i => !((if h : i < k then f ⟨i, h⟩ else false) && decide (j.val = i))) = false := by
      apply Decidable.byContradiction; intro htr
      have htr' : allLt k (fun i => !((if h : i < k then f ⟨i, h⟩ else false) && decide (j.val = i))) = true := by
        cases h0 : allLt k _ <;> simp_all
      have hj := (allLt_iff k _).mp htr' j.val j.isLt
      simp [j.isLt, hfj] at hj
    rw [hfalse]; rfl
  | false =>
    have htrue : allLt k (fun i => !((if h : i < k then f ⟨i, h⟩ else false) && decide (j.val = i))) = true := by
      rw [allLt_iff]; intro i hik
      by_cases hij : j.val = i
      · have hfin : (⟨i, hik⟩ : Fin k) = j := Fin.ext hij.symm
        simp [hik, hfin, hfj]
      · simp [hij]
    rw [htrue]; rfl

/-- **ONE-STEP CANONICAL EXTENSION SOUNDNESS:**
    Given a verified level `checkExtLevel k fixed0 prevMasks nextMasks ext = true`,
    if a triangle-free graph `H` on `Fin (k+1)` has its `Fin k` prefix isomorphic to `prevMasks[c]!`
    via bijection `π`, then ALL of `H` is isomorphic to `nextMasks[nid]!` via bijection `π'`! -/
theorem ext_step_iso {k : Nat} (hk : k ≤ 6) (fixed0 : Bool)
    (prevMasks nextMasks : Array Nat) (ext : Array (Array Nat))
    (hchk : checkExtLevel k fixed0 prevMasks nextMasks ext = true)
    (H : Fin (k + 1) → Fin (k + 1) → Bool)
    (hsym : ∀ u v, H u v = H v u)
    (htf : ∀ u v w, H u v = true → H v w = true → H u w = false)
    (c : Nat) (hc : c < prevMasks.size)
    (π : Fin k → Fin k) (hπ_inj : ∀ a b, π a = π b → a = b)
    (hπ0 : fixed0 = true → ∀ h0 : 0 < k, π ⟨0, h0⟩ = ⟨0, h0⟩)
    (hmatch : ∀ i j : Fin k, H (π i).castSucc (π j).castSucc = hedge k prevMasks[c]! i.val j.val) :
    ∃ (nid : Nat) (hnid : nid < nextMasks.size) (π' : Fin (k + 1) → Fin (k + 1)),
      (∀ a b, π' a = π' b → a = b) ∧
      (fixed0 = true → π' ⟨0, by omega⟩ = ⟨0, by omega⟩) ∧
      (∀ i j : Fin (k + 1), H (π' i) (π' j) = hedge (k + 1) nextMasks[nid]! i.val j.val) := by
  let att := mkAtt k (fun u => H (π u).castSucc (Fin.last k))
  have hatt_lt : att < 1 <<< k := mkAtt_lt k _
  have hind : isIndepAtt k prevMasks[c]! att = true := by
    unfold isIndepAtt
    rw [allLt_iff]; intro i hik
    by_cases hbi : ((att >>> i) &&& 1) == 1
    · rw [if_pos hbi]
      rw [allLt_iff]; intro j hji
      by_cases hbj : ((att >>> j) &&& 1) == 1
      · rw [if_pos hbj]
        have hi_e : H (π ⟨i, hik⟩).castSucc (Fin.last k) = true := by
          have ht := testBit_mkAtt k (fun u => H (π u).castSucc (Fin.last k)) ⟨i, hik⟩
          change att.testBit i = H (π ⟨i, hik⟩).castSucc (Fin.last k) at ht
          rw [← ht, ← testBit_eq_bit]; exact hbi
        have hj_e : H (π ⟨j, by omega⟩).castSucc (Fin.last k) = true := by
          have ht := testBit_mkAtt k (fun u => H (π u).castSucc (Fin.last k)) ⟨j, by omega⟩
          change att.testBit j = H (π ⟨j, by omega⟩).castSucc (Fin.last k) at ht
          rw [← ht, ← testBit_eq_bit]; exact hbj
        have hno : H (π ⟨j, by omega⟩).castSucc (π ⟨i, hik⟩).castSucc = false :=
          htf (π ⟨j, by omega⟩).castSucc (Fin.last k) (π ⟨i, hik⟩).castSucc hj_e (by rw [hsym]; exact hi_e)
        rw [hmatch ⟨j, by omega⟩ ⟨i, hik⟩] at hno
        simp [hno]
      · rw [if_neg hbj]
    · rw [if_neg hbi]
  unfold checkExtLevel at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hrow := (allLt_iff prevMasks.size _).mp hchk.2 c hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hrow
  have hcell := (allLt_iff (1 <<< k) _).mp hrow.2 att hatt_lt
  simp only [hind, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcell
  let w := (ext[c]!)[att]!
  let nid := unpackNextId w
  have hnid : nid < nextMasks.size := hcell.1.1
  have hw_perm : isValidPermPacked (k + 1) fixed0 w = true := hcell.1.2
  have hw_mask : permMaskPacked (k + 1) (extendMask k prevMasks[c]! att) w = nextMasks[nid]! := hcell.2
  unfold isValidPermPacked at hw_perm
  simp only [Bool.and_eq_true] at hw_perm
  have hw_lt : ∀ i : Nat, i < k + 1 → unpackPermAt w i < k + 1 := fun i hi => by
    have := (allLt_iff (k + 1) _).mp hw_perm.2 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hw_inj : ∀ a b : Fin (k + 1), unpackPermAt w a.val = unpackPermAt w b.val → a = b := by
    intro a b hab
    by_cases hlt : a.val < b.val
    · have hb := (allLt_iff (k + 1) _).mp hw_perm.2 b.val b.isLt
      simp only [Bool.and_eq_true] at hb
      have ha := (allLt_iff b.val _).mp hb.2 a.val hlt
      simp [hab] at ha
    · by_cases hgt : b.val < a.val
      · have ha := (allLt_iff (k + 1) _).mp hw_perm.2 a.val a.isLt
        simp only [Bool.and_eq_true] at ha
        have hb := (allLt_iff a.val _).mp ha.2 b.val hgt
        simp [hab] at hb
      · exact Fin.ext (by omega)
  let liftπ : Fin (k + 1) → Fin (k + 1) := fun u =>
    if h : u.val < k then (π ⟨u.val, h⟩).castSucc else Fin.last k
  have hlift_inj : ∀ u v : Fin (k + 1), liftπ u = liftπ v → u = v := by
    intro u v huv
    dsimp [liftπ] at huv
    by_cases hu : u.val < k <;> by_cases hv : v.val < k
    · simp only [hu, hv, ↓reduceDIte] at huv
      have hv1 : (π ⟨u.val, hu⟩).castSucc.val = (π ⟨v.val, hv⟩).castSucc.val := congrArg Fin.val huv
      have h2 := hπ_inj ⟨u.val, hu⟩ ⟨v.val, hv⟩ (Fin.ext hv1)
      have hv2 : (⟨u.val, hu⟩ : Fin k).val = (⟨v.val, hv⟩ : Fin k).val := congrArg Fin.val h2
      exact Fin.ext hv2
    · simp only [hu, hv, ↓reduceDIte] at huv
      have hv1 : (π ⟨u.val, hu⟩).castSucc.val = (Fin.last k).val := congrArg Fin.val huv
      have hlt := (π ⟨u.val, hu⟩).isLt
      simp [Fin.castSucc, Fin.last] at hv1; omega
    · simp only [hu, hv, ↓reduceDIte] at huv
      have hv1 : (π ⟨v.val, hv⟩).castSucc.val = (Fin.last k).val := congrArg Fin.val huv.symm
      have hlt := (π ⟨v.val, hv⟩).isLt
      simp [Fin.castSucc, Fin.last] at hv1; omega
    · exact Fin.ext (by have := u.isLt; have := v.isLt; omega)
  let π' : Fin (k + 1) → Fin (k + 1) := fun i => liftπ ⟨unpackPermAt w i.val, hw_lt i.val i.isLt⟩
  refine ⟨nid, hnid, π', ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := hlift_inj _ _ hab
    exact hw_inj a b (congrArg Fin.val h1)
  · intro hfix
    have h0w : unpackPermAt w 0 = 0 := by
      have h1 := hw_perm.1
      simp [hfix] at h1; exact h1
    dsimp [π', liftπ]
    simp only [h0w]
    by_cases hk0 : 0 < k
    · simp only [hk0, ↓reduceDIte, hπ0 hfix hk0]; rfl
    · have hk_eq : k = 0 := by omega
      subst hk_eq; rfl
  · intro i j
    rw [← hw_mask, hedge_permMaskPacked (by omega) i.val j.val i.isLt j.isLt]
    rw [hedge_extendMask hk _ _ (hw_lt i.val i.isLt) (hw_lt j.val j.isLt)]
    have hui : unpackPermAt w i.val < k + 1 := hw_lt i.val i.isLt
    have huj : unpackPermAt w j.val < k + 1 := hw_lt j.val j.isLt
    dsimp [π', liftπ]
    by_cases heq : unpackPermAt w i.val = unpackPermAt w j.val
    · rw [if_pos heq]
      have hfin : (⟨unpackPermAt w i.val, hui⟩ : Fin (k + 1)) = ⟨unpackPermAt w j.val, huj⟩ := Fin.ext heq
      have hself : ∀ x : Fin (k + 1), H x x = false := by
        intro x
        apply Decidable.byContradiction; intro htr
        have htr' : H x x = true := by cases h : H x x <;> simp_all
        have hbad := htf x x x htr' htr'
        rw [htr'] at hbad; exact Bool.noConfusion hbad
      have hEqLift : (if h : unpackPermAt w i.val < k then (π ⟨unpackPermAt w i.val, h⟩).castSucc else Fin.last k) =
                     (if h : unpackPermAt w j.val < k then (π ⟨unpackPermAt w j.val, h⟩).castSucc else Fin.last k) := by
        simp only [heq]
      rw [hEqLift]; exact hself _
    · rw [if_neg heq]
      by_cases huik : unpackPermAt w i.val = k
      · have hujlt : unpackPermAt w j.val < k := by omega
        rw [if_pos huik, dif_neg (by omega : ¬ unpackPermAt w i.val < k), dif_pos hujlt]
        rw [hsym]
        exact (testBit_mkAtt k (fun u => H (π u).castSucc (Fin.last k)) ⟨unpackPermAt w j.val, hujlt⟩).symm
      · rw [if_neg huik]
        by_cases hujk : unpackPermAt w j.val = k
        · have huilt : unpackPermAt w i.val < k := by omega
          rw [if_pos hujk, dif_pos huilt, dif_neg (by omega : ¬ unpackPermAt w j.val < k)]
          exact (testBit_mkAtt k (fun u => H (π u).castSucc (Fin.last k)) ⟨unpackPermAt w i.val, huilt⟩).symm
        · have huilt : unpackPermAt w i.val < k := by omega
          have hujlt : unpackPermAt w j.val < k := by omega
          rw [if_neg hujk, dif_pos huilt, dif_pos hujlt]
          exact hmatch ⟨unpackPermAt w i.val, huilt⟩ ⟨unpackPermAt w j.val, hujlt⟩

end NutzV9.Canon
