module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Furstenberg-Sarkozy Square-Difference-Free Lower Bound Certificate

This self-contained file formally verifies, using Lean 4's trusted kernel and standard
Mathlib axioms only (no placeholders, no external/native evaluation, no custom axioms):

1. **Rigorous Fixed-Point Real Logarithm Soundness (`logPosLo_le_log`, `log_le_logPosHi`,
   `negLogLo_le_neg_log`, `neg_log_le_negLogHi`):**
   Proves from elementary calculus (`HasDerivAt` + `monotoneOn_of_deriv_nonneg`) that
   a 17-term pure-`Nat` fixed-point `2^64`-scaled rational hyperbolic-arctangent evaluator
   encloses `Real.log (n / d)` to better than `10^-17` accuracy for all positive `n, d`.
2. **Exact 31-State Binary Automaton Geometry (`binaryAutomaton_geometry_valid`):**
   Verifies all 31 states, 122 branches, and 380 exact rational window containment and
   cyclic mod-8 interval ordering inequalities.
3. **Exact Real Perron Spectral Growth (`binaryAutomaton_perron_real`, `growth_exceeds_four_pow_alpha`):**
   Certifies via `Real.rpow` and `Real.log` that every branch scale satisfies its
   rational power lower bound, all 31 Perron rows strictly exceed `a * v_i`, and
   `a > 4 ^ alphaRecord` where `alphaRecord = 7580758319355759 / 10^16`.
4. **Exact Paley Prime Chains & 9-Component Global Budget (`paley_chains_valid`,
   `crt_primes_distinct_and_prime`, `global_nine_component_budget`, `alpha_record_beats_baseline`):**
   Verifies all 6 Paley prime chains (`p in {3, 7, 11, 31, 59, 103}`, explicit square-root
   witnesses for all 122 ordered pairs `i < j`, hence all 244 ordered pairs since `p = 3 mod 4`),
   proves in `ℝ` that the sum of all 9 pairwise-coprime component contributions strictly exceeds
   `alphaRecord`, and proves `alphaRecord > 473797394875551 / 625000000000000 = 0.7580758318008816`.
-/

namespace SarkozyRecord

structure RatNat where
  num : ℕ
  den : ℕ
  deriving DecidableEq

def RatNat.le (a b : RatNat) : Bool :=
  Nat.ble (a.num * b.den) (b.num * a.den)

def RatNat.lt (a b : RatNat) : Bool :=
  Nat.blt (a.num * b.den) (b.num * a.den)

def RatNat.add (a b : RatNat) : RatNat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

def RatNat.mul (a b : RatNat) : RatNat :=
  ⟨a.num * b.num, a.den * b.den⟩

def RatNat.subFromOne (a : RatNat) : RatNat :=
  ⟨a.den - a.num, a.den⟩

noncomputable def RatNat.toReal (a : RatNat) : ℝ :=
  (a.num : ℝ) / (a.den : ℝ)

noncomputable def atanhPartial (N : ℕ) (z : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range N, z ^ (2 * j + 1) / (2 * j + 1 : ℝ)

lemma hasDerivAt_log_ratio {t : ℝ} (ht1 : 0 < 1 + t) (ht2 : 0 < 1 - t) :
    HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
  have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
    have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      simpa [add_comm] using (hasDerivAt_id t).add_const (1 : ℝ)
    simpa [one_div] using hd.log (ne_of_gt ht1)
  have h2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - t)) t := by
    have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    simpa using hd.log (ne_of_gt ht2)
  have hsub := h1.sub h2
  have hne1 : 1 + t ≠ 0 := ne_of_gt ht1
  have hne2 : 1 - t ≠ 0 := ne_of_gt ht2
  have hne3 : 1 - t ^ 2 ≠ 0 := by
    have : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [this]; exact mul_ne_zero hne1 hne2
  refine hsub.congr_deriv ?_
  field_simp [hne1, hne2, hne3]
  ring

lemma hasDerivAt_atanhPartial (N : ℕ) (t : ℝ) :
    HasDerivAt (atanhPartial N) (2 * ∑ j ∈ Finset.range N, t ^ (2 * j)) t := by
  unfold atanhPartial
  have hsum : HasDerivAt (fun x => ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / (2 * j + 1 : ℝ))
      (∑ j ∈ Finset.range N, t ^ (2 * j)) t := by
    have := HasDerivAt.fun_sum (u := Finset.range N)
      (A := fun j x => x ^ (2 * j + 1) / (2 * j + 1 : ℝ))
      (A' := fun j => t ^ (2 * j)) (x := t) ?_
    · simpa using this
    · intro j _
      have hd : HasDerivAt (fun x : ℝ => x ^ (2 * j + 1)) ((2 * j + 1 : ℕ) * t ^ (2 * j)) t := by
        simpa using hasDerivAt_pow (2 * j + 1) t
      have hne : (2 * j + 1 : ℝ) ≠ 0 := by positivity
      refine (hd.div_const (2 * j + 1 : ℝ)).congr_deriv ?_
      push_cast
      field_simp [hne]
  exact hsum.const_mul 2

lemma geom_diff_eq (N : ℕ) {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    2 / (1 - t ^ 2) - 2 * ∑ j ∈ Finset.range N, t ^ (2 * j) = 2 * t ^ (2 * N) / (1 - t ^ 2) := by
  have hgeom : (∑ j ∈ Finset.range N, (t ^ 2) ^ j) * (1 - t ^ 2) = 1 - (t ^ 2) ^ N := by
    have := geom_sum_mul (t ^ 2) N
    linarith
  have hpow : ∀ j, (t ^ 2) ^ j = t ^ (2 * j) := fun j => by rw [← pow_mul]
  simp_rw [hpow] at hgeom
  field_simp [ht]
  linarith

theorem atanhPartial_le_log_ratio (N : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    atanhPartial N z ≤ Real.log ((1 + z) / (1 - z)) := by
  set g : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) - atanhPartial N t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) z, HasDerivAt g (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd := (hasDerivAt_log_ratio ht1 ht2).sub (hasDerivAt_atanhPartial N t)
    rwa [geom_diff_eq N hne] at hd
  have hmono : MonotoneOn g (Set.Icc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) ?_ ?_ ?_
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem := interior_subset ht
      rw [(hg_deriv t hmem).deriv]
      have ht0 : 0 ≤ t := hmem.1
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
      positivity
  have h0 : g 0 = 0 := by simp [g, atanhPartial]
  have hle : g 0 ≤ g z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  rw [h0] at hle
  have hlog : Real.log ((1 + z) / (1 - z)) = Real.log (1 + z) - Real.log (1 - z) := by
    rw [Real.log_div (by linarith) (by linarith)]
  dsimp [g] at hle
  linarith

theorem log_ratio_le_atanhPartial_add_tail (N : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.log ((1 + z) / (1 - z)) ≤
      atanhPartial N z + 2 * z ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - z ^ 2)) := by
  set C : ℝ := 1 - z ^ 2
  have hC : 0 < C := by dsimp [C]; nlinarith
  set h : ℝ → ℝ := fun t =>
    atanhPartial N t + 2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * C) -
      (Real.log (1 + t) - Real.log (1 - t))
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt h (2 * t ^ (2 * N) * (1 / C - 1 / (1 - t ^ 2))) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have htail : HasDerivAt (fun x => 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * C))
        (2 * t ^ (2 * N) / C) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1)) ((2 * N + 1 : ℕ) * t ^ (2 * N)) t := by
        simpa using hasDerivAt_pow (2 * N + 1) t
      have hneN : (2 * N + 1 : ℝ) ≠ 0 := by positivity
      have hneC : C ≠ 0 := ne_of_gt hC
      refine ((hp.const_mul 2).div_const ((2 * N + 1 : ℝ) * C)).congr_deriv ?_
      push_cast
      field_simp [hneN, hneC]
    have hd := ((hasDerivAt_atanhPartial N t).add htail).sub (hasDerivAt_log_ratio ht1 ht2)
    have hgd := geom_diff_eq N hne
    refine hd.congr_deriv ?_
    calc 2 * ∑ j ∈ Finset.range N, t ^ (2 * j) + 2 * t ^ (2 * N) / C - 2 / (1 - t ^ 2)
        = 2 * t ^ (2 * N) / C - 2 * t ^ (2 * N) / (1 - t ^ 2) := by linarith
      _ = 2 * t ^ (2 * N) * (1 / C - 1 / (1 - t ^ 2)) := by ring
  have hmono : MonotoneOn h (Set.Icc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) ?_ ?_ ?_
    · exact fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem := interior_subset ht
      rw [(hh_deriv t hmem).deriv]
      have ht0 : 0 ≤ t := hmem.1
      have hCle : C ≤ 1 - t ^ 2 := by dsimp [C]; nlinarith [hmem.1, hmem.2]
      have hinv : 1 / (1 - t ^ 2) ≤ 1 / C := one_div_le_one_div_of_le hC hCle
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hinv)
  have h0 : h 0 = 0 := by simp [h, atanhPartial]
  have hle : h 0 ≤ h z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  rw [h0] at hle
  have hlog : Real.log ((1 + z) / (1 - z)) = Real.log (1 + z) - Real.log (1 - z) := by
    rw [Real.log_div (by linarith) (by linarith)]
  dsimp [h, C] at hle
  linarith

def fpHalf : ℕ := 9223372036854775808
def fpScale : ℕ := 18446744073709551616
def fpTerms : ℕ := 17

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma real_le_cdiv (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  unfold cdiv
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h1

def logUnitLoAux (zz : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, j, p, acc =>
      logUnitLoAux zz rem (j + 1) ((p * zz) / fpScale) (acc + p / (2 * j + 1))

def logUnitLo (n d : ℕ) : ℕ :=
  let zlo := ((n - d) * fpScale) / (n + d)
  let zzlo := (zlo * zlo) / fpScale
  2 * logUnitLoAux zzlo fpTerms 0 zlo 0

def logUnitHiAux (zz : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ)
  | 0, _, p, acc => (p, acc)
  | rem + 1, j, p, acc =>
      logUnitHiAux zz rem (j + 1) (cdiv (p * zz) fpScale) (acc + cdiv p (2 * j + 1))

def logUnitHi (n d : ℕ) : ℕ :=
  let zhi := cdiv ((n - d) * fpScale) (n + d)
  let zzhi := cdiv (zhi * zhi) fpScale
  let res := logUnitHiAux zzhi fpTerms 0 zhi 0
  let tail := cdiv (2 * res.1 * fpScale) ((2 * fpTerms + 1) * (fpScale - zzhi))
  2 * res.2 + tail

lemma logUnitLoAux_sound (zz : ℕ) (z : ℝ) (_hz0 : 0 ≤ z)
    (hzz : (zz : ℝ) / fpScale ≤ z ^ 2) :
    ∀ (rem j p acc : ℕ), (p : ℝ) / fpScale ≤ z ^ (2 * j + 1) →
      ((logUnitLoAux zz rem j p acc : ℕ) : ℝ) / fpScale ≤
        (acc : ℝ) / fpScale + ∑ i ∈ Finset.Ico j (j + rem), z ^ (2 * i + 1) / (2 * i + 1 : ℝ) := by
  intro rem
  induction rem with
  | zero => intro j p acc _; simp [logUnitLoAux]
  | succ rem ih =>
    intro j p acc hp
    have hS : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; positivity
    have hS_nat : 0 < fpScale := by unfold fpScale; positivity
    have hp_next : (((p * zz) / fpScale : ℕ) : ℝ) / fpScale ≤ z ^ (2 * (j + 1) + 1) := by
      have h1 : (((p * zz) / fpScale : ℕ) : ℝ) ≤ ((p * zz : ℕ) : ℝ) / fpScale := nat_div_le_real _ _ hS_nat
      have h2 : (((p * zz) / fpScale : ℕ) : ℝ) / fpScale ≤ ((p : ℝ) / fpScale) * ((zz : ℝ) / fpScale) := by
        calc (((p * zz) / fpScale : ℕ) : ℝ) / fpScale
            ≤ (((p * zz : ℕ) : ℝ) / fpScale) / fpScale := div_le_div_of_nonneg_right h1 hS.le
          _ = ((p : ℝ) / fpScale) * ((zz : ℝ) / fpScale) := by push_cast; ring
      have h3 : ((p : ℝ) / fpScale) * ((zz : ℝ) / fpScale) ≤ z ^ (2 * j + 1) * z ^ 2 := by
        exact mul_le_mul hp hzz (by positivity) (by positivity)
      have hpow : z ^ (2 * j + 1) * z ^ 2 = z ^ (2 * (j + 1) + 1) := by rw [← pow_add]; ring_nf
      linarith
    have hstep := ih (j + 1) ((p * zz) / fpScale) (acc + p / (2 * j + 1)) hp_next
    have hterm : ((p / (2 * j + 1) : ℕ) : ℝ) / fpScale ≤ z ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
      have hpos : 0 < 2 * j + 1 := by omega
      have h1 : ((p / (2 * j + 1) : ℕ) : ℝ) ≤ (p : ℝ) / (2 * j + 1 : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_mul] using nat_div_le_real p (2 * j + 1) hpos
      calc ((p / (2 * j + 1) : ℕ) : ℝ) / fpScale
          ≤ ((p : ℝ) / (2 * j + 1 : ℝ)) / fpScale := div_le_div_of_nonneg_right h1 hS.le
        _ = ((p : ℝ) / fpScale) / (2 * j + 1 : ℝ) := by ring
        _ ≤ z ^ (2 * j + 1) / (2 * j + 1 : ℝ) := div_le_div_of_nonneg_right hp (by positivity)
    have hico : Finset.Ico j (j + (rem + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + rem)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Ico (j + 1) (j + 1 + rem) := by simp
    simp only [logUnitLoAux] at hstep ⊢
    rw [hico, Finset.sum_insert hnot]
    have hadd : ((acc + p / (2 * j + 1) : ℕ) : ℝ) / fpScale =
        (acc : ℝ) / fpScale + ((p / (2 * j + 1) : ℕ) : ℝ) / fpScale := by push_cast; ring
    linarith

lemma logUnitHiAux_sound (zz : ℕ) (z : ℝ) (_hz0 : 0 ≤ z)
    (hzz : z ^ 2 ≤ (zz : ℝ) / fpScale) :
    ∀ (rem j p acc : ℕ), z ^ (2 * j + 1) ≤ (p : ℝ) / fpScale →
      z ^ (2 * (j + rem) + 1) ≤ ((logUnitHiAux zz rem j p acc).1 : ℝ) / fpScale ∧
      (acc : ℝ) / fpScale + ∑ i ∈ Finset.Ico j (j + rem), z ^ (2 * i + 1) / (2 * i + 1 : ℝ) ≤
        ((logUnitHiAux zz rem j p acc).2 : ℝ) / fpScale := by
  intro rem
  induction rem with
  | zero => intro j p acc hp; simp [logUnitHiAux, hp]
  | succ rem ih =>
    intro j p acc hp
    have hS : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; positivity
    have hS_nat : 0 < fpScale := by unfold fpScale; positivity
    have hp_next : z ^ (2 * (j + 1) + 1) ≤ ((cdiv (p * zz) fpScale : ℕ) : ℝ) / fpScale := by
      have h1 : ((p * zz : ℕ) : ℝ) / fpScale ≤ ((cdiv (p * zz) fpScale : ℕ) : ℝ) := real_le_cdiv _ _ hS_nat
      have h2 : ((p : ℝ) / fpScale) * ((zz : ℝ) / fpScale) ≤ ((cdiv (p * zz) fpScale : ℕ) : ℝ) / fpScale := by
        calc ((p : ℝ) / fpScale) * ((zz : ℝ) / fpScale)
            = (((p * zz : ℕ) : ℝ) / fpScale) / fpScale := by push_cast; ring
          _ ≤ ((cdiv (p * zz) fpScale : ℕ) : ℝ) / fpScale := div_le_div_of_nonneg_right h1 hS.le
      have h3 : z ^ (2 * j + 1) * z ^ 2 ≤ ((p : ℝ) / fpScale) * ((zz : ℝ) / fpScale) := by
        exact mul_le_mul hp hzz (by positivity) (by positivity)
      have hpow : z ^ (2 * j + 1) * z ^ 2 = z ^ (2 * (j + 1) + 1) := by rw [← pow_add]; ring_nf
      linarith
    have ⟨hstep1, hstep2⟩ := ih (j + 1) (cdiv (p * zz) fpScale) (acc + cdiv p (2 * j + 1)) hp_next
    have hterm : z ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤ ((cdiv p (2 * j + 1) : ℕ) : ℝ) / fpScale := by
      have hpos : 0 < 2 * j + 1 := by omega
      have h1 : (p : ℝ) / (2 * j + 1 : ℝ) ≤ ((cdiv p (2 * j + 1) : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_mul] using real_le_cdiv p (2 * j + 1) hpos
      calc z ^ (2 * j + 1) / (2 * j + 1 : ℝ)
          ≤ ((p : ℝ) / fpScale) / (2 * j + 1 : ℝ) := div_le_div_of_nonneg_right hp (by positivity)
        _ = ((p : ℝ) / (2 * j + 1 : ℝ)) / fpScale := by ring
        _ ≤ ((cdiv p (2 * j + 1) : ℕ) : ℝ) / fpScale := div_le_div_of_nonneg_right h1 hS.le
    have hico : Finset.Ico j (j + (rem + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + rem)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Ico (j + 1) (j + 1 + rem) := by simp
    have hjr : j + 1 + rem = j + (rem + 1) := by omega
    simp only [logUnitHiAux]
    refine ⟨by rwa [hjr] at hstep1, ?_⟩
    rw [hico, Finset.sum_insert hnot]
    have hadd : ((acc + cdiv p (2 * j + 1) : ℕ) : ℝ) / fpScale =
        (acc : ℝ) / fpScale + ((cdiv p (2 * j + 1) : ℕ) : ℝ) / fpScale := by push_cast; ring
    linarith

theorem logUnitLo_le_log {n d : ℕ} (hd : 0 < d) (hlo : d ≤ n) (hhi : n ≤ 2 * d) :
    ((logUnitLo n d : ℕ) : ℝ) / fpScale ≤ Real.log ((n : ℝ) / (d : ℝ)) := by
  have hS : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; positivity
  have hS_nat : 0 < fpScale := by unfold fpScale; positivity
  have hnd : 0 < n + d := by omega
  set z : ℝ := ((n : ℝ) - (d : ℝ)) / ((n : ℝ) + (d : ℝ))
  have hz0 : 0 ≤ z := by
    dsimp [z]; exact div_nonneg (by have : (d : ℝ) ≤ n := Nat.cast_le.mpr hlo; linarith) (by positivity)
  have hz1 : z < 1 := by
    dsimp [z]; rw [div_lt_one (by positivity)]; have : (0 : ℝ) < d := Nat.cast_pos.mpr hd; linarith
  have hratio : (1 + z) / (1 - z) = (n : ℝ) / (d : ℝ) := by
    have h1 : (n : ℝ) + (d : ℝ) ≠ 0 := by positivity
    have h2 : (d : ℝ) ≠ 0 := by positivity
    dsimp [z]; field_simp [h1, h2]; ring
  set zlo : ℕ := ((n - d) * fpScale) / (n + d)
  have hzlo : (zlo : ℝ) / fpScale ≤ z := by
    have h1 : (zlo : ℝ) ≤ (((n - d) * fpScale : ℕ) : ℝ) / ((n + d : ℕ) : ℝ) := nat_div_le_real _ _ hnd
    have hsub : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hlo
    calc (zlo : ℝ) / fpScale
        ≤ ((((n - d) * fpScale : ℕ) : ℝ) / ((n + d : ℕ) : ℝ)) / fpScale := div_le_div_of_nonneg_right h1 hS.le
      _ = z := by dsimp [z]; push_cast [hsub]; field_simp [hS.ne']
  set zzlo : ℕ := (zlo * zlo) / fpScale
  have hzzlo : (zzlo : ℝ) / fpScale ≤ z ^ 2 := by
    have h1 : (zzlo : ℝ) ≤ ((zlo * zlo : ℕ) : ℝ) / fpScale := nat_div_le_real _ _ hS_nat
    calc (zzlo : ℝ) / fpScale
        ≤ (((zlo * zlo : ℕ) : ℝ) / fpScale) / fpScale := div_le_div_of_nonneg_right h1 hS.le
      _ = ((zlo : ℝ) / fpScale) * ((zlo : ℝ) / fpScale) := by push_cast; ring
      _ ≤ z * z := mul_le_mul hzlo hzlo (by positivity) hz0
      _ = z ^ 2 := by ring
  have haux := logUnitLoAux_sound zzlo z hz0 hzzlo fpTerms 0 zlo 0 (by simpa using hzlo)
  simp only [Nat.cast_zero, zero_div, zero_add, Nat.Ico_zero_eq_range] at haux
  have hlog := atanhPartial_le_log_ratio fpTerms hz0 hz1
  rw [hratio] at hlog
  unfold logUnitLo at *
  dsimp only [atanhPartial] at hlog
  have hmul : ((2 * logUnitLoAux zzlo fpTerms 0 zlo 0 : ℕ) : ℝ) / fpScale =
      2 * (((logUnitLoAux zzlo fpTerms 0 zlo 0 : ℕ) : ℝ) / fpScale) := by push_cast; ring
  rw [hmul]; linarith

theorem log_le_logUnitHi {n d : ℕ} (hd : 0 < d) (hlo : d ≤ n) (hhi : n ≤ 2 * d) :
    Real.log ((n : ℝ) / (d : ℝ)) ≤ ((logUnitHi n d : ℕ) : ℝ) / fpScale := by
  have hS : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; positivity
  have hS_nat : 0 < fpScale := by unfold fpScale; positivity
  have hnd : 0 < n + d := by omega
  set z : ℝ := ((n : ℝ) - (d : ℝ)) / ((n : ℝ) + (d : ℝ))
  have hz0 : 0 ≤ z := by
    dsimp [z]; exact div_nonneg (by have : (d : ℝ) ≤ n := Nat.cast_le.mpr hlo; linarith) (by positivity)
  have hz_third : z ≤ 1 / 3 := by
    dsimp [z]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hhi
    linarith
  have hz1 : z < 1 := by linarith
  have hratio : (1 + z) / (1 - z) = (n : ℝ) / (d : ℝ) := by
    have h1 : (n : ℝ) + (d : ℝ) ≠ 0 := by positivity
    have h2 : (d : ℝ) ≠ 0 := by positivity
    dsimp [z]; field_simp [h1, h2]; ring
  set zhi : ℕ := cdiv ((n - d) * fpScale) (n + d)
  have hzhi : z ≤ (zhi : ℝ) / fpScale := by
    have h1 : (((n - d) * fpScale : ℕ) : ℝ) / ((n + d : ℕ) : ℝ) ≤ (zhi : ℝ) := real_le_cdiv _ _ hnd
    have hsub : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hlo
    calc z = ((((n - d) * fpScale : ℕ) : ℝ) / ((n + d : ℕ) : ℝ)) / fpScale := by
            dsimp [z]; push_cast [hsub]; field_simp [hS.ne']
      _ ≤ (zhi : ℝ) / fpScale := div_le_div_of_nonneg_right h1 hS.le
  have hzhi_ub : zhi ≤ fpHalf := by
    have hsub2 : 2 * (n - d) ≤ n + d := by omega
    have hS2 : fpScale = 2 * fpHalf := by decide
    have hmul_le : (n - d) * fpScale ≤ fpHalf * (n + d) := by
      calc (n - d) * fpScale = (2 * (n - d)) * fpHalf := by rw [hS2]; ring
        _ ≤ (n + d) * fpHalf := Nat.mul_le_mul_right _ hsub2
        _ = fpHalf * (n + d) := Nat.mul_comm _ _
    have hlt : (n - d) * fpScale + (n + d) - 1 < (n + d) * (fpHalf + 1) := by
      have : (n + d) * (fpHalf + 1) = fpHalf * (n + d) + (n + d) := by ring
      omega
    have hdiv_lt : ((n - d) * fpScale + (n + d) - 1) / (n + d) < fpHalf + 1 :=
      Nat.div_lt_of_lt_mul hlt
    unfold zhi cdiv; omega
  set zzhi : ℕ := cdiv (zhi * zhi) fpScale
  have hzzhi_lt : zzhi < fpScale := by
    unfold zzhi cdiv
    have h1 : zhi * zhi ≤ fpHalf * fpHalf := Nat.mul_le_mul hzhi_ub hzhi_ub
    have hS4 : fpHalf * fpHalf + fpScale - 1 < fpScale * fpScale := by decide
    exact Nat.div_lt_of_lt_mul (by omega)
  have hzzhi : z ^ 2 ≤ (zzhi : ℝ) / fpScale := by
    have h1 : ((zhi * zhi : ℕ) : ℝ) / fpScale ≤ (zzhi : ℝ) := real_le_cdiv _ _ hS_nat
    calc z ^ 2 = z * z := by ring
      _ ≤ ((zhi : ℝ) / fpScale) * ((zhi : ℝ) / fpScale) := mul_le_mul hzhi hzhi hz0 (by positivity)
      _ = (((zhi * zhi : ℕ) : ℝ) / fpScale) / fpScale := by push_cast; ring
      _ ≤ (zzhi : ℝ) / fpScale := div_le_div_of_nonneg_right h1 hS.le
  have ⟨haux1, haux2⟩ := logUnitHiAux_sound zzhi z hz0 hzzhi fpTerms 0 zhi 0 (by simpa using hzhi)
  simp only [Nat.cast_zero, zero_div, zero_add, Nat.Ico_zero_eq_range] at haux1 haux2
  set res := logUnitHiAux zzhi fpTerms 0 zhi 0
  set tail := cdiv (2 * res.1 * fpScale) ((2 * fpTerms + 1) * (fpScale - zzhi))
  have hden_nat : 0 < (2 * fpTerms + 1) * (fpScale - zzhi) := by
    exact Nat.mul_pos (by unfold fpTerms; omega) (Nat.sub_pos_of_lt hzzhi_lt)
  have h1z_le : ((fpScale - zzhi : ℕ) : ℝ) / fpScale ≤ 1 - z ^ 2 := by
    rw [Nat.cast_sub (le_of_lt hzzhi_lt), div_le_iff₀ hS]
    have hzz' : z ^ 2 * (fpScale : ℝ) ≤ (zzhi : ℝ) := (le_div_iff₀ hS).mp hzzhi
    linarith
  have h1z_pos_real : 0 < 1 - z ^ 2 := by nlinarith
  have htail_le : 2 * z ^ (2 * fpTerms + 1) / ((2 * fpTerms + 1 : ℝ) * (1 - z ^ 2)) ≤ (tail : ℝ) / fpScale := by
    have h1 : ((2 * res.1 * fpScale : ℕ) : ℝ) / (((2 * fpTerms + 1) * (fpScale - zzhi) : ℕ) : ℝ) ≤ (tail : ℝ) :=
      real_le_cdiv _ _ hden_nat
    have h2 : 2 * z ^ (2 * fpTerms + 1) / ((2 * fpTerms + 1 : ℝ) * (1 - z ^ 2)) ≤
        2 * ((res.1 : ℝ) / fpScale) / ((2 * fpTerms + 1 : ℝ) * (((fpScale - zzhi : ℕ) : ℝ) / fpScale)) := by
      have hnum : 2 * z ^ (2 * fpTerms + 1) ≤ 2 * ((res.1 : ℝ) / fpScale) := by linarith
      have hden_le : (2 * fpTerms + 1 : ℝ) * (((fpScale - zzhi : ℕ) : ℝ) / fpScale) ≤
          (2 * fpTerms + 1 : ℝ) * (1 - z ^ 2) := mul_le_mul_of_nonneg_left h1z_le (by positivity)
      have h1z_pos : (0 : ℝ) < ((fpScale - zzhi : ℕ) : ℝ) / fpScale :=
        div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hzzhi_lt)) hS
      have hden_p : 0 < (2 * fpTerms + 1 : ℝ) * (((fpScale - zzhi : ℕ) : ℝ) / fpScale) := by positivity
      have hden_q : 0 ≤ (2 * fpTerms + 1 : ℝ) * (1 - z ^ 2) := mul_nonneg (by positivity) h1z_pos_real.le
      calc 2 * z ^ (2 * fpTerms + 1) / ((2 * fpTerms + 1 : ℝ) * (1 - z ^ 2))
          ≤ 2 * ((res.1 : ℝ) / fpScale) / ((2 * fpTerms + 1 : ℝ) * (1 - z ^ 2)) :=
            div_le_div_of_nonneg_right hnum hden_q
        _ ≤ 2 * ((res.1 : ℝ) / fpScale) / ((2 * fpTerms + 1 : ℝ) * (((fpScale - zzhi : ℕ) : ℝ) / fpScale)) :=
            div_le_div_of_nonneg_left (by positivity) hden_p hden_le
    have h3 : 2 * ((res.1 : ℝ) / fpScale) / ((2 * fpTerms + 1 : ℝ) * (((fpScale - zzhi : ℕ) : ℝ) / fpScale)) =
        (((2 * res.1 * fpScale : ℕ) : ℝ) / (((2 * fpTerms + 1) * (fpScale - zzhi) : ℕ) : ℝ)) / fpScale := by
      have hsub_ne : ((fpScale - zzhi : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hzzhi_lt))
      have hN_ne : (2 * fpTerms + 1 : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hS.ne', hsub_ne, hN_ne]
    calc 2 * z ^ (2 * fpTerms + 1) / ((2 * fpTerms + 1 : ℝ) * (1 - z ^ 2))
        ≤ (((2 * res.1 * fpScale : ℕ) : ℝ) / (((2 * fpTerms + 1) * (fpScale - zzhi) : ℕ) : ℝ)) / fpScale := by linarith
      _ ≤ (tail : ℝ) / fpScale := div_le_div_of_nonneg_right h1 hS.le
  have hlog := log_ratio_le_atanhPartial_add_tail fpTerms hz0 hz1
  rw [hratio] at hlog
  unfold logUnitHi
  dsimp only [atanhPartial] at hlog
  have hcast : ((2 * res.2 + tail : ℕ) : ℝ) / fpScale = 2 * ((res.2 : ℝ) / fpScale) + (tail : ℝ) / fpScale := by
    push_cast; ring
  change Real.log ((n : ℝ) / (d : ℝ)) ≤ ((2 * res.2 + tail : ℕ) : ℝ) / fpScale
  rw [hcast]; linarith

-- Pre-certified literal constants for log(2) (evaluated ONCE, never recomputed!)
def log2Lo : ℕ := 12786308645202655624
def log2Hi : ℕ := 12786308645202655682

theorem log2Lo_eq : logUnitLo 2 1 = log2Lo := by decide
theorem log2Hi_eq : logUnitHi 2 1 = log2Hi := by decide

lemma log2Lo_le : (log2Lo : ℝ) / fpScale ≤ Real.log 2 := by
  rw [← log2Lo_eq]
  simpa using logUnitLo_le_log (n := 2) (d := 1) (by omega) (by omega) (by omega)

lemma log2_le_Hi : Real.log 2 ≤ (log2Hi : ℝ) / fpScale := by
  rw [← log2Hi_eq]
  simpa using log_le_logUnitHi (n := 2) (d := 1) (by omega) (by omega) (by omega)

def posShiftValid (n d k : ℕ) : Bool :=
  let dd := d * 2 ^ k
  Nat.blt 0 dd && Nat.ble dd n && Nat.ble n (2 * dd)

def logPosLo (n d k : ℕ) : ℕ := logUnitLo n (d * 2 ^ k) + k * log2Lo
def logPosHi (n d k : ℕ) : ℕ := logUnitHi n (d * 2 ^ k) + k * log2Hi

def negShiftValid (n d k : ℕ) : Bool :=
  let nn := n * 2 ^ k
  Nat.blt 0 d && Nat.ble d nn && Nat.ble nn (2 * d) &&
  Nat.ble (logUnitHi nn d) (k * log2Lo) && Nat.ble (logUnitLo nn d) (k * log2Hi)

def negLogLo (n d k : ℕ) : ℕ := k * log2Lo - logUnitHi (n * 2 ^ k) d
def negLogHi (n d k : ℕ) : ℕ := k * log2Hi - logUnitLo (n * 2 ^ k) d

theorem logPosLo_le_log {n d k : ℕ} (hd : 0 < d) (hv : posShiftValid n d k = true) :
    (logPosLo n d k : ℝ) / fpScale ≤ Real.log ((n : ℝ) / (d : ℝ)) := by
  unfold posShiftValid at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hv
  rcases hv with ⟨⟨hdd, hlo⟩, hhi⟩
  have hunit := logUnitLo_le_log hdd hlo hhi
  have hpos_r : (0 : ℝ) < (n : ℝ) / ((d * 2 ^ k : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hdd hlo)) (Nat.cast_pos.mpr hdd)
  have hmul : (n : ℝ) / (d : ℝ) = ((n : ℝ) / ((d * 2 ^ k : ℕ) : ℝ)) * (2 : ℝ) ^ k := by
    push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hd)]
  have hlog : Real.log ((n : ℝ) / (d : ℝ)) = Real.log ((n : ℝ) / ((d * 2 ^ k : ℕ) : ℝ)) + (k : ℝ) * Real.log 2 := by
    rw [hmul, Real.log_mul (ne_of_gt hpos_r) (by positivity), Real.log_pow]
  rw [hlog]; unfold logPosLo
  have hadd : ((logUnitLo n (d * 2 ^ k) + k * log2Lo : ℕ) : ℝ) / fpScale =
      ((logUnitLo n (d * 2 ^ k) : ℕ) : ℝ) / fpScale + (k : ℝ) * ((log2Lo : ℝ) / fpScale) := by
    push_cast; ring
  rw [hadd]
  have hkm := mul_le_mul_of_nonneg_left log2Lo_le (Nat.cast_nonneg k)
  linarith

theorem log_le_logPosHi {n d k : ℕ} (hd : 0 < d) (hv : posShiftValid n d k = true) :
    Real.log ((n : ℝ) / (d : ℝ)) ≤ (logPosHi n d k : ℝ) / fpScale := by
  unfold posShiftValid at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hv
  rcases hv with ⟨⟨hdd, hlo⟩, hhi⟩
  have hunit := log_le_logUnitHi hdd hlo hhi
  have hpos_r : (0 : ℝ) < (n : ℝ) / ((d * 2 ^ k : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hdd hlo)) (Nat.cast_pos.mpr hdd)
  have hmul : (n : ℝ) / (d : ℝ) = ((n : ℝ) / ((d * 2 ^ k : ℕ) : ℝ)) * (2 : ℝ) ^ k := by
    push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hd)]
  have hlog : Real.log ((n : ℝ) / (d : ℝ)) = Real.log ((n : ℝ) / ((d * 2 ^ k : ℕ) : ℝ)) + (k : ℝ) * Real.log 2 := by
    rw [hmul, Real.log_mul (ne_of_gt hpos_r) (by positivity), Real.log_pow]
  rw [hlog]; unfold logPosHi
  have hadd : ((logUnitHi n (d * 2 ^ k) + k * log2Hi : ℕ) : ℝ) / fpScale =
      ((logUnitHi n (d * 2 ^ k) : ℕ) : ℝ) / fpScale + (k : ℝ) * ((log2Hi : ℝ) / fpScale) := by
    push_cast; ring
  rw [hadd]
  have hkm := mul_le_mul_of_nonneg_left log2_le_Hi (Nat.cast_nonneg k)
  linarith

theorem negLogLo_le_neg_log {n d k : ℕ} (hn : 0 < n) (hv : negShiftValid n d k = true) :
    (negLogLo n d k : ℝ) / fpScale ≤ -Real.log ((n : ℝ) / (d : ℝ)) := by
  unfold negShiftValid at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hv
  rcases hv with ⟨⟨⟨⟨hd, hlo⟩, hhi⟩, hsub_lo⟩, _⟩
  have hunit := log_le_logUnitHi hd hlo hhi
  have hmul : ((n * 2 ^ k : ℕ) : ℝ) / (d : ℝ) = ((n : ℝ) / (d : ℝ)) * (2 : ℝ) ^ k := by
    push_cast; ring
  have hpos_nd : (0 : ℝ) < (n : ℝ) / (d : ℝ) := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  have hlog : Real.log (((n * 2 ^ k : ℕ) : ℝ) / (d : ℝ)) = Real.log ((n : ℝ) / (d : ℝ)) + (k : ℝ) * Real.log 2 := by
    rw [hmul, Real.log_mul (ne_of_gt hpos_nd) (by positivity), Real.log_pow]
  unfold negLogLo
  rw [Nat.cast_sub hsub_lo, sub_div]
  have hm2 : ((k * log2Lo : ℕ) : ℝ) / fpScale = (k : ℝ) * ((log2Lo : ℝ) / fpScale) := by push_cast; ring
  rw [hm2]
  have hkm := mul_le_mul_of_nonneg_left log2Lo_le (Nat.cast_nonneg k)
  linarith

theorem neg_log_le_negLogHi {n d k : ℕ} (hn : 0 < n) (hv : negShiftValid n d k = true) :
    -Real.log ((n : ℝ) / (d : ℝ)) ≤ (negLogHi n d k : ℝ) / fpScale := by
  unfold negShiftValid at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hv
  rcases hv with ⟨⟨⟨⟨hd, hlo⟩, hhi⟩, _⟩, hsub_hi⟩
  have hunit := logUnitLo_le_log hd hlo hhi
  have hmul : ((n * 2 ^ k : ℕ) : ℝ) / (d : ℝ) = ((n : ℝ) / (d : ℝ)) * (2 : ℝ) ^ k := by
    push_cast; ring
  have hpos_nd : (0 : ℝ) < (n : ℝ) / (d : ℝ) := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  have hlog : Real.log (((n * 2 ^ k : ℕ) : ℝ) / (d : ℝ)) = Real.log ((n : ℝ) / (d : ℝ)) + (k : ℝ) * Real.log 2 := by
    rw [hmul, Real.log_mul (ne_of_gt hpos_nd) (by positivity), Real.log_pow]
  unfold negLogHi
  rw [Nat.cast_sub hsub_hi, sub_div]
  have hm2 : ((k * log2Hi : ℕ) : ℝ) / fpScale = (k : ℝ) * ((log2Hi : ℝ) / fpScale) := by push_cast; ring
  rw [hm2]
  have hkm := mul_le_mul_of_nonneg_left log2_le_Hi (Nat.cast_nonneg k)
  linarith

theorem rpow_lower_cert {un ud ln ld fn fd ku kl : ℕ}
    (hun : 0 < un) (hud : 0 < ud) (hln : 0 < ln) (hld : 0 < ld) (hfd : 0 < fd)
    (hvu : negShiftValid un ud ku = true) (hvl : negShiftValid ln ld kl = true)
    (hcert : fn * negLogHi un ud ku ≤ fd * negLogLo ln ld kl) :
    ((ln : ℝ) / (ld : ℝ)) ≤ ((un : ℝ) / (ud : ℝ)) ^ ((fn : ℝ) / (fd : ℝ)) := by
  have hu_pos : (0 : ℝ) < (un : ℝ) / (ud : ℝ) := div_pos (Nat.cast_pos.mpr hun) (Nat.cast_pos.mpr hud)
  have hl_pos : (0 : ℝ) < (ln : ℝ) / (ld : ℝ) := div_pos (Nat.cast_pos.mpr hln) (Nat.cast_pos.mpr hld)
  rw [Real.rpow_def_of_pos hu_pos, ← Real.exp_log hl_pos]
  apply Real.exp_le_exp.mpr
  have h1 := negLogLo_le_neg_log hln hvl
  have h2 := neg_log_le_negLogHi hun hvu
  have hS : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; positivity
  have hfd_r : (0 : ℝ) < (fd : ℝ) := Nat.cast_pos.mpr hfd
  have hc : (fn : ℝ) * (negLogHi un ud ku : ℝ) ≤ (fd : ℝ) * (negLogLo ln ld kl : ℝ) := by exact_mod_cast hcert
  have hc2 : ((fn : ℝ) / (fd : ℝ)) * ((negLogHi un ud ku : ℝ) / fpScale) ≤ (negLogLo ln ld kl : ℝ) / fpScale := by
    rw [le_div_iff₀ hS]
    have : ((fn : ℝ) / (fd : ℝ)) * ((negLogHi un ud ku : ℝ) / fpScale) * fpScale = ((fn : ℝ) * (negLogHi un ud ku : ℝ)) / (fd : ℝ) := by
      field_simp [hS.ne', hfd_r.ne']
    rw [this, div_le_iff₀ hfd_r]; linarith
  have hmul : ((fn : ℝ) / (fd : ℝ)) * (-Real.log ((un : ℝ) / (ud : ℝ))) ≤ ((fn : ℝ) / (fd : ℝ)) * ((negLogHi un ud ku : ℝ) / fpScale) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

structure BinBranch where
  r : ℕ
  child : ℕ
  swap : Bool
  reflect : Bool
  scaleIdx : ℕ
  shift : RatNat

structure BinState where
  w0Lo : RatNat
  w0Hi : RatNat
  w1 : Option (RatNat × RatNat)
  branches : List BinBranch

def uniqueScales : List (ℕ × ℕ) := [
  (1, 1),
  (694255550000613197, 2500000000000000000),
  (5482783, 10000000),
  (5572873200002163221, 10000000000000000000),
  (269241314533372911343567977, 1000000000000000000000000000),
  (61577912500147957881521, 250000000000000000000000),
  (101967316641, 500000000000),
  (22717669999973982433081, 125000000000000000000000),
  (48312837, 100000000),
  (356083749999671463, 1562500000000000000),
  (11331551, 25000000),
  (3955192122300175373, 12500000000000000000),
  (1911238224472327009082783, 5000000000000000000000000),
  (742612974999754077, 2500000000000000000),
  (781603, 2500000),
  (727494379269822687, 2500000000000000000),
  (8570777929814005523704403, 25000000000000000000000000),
  (91100720214817, 305175781250000),
  (192531, 625000),
  (17961045680321123, 62500000000000000),
  (1344107357244451909691, 3906250000000000000000),
  (29614324999976290717363, 100000000000000000000000),
  (310530093999, 1000000000000),
  (288327762672465515015043, 1000000000000000000000000),
  (21584725109569511196938780331, 62500000000000000000000000000),
  (7446503767, 62500000000),
  (14093347603, 125000000000),
  (192540211787, 1000000000000),
  (126624663059, 250000000000),
  (69070294881, 1000000000000),
  (311684272059, 1000000000000),
  (30962271653, 50000000000),
  (21077643413, 125000000000),
  (168874512643, 1000000000000),
  (71385618841, 250000000000),
  (139466289681, 500000000000),
  (98029285327, 1000000000000),
  (113540905667, 250000000000),
  (89561418401, 200000000000),
  (5898690663, 50000000000),
  (13990024649, 125000000000),
  (99378264723, 500000000000),
  (31424096313, 62500000000),
  (34281959547, 500000000000),
  (158365171353, 500000000000),
  (3073528691, 5000000000),
  (618779293, 3906250000),
  (78245575023, 500000000000),
  (267985505429, 1000000000000),
  (325029746559, 1000000000000),
  (46043049479, 500000000000),
  (426393004437, 1000000000000),
  (96304179321, 200000000000),
  (79682440979, 500000000000),
  (157624794037, 1000000000000),
  (26960142133, 100000000000),
  (1252993481, 3906250000),
  (92642571539, 1000000000000),
  (53620787911, 125000000000),
  (478391125173, 1000000000000),
  (158583418263, 1000000000000),
  (156702637197, 1000000000000),
  (268332942957, 1000000000000),
  (32419160637, 100000000000),
  (92189395213, 1000000000000),
  (21345818061, 50000000000),
  (480894243567, 1000000000000),
]

def scalePowerLows : List (ℕ × ℕ) := [
  (1, 1),
  (20499187869470481, 25000000000000000),
  (911097370472588267, 1000000000000000000),
  (4567003783112281, 5000000000000000),
  (816046341243497823, 1000000000000000000),
  (100608794714535807, 125000000000000000),
  (39083463156114497, 50000000000000000),
  (767840526141062139, 1000000000000000000),
  (893415442593946879, 1000000000000000000),
  (159047475299760107, 200000000000000000),
  (884626600811490731, 1000000000000000000),
  (104589363816098753, 125000000000000000),
  (53848656875406881, 62500000000000000),
  (414283029818573249, 500000000000000000),
  (835160872133036101, 1000000000000000000),
  (25810310838332197, 31250000000000000),
  (847173577526817499, 1000000000000000000),
  (51825097090480413, 62500000000000000),
  (4166243652166489, 5000000000000000),
  (103041160192225329, 125000000000000000),
  (105956917951887433, 125000000000000000),
  (207043948332278529, 250000000000000000),
  (834284683926448527, 1000000000000000000),
  (412375663193726217, 500000000000000000),
  (169627409656928943, 200000000000000000),
  (359609132864884359, 500000000000000000),
  (356547534248716319, 500000000000000000),
  (387368800061214221, 500000000000000000),
  (179995583645137747, 200000000000000000),
  (660963455417511493, 1000000000000000000),
  (41738216631692461, 50000000000000000),
  (928441168665690421, 1000000000000000000),
  (379489280838667167, 500000000000000000),
  (189788782219162397, 250000000000000000),
  (41175596942197, 50000000000000),
  (820529284882089203, 1000000000000000000),
  (21806503465845049, 31250000000000000),
  (442449489523540093, 500000000000000000),
  (220742191308320917, 250000000000000000),
  (35905963452736833, 50000000000000000),
  (35614130578630279, 50000000000000000),
  (778560900983401419, 1000000000000000000),
  (898952592844606619, 1000000000000000000),
  (26408415834245351, 40000000000000000),
  (836843893234064789, 1000000000000000000),
  (927383405493933547, 1000000000000000000),
  (751666893967088169, 1000000000000000000),
  (2930667390932391, 3906250000000000),
  (815455494017433897, 1000000000000000000),
  (105025510789203169, 125000000000000000),
  (172769864090852399, 250000000000000000),
  (876291103094774511, 1000000000000000000),
  (178590853251661067, 200000000000000000),
  (376184457335367549, 500000000000000000),
  (751090290525662113, 1000000000000000000),
  (408107669327870837, 500000000000000000),
  (52405445402668521, 62500000000000000),
  (86465600249784727, 125000000000000000),
  (43855416692548189, 50000000000000000),
  (178410520959911139, 200000000000000000),
  (150359231753664859, 200000000000000000),
  (750407842719553643, 1000000000000000000),
  (203904798517456657, 250000000000000000),
  (41993403012734941, 50000000000000000),
  (691199498482411723, 1000000000000000000),
  (175291529648584217, 200000000000000000),
  (892774130020400179, 1000000000000000000),
]

def scaleShifts : List (ℕ × ℕ) := [
  (0, 0),
  (2, 1),
  (1, 1),
  (1, 1),
  (2, 1),
  (3, 1),
  (3, 1),
  (3, 1),
  (2, 1),
  (3, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (2, 1),
  (4, 1),
  (4, 1),
  (3, 1),
  (1, 1),
  (4, 1),
  (2, 1),
  (1, 1),
  (3, 1),
  (3, 1),
  (2, 1),
  (2, 1),
  (4, 1),
  (2, 1),
  (2, 1),
  (4, 1),
  (4, 1),
  (3, 1),
  (1, 1),
  (4, 1),
  (2, 1),
  (1, 1),
  (3, 1),
  (3, 1),
  (2, 1),
  (2, 1),
  (4, 1),
  (2, 1),
  (2, 1),
  (3, 1),
  (3, 1),
  (2, 1),
  (2, 1),
  (4, 1),
  (2, 1),
  (2, 1),
  (3, 1),
  (3, 1),
  (2, 1),
  (2, 1),
  (4, 1),
  (2, 1),
  (2, 1),
]

def perronVec : List (ℕ × ℕ) := [
  (4370215813787, 6250000000000),
  (1, 1),
  (94115826799121, 100000000000000),
  (12243129423721, 12500000000000),
  (48479527646009, 50000000000000),
  (48442709137793, 50000000000000),
  (96913649037531, 100000000000000),
  (47012460886451, 50000000000000),
  (16376337269599, 20000000000000),
  (86902743064257, 100000000000000),
  (5388013600023, 6250000000000),
  (9625626233029, 10000000000000),
  (80381931348609, 100000000000000),
  (88783880302819, 100000000000000),
  (17287233629349, 20000000000000),
  (5876203466417, 6250000000000),
  (16403697492651, 20000000000000),
  (5430211887761, 6250000000000),
  (3450327049301, 4000000000000),
  (19190331356353, 20000000000000),
  (80949986412881, 100000000000000),
  (88478445764113, 100000000000000),
  (5406470263861, 6250000000000),
  (19196701214231, 20000000000000),
  (10112898785049, 12500000000000),
  (88508555337573, 100000000000000),
  (17299879232097, 20000000000000),
  (47978839877771, 50000000000000),
  (10117695111989, 12500000000000),
  (11060510330901, 12500000000000),
  (86502859714081, 100000000000000),
]

def binaryStates : List BinState := [
  -- State 0
  ⟨⟨0, 1⟩, ⟨1, 1⟩, none, [
    ⟨0, 1, false, false, 0, ⟨0, 1⟩⟩,
    ⟨2, 1, false, false, 0, ⟨0, 1⟩⟩,
  ]⟩,
  -- State 1
  ⟨⟨0, 1⟩, ⟨1, 1⟩, some (⟨0, 1⟩, ⟨1, 1⟩), [
    ⟨0, 0, false, false, 1, ⟨0, 1⟩⟩,
    ⟨1, 7, true, true, 2, ⟨0, 1⟩⟩,
    ⟨2, 2, false, false, 3, ⟨4427126799997836779, 10000000000000000000⟩⟩,
    ⟨3, 0, false, false, 4, ⟨730758685466627088656432023, 1000000000000000000000000000⟩⟩,
  ]⟩,
  -- State 2
  ⟨⟨0, 500000000000⟩, ⟨258435815000, 500000000000⟩, some (⟨94713818359, 500000000000⟩, ⟨500000000000, 500000000000⟩), [
    ⟨0, 0, false, false, 5, ⟨0, 1⟩⟩,
    ⟨1, 11, true, true, 6, ⟨94713818359, 500000000000⟩⟩,
    ⟨2, 3, true, true, 7, ⟨41891283750026017566919, 125000000000000000000000⟩⟩,
    ⟨3, 0, false, false, 8, ⟨51687163, 100000000⟩⟩,
  ]⟩,
  -- State 3
  ⟨⟨0, 125000000000⟩, ⟨84948577473, 125000000000⟩, some (⟨0, 125000000000⟩, ⟨125000000000, 125000000000⟩), [
    ⟨0, 0, false, false, 9, ⟨0, 1⟩⟩,
    ⟨1, 15, true, true, 10, ⟨0, 1⟩⟩,
    ⟨2, 4, true, true, 11, ⟨4539665624999824627, 12500000000000000000⟩⟩,
    ⟨3, 0, false, false, 12, ⟨3088761775527672990917217, 5000000000000000000000000⟩⟩,
  ]⟩,
  -- State 4
  ⟨⟨0, 250000000000⟩, ⟨178820785427, 250000000000⟩, some (⟨48856875000, 250000000000⟩, ⟨250000000000, 250000000000⟩), [
    ⟨0, 0, false, false, 13, ⟨0, 1⟩⟩,
    ⟨1, 19, true, true, 14, ⟨78171, 400000⟩⟩,
    ⟨2, 5, true, true, 15, ⟨1060713475000177313, 2500000000000000000⟩⟩,
    ⟨3, 0, false, false, 16, ⟨16429222070185994476295597, 25000000000000000000000000⟩⟩,
  ]⟩,
  -- State 5
  ⟨⟨0, 200000000000⟩, ⟨142416524177, 200000000000⟩, some (⟨39941380000, 200000000000⟩, ⟨200000000000, 200000000000⟩), [
    ⟨0, 0, false, false, 17, ⟨0, 1⟩⟩,
    ⟨1, 23, true, true, 18, ⟨1997069, 10000000⟩⟩,
    ⟨2, 6, true, true, 19, ⟨26544118124991377, 62500000000000000⟩⟩,
    ⟨3, 0, false, false, 20, ⟨2562142642755548090309, 3906250000000000000000⟩⟩,
  ]⟩,
  -- State 6
  ⟨⟨0, 62500000000⟩, ⟨44437775167, 62500000000⟩, some (⟨12217000000, 62500000000⟩, ⟨62500000000, 62500000000⟩), [
    ⟨0, 0, false, false, 21, ⟨0, 1⟩⟩,
    ⟨1, 27, true, true, 22, ⟨12217, 62500⟩⟩,
    ⟨2, 6, true, true, 23, ⟨422676639999534484984957, 1000000000000000000000000⟩⟩,
    ⟨3, 0, false, false, 24, ⟨40915274890430488803061219669, 62500000000000000000000000000⟩⟩,
  ]⟩,
  -- State 7
  ⟨⟨0, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩, some (⟨192540211787, 1000000000000⟩, ⟨493501347764, 1000000000000⟩), [
    ⟨0, 8, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 25, ⟨192540211787, 1000000000000⟩⟩,
    ⟨2, 9, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 26, ⟨19037728347, 50000000000⟩⟩,
  ]⟩,
  -- State 8
  ⟨⟨0, 1000000000000⟩, ⟨192540211787, 1000000000000⟩, some (⟨493501347764, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩), [
    ⟨0, 0, false, false, 27, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 28, ⟨123375336941, 250000000000⟩⟩,
    ⟨2, 0, false, false, 27, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 28, ⟨123375336941, 250000000000⟩⟩,
  ]⟩,
  -- State 9
  ⟨⟨0, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩, some (⟨311684272059, 1000000000000⟩, ⟨380754566940, 1000000000000⟩), [
    ⟨0, 10, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 29, ⟨311684272059, 1000000000000⟩⟩,
    ⟨2, 0, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 29, ⟨311684272059, 1000000000000⟩⟩,
  ]⟩,
  -- State 10
  ⟨⟨0, 1000000000000⟩, ⟨311684272059, 1000000000000⟩, some (⟨380754566940, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩), [
    ⟨0, 0, false, false, 30, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 31, ⟨19037728347, 50000000000⟩⟩,
    ⟨2, 0, false, false, 30, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 31, ⟨19037728347, 50000000000⟩⟩,
  ]⟩,
  -- State 11
  ⟨⟨0, 500000000000⟩, ⟨500000000000, 500000000000⟩, some (⟨142771237682, 500000000000⟩, ⟨360533710319, 500000000000⟩), [
    ⟨0, 12, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 32, ⟨71385618841, 250000000000⟩⟩,
    ⟨2, 13, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 33, ⟨110438581599, 200000000000⟩⟩,
  ]⟩,
  -- State 12
  ⟨⟨0, 500000000000⟩, ⟨142771237682, 500000000000⟩, some (⟨360533710319, 500000000000⟩, ⟨500000000000, 500000000000⟩), [
    ⟨0, 0, false, false, 34, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 35, ⟨360533710319, 500000000000⟩⟩,
    ⟨2, 0, false, false, 34, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 35, ⟨360533710319, 500000000000⟩⟩,
  ]⟩,
  -- State 13
  ⟨⟨0, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩, some (⟨454163622668, 1000000000000⟩, ⟨552192907995, 1000000000000⟩), [
    ⟨0, 14, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 36, ⟨113540905667, 250000000000⟩⟩,
    ⟨2, 0, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 36, ⟨113540905667, 250000000000⟩⟩,
  ]⟩,
  -- State 14
  ⟨⟨0, 1000000000000⟩, ⟨454163622668, 1000000000000⟩, some (⟨552192907995, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩), [
    ⟨0, 0, false, false, 37, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 38, ⟨110438581599, 200000000000⟩⟩,
    ⟨2, 0, false, false, 37, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 38, ⟨110438581599, 200000000000⟩⟩,
  ]⟩,
  -- State 15
  ⟨⟨0, 500000000000⟩, ⟨500000000000, 500000000000⟩, some (⟨99378264723, 500000000000⟩, ⟨248607229496, 500000000000⟩), [
    ⟨0, 16, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 39, ⟨99378264723, 500000000000⟩⟩,
    ⟨2, 17, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 40, ⟨1926471309, 5000000000⟩⟩,
  ]⟩,
  -- State 16
  ⟨⟨0, 500000000000⟩, ⟨99378264723, 500000000000⟩, some (⟨248607229496, 500000000000⟩, ⟨500000000000, 500000000000⟩), [
    ⟨0, 0, false, false, 41, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 42, ⟨31075903687, 62500000000⟩⟩,
    ⟨2, 0, false, false, 41, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 42, ⟨31075903687, 62500000000⟩⟩,
  ]⟩,
  -- State 17
  ⟨⟨0, 500000000000⟩, ⟨500000000000, 500000000000⟩, some (⟨158365171353, 500000000000⟩, ⟨192647130900, 500000000000⟩), [
    ⟨0, 18, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 43, ⟨158365171353, 500000000000⟩⟩,
    ⟨2, 0, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 43, ⟨158365171353, 500000000000⟩⟩,
  ]⟩,
  -- State 18
  ⟨⟨0, 500000000000⟩, ⟨158365171353, 500000000000⟩, some (⟨192647130900, 500000000000⟩, ⟨500000000000, 500000000000⟩), [
    ⟨0, 0, false, false, 44, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 45, ⟨1926471309, 5000000000⟩⟩,
    ⟨2, 0, false, false, 44, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 45, ⟨1926471309, 5000000000⟩⟩,
  ]⟩,
  -- State 19
  ⟨⟨0, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩, some (⟨267985505429, 1000000000000⟩, ⟨674970253441, 1000000000000⟩), [
    ⟨0, 20, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 46, ⟨267985505429, 1000000000000⟩⟩,
    ⟨2, 21, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 47, ⟨103695820679, 200000000000⟩⟩,
  ]⟩,
  -- State 20
  ⟨⟨0, 1000000000000⟩, ⟨267985505429, 1000000000000⟩, some (⟨674970253441, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩), [
    ⟨0, 0, false, false, 48, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 49, ⟨674970253441, 1000000000000⟩⟩,
    ⟨2, 0, false, false, 48, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 49, ⟨674970253441, 1000000000000⟩⟩,
  ]⟩,
  -- State 21
  ⟨⟨0, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩, some (⟨426393004437, 1000000000000⟩, ⟨518479103395, 1000000000000⟩), [
    ⟨0, 22, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 50, ⟨426393004437, 1000000000000⟩⟩,
    ⟨2, 0, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 50, ⟨426393004437, 1000000000000⟩⟩,
  ]⟩,
  -- State 22
  ⟨⟨0, 1000000000000⟩, ⟨426393004437, 1000000000000⟩, some (⟨518479103395, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩), [
    ⟨0, 0, false, false, 51, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 52, ⟨103695820679, 200000000000⟩⟩,
    ⟨2, 0, false, false, 51, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 52, ⟨103695820679, 200000000000⟩⟩,
  ]⟩,
  -- State 23
  ⟨⟨0, 500000000000⟩, ⟨500000000000, 500000000000⟩, some (⟨134800710665, 500000000000⟩, ⟨339616834432, 500000000000⟩), [
    ⟨0, 24, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 53, ⟨26960142133, 100000000000⟩⟩,
    ⟨2, 25, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 54, ⟨521608874827, 1000000000000⟩⟩,
  ]⟩,
  -- State 24
  ⟨⟨0, 500000000000⟩, ⟨134800710665, 500000000000⟩, some (⟨339616834432, 500000000000⟩, ⟨500000000000, 500000000000⟩), [
    ⟨0, 0, false, false, 55, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 56, ⟨2653256519, 3906250000⟩⟩,
    ⟨2, 0, false, false, 55, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 56, ⟨2653256519, 3906250000⟩⟩,
  ]⟩,
  -- State 25
  ⟨⟨0, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩, some (⟨428966303288, 1000000000000⟩, ⟨521608874827, 1000000000000⟩), [
    ⟨0, 26, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 57, ⟨53620787911, 125000000000⟩⟩,
    ⟨2, 0, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 57, ⟨53620787911, 125000000000⟩⟩,
  ]⟩,
  -- State 26
  ⟨⟨0, 1000000000000⟩, ⟨428966303288, 1000000000000⟩, some (⟨521608874827, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩), [
    ⟨0, 0, false, false, 58, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 59, ⟨521608874827, 1000000000000⟩⟩,
    ⟨2, 0, false, false, 58, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 59, ⟨521608874827, 1000000000000⟩⟩,
  ]⟩,
  -- State 27
  ⟨⟨0, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩, some (⟨268332942957, 1000000000000⟩, ⟨675808393630, 1000000000000⟩), [
    ⟨0, 28, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 60, ⟨268332942957, 1000000000000⟩⟩,
    ⟨2, 29, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 61, ⟨519105756433, 1000000000000⟩⟩,
  ]⟩,
  -- State 28
  ⟨⟨0, 1000000000000⟩, ⟨268332942957, 1000000000000⟩, some (⟨675808393630, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩), [
    ⟨0, 0, false, false, 62, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 63, ⟨67580839363, 100000000000⟩⟩,
    ⟨2, 0, false, false, 62, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 63, ⟨67580839363, 100000000000⟩⟩,
  ]⟩,
  -- State 29
  ⟨⟨0, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩, some (⟨426916361220, 1000000000000⟩, ⟨519105756433, 1000000000000⟩), [
    ⟨0, 30, false, false, 0, ⟨0, 1⟩⟩,
    ⟨1, 0, false, false, 64, ⟨21345818061, 50000000000⟩⟩,
    ⟨2, 0, true, false, 0, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 64, ⟨21345818061, 50000000000⟩⟩,
  ]⟩,
  -- State 30
  ⟨⟨0, 1000000000000⟩, ⟨426916361220, 1000000000000⟩, some (⟨519105756433, 1000000000000⟩, ⟨1000000000000, 1000000000000⟩), [
    ⟨0, 0, false, false, 65, ⟨0, 1⟩⟩,
    ⟨1, 0, true, false, 66, ⟨519105756433, 1000000000000⟩⟩,
    ⟨2, 0, false, false, 65, ⟨0, 1⟩⟩,
    ⟨3, 0, false, false, 66, ⟨519105756433, 1000000000000⟩⟩,
  ]⟩,
]

def winValid (lo hi : RatNat) : Bool :=
  Nat.blt 0 lo.den && Nat.blt 0 hi.den && RatNat.lt lo hi && RatNat.le hi ⟨1, 1⟩

def stateWindow (st : BinState) (p : Bool) : Option (RatNat × RatNat) :=
  if p then st.w1 else some (st.w0Lo, st.w0Hi)

def placeWindow (u : ℕ × ℕ) (shift : RatNat) (reflect : Bool) (w : RatNat × RatNat) : RatNat × RatNat :=
  let w' := if reflect then (RatNat.subFromOne w.2, RatNat.subFromOne w.1) else w
  let uR : RatNat := ⟨u.1, u.2⟩
  (RatNat.add shift (RatNat.mul uR w'.1), RatNat.add shift (RatNat.mul uR w'.2))

def checkStateGeometry (i : ℕ) : Bool :=
  match binaryStates[i]? with
  | none => false
  | some st =>
    let wOk := winValid st.w0Lo st.w0Hi &&
      match st.w1 with | none => true | some (c, d) => winValid c d
    let rs := st.branches.map (·.r)
    let rOk := rs.all (Nat.blt · 4) && rs.Nodup
    let placedList : List (ℕ × (RatNat × RatNat)) :=
      st.branches.flatMap fun br =>
        match binaryStates[br.child]?, uniqueScales[br.scaleIdx]? with
        | some ch, some u =>
          ([false, true].filterMap fun p =>
            match stateWindow ch (xor p br.swap) with
            | none => none
            | some cw => some (br.r + (if p then 4 else 0), placeWindow u br.shift br.reflect cw))
        | _, _ => []
    let branchCountOk := st.branches.all fun br =>
      Nat.blt br.child binaryStates.length && Nat.blt br.scaleIdx uniqueScales.length &&
      (match uniqueScales[br.scaleIdx]? with | some u => Nat.blt 0 u.1 && Nat.blt 0 u.2 | none => false) &&
      Nat.blt 0 br.shift.den
    let containOk := placedList.all fun (j, lo, hi) =>
      match stateWindow st (j % 2 == 1) with
      | none => false
      | some (plo, phi) => RatNat.le plo lo && RatNat.lt lo hi && RatNat.le hi phi
    let orderOk := placedList.all fun (j, _, hi) =>
      match placedList.find? (fun x => x.1 == (j + 1) % 8) with
      | none => true
      | some (_, nextLo, _) => RatNat.le hi nextLo
    wOk && rOk && branchCountOk && containOk && orderOk

def checkAllGeometry : Bool :=
  (List.range binaryStates.length).all checkStateGeometry

theorem geom_chunk_0 : ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).all checkStateGeometry = true := by decide
theorem geom_chunk_1 : ([8, 9, 10, 11, 12, 13, 14, 15] : List ℕ).all checkStateGeometry = true := by decide
theorem geom_chunk_2 : ([16, 17, 18, 19, 20, 21, 22, 23] : List ℕ).all checkStateGeometry = true := by decide
theorem geom_chunk_3 : ([24, 25, 26, 27, 28, 29, 30] : List ℕ).all checkStateGeometry = true := by decide

theorem binaryAutomaton_geometry_valid : checkAllGeometry = true := by
  unfold checkAllGeometry
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have hi_num : i < 31 := hi
  by_cases hg0 : i < 8
  · exact List.all_eq_true.mp geom_chunk_0 i (by simp; omega)
  by_cases hg1 : i < 16
  · exact List.all_eq_true.mp geom_chunk_1 i (by simp; omega)
  by_cases hg2 : i < 24
  · exact List.all_eq_true.mp geom_chunk_2 i (by simp; omega)
  by_cases hg3 : i < 31
  · exact List.all_eq_true.mp geom_chunk_3 i (by simp; omega)
  omega

def alphaNum : ℕ := 7580758319355759
def alphaDen : ℕ := 10000000000000000
def fBinNum : ℕ := 6196991665730881
def fBinDen : ℕ := 40000000000000000
def aNum : ℕ := 715067660992923
def aDen : ℕ := 250000000000000
def aShift : ℕ := 1
def f215Num : ℕ := 5299664679177947
def f215Den : ℕ := 200000000000000000
def f437Num : ℕ := 13623011755279421
def f437Den : ℕ := 200000000000000000

noncomputable def alphaRecord : ℝ := (alphaNum : ℝ) / (alphaDen : ℝ)
noncomputable def fBin : ℝ := (fBinNum : ℝ) / (fBinDen : ℝ)
noncomputable def aGrowth : ℝ := (aNum : ℝ) / (aDen : ℝ)
noncomputable def f215 : ℝ := (f215Num : ℝ) / (f215Den : ℝ)
noncomputable def f437 : ℝ := (f437Num : ℝ) / (f437Den : ℝ)

def checkScalePower (k : ℕ) : Bool :=
  match uniqueScales[k]?, scalePowerLows[k]?, scaleShifts[k]? with
  | some (un, ud), some (ln, ld), some (ku, kl) =>
    Nat.blt 0 un && Nat.blt 0 ud && Nat.blt 0 ln && Nat.blt 0 ld &&
    negShiftValid un ud ku && negShiftValid ln ld kl &&
    Nat.ble (fBinNum * negLogHi un ud ku) (fBinDen * negLogLo ln ld kl)
  | _, _, _ => false

theorem scale_powers_chunk_0 : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ).all checkScalePower = true := by decide
theorem scale_powers_chunk_1 : ([12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List ℕ).all checkScalePower = true := by decide
theorem scale_powers_chunk_2 : ([24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] : List ℕ).all checkScalePower = true := by decide
theorem scale_powers_chunk_3 : ([36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] : List ℕ).all checkScalePower = true := by decide
theorem scale_powers_chunk_4 : ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] : List ℕ).all checkScalePower = true := by decide
theorem scale_powers_chunk_5 : ([60, 61, 62, 63, 64, 65, 66] : List ℕ).all checkScalePower = true := by decide

theorem all_scale_powers_cert (k : ℕ) (hk : k < uniqueScales.length) : checkScalePower k = true := by
  have hk_num : k < 67 := hk
  by_cases h0 : k < 12
  · exact List.all_eq_true.mp scale_powers_chunk_0 k (by simp; omega)
  by_cases h1 : k < 24
  · exact List.all_eq_true.mp scale_powers_chunk_1 k (by simp; omega)
  by_cases h2 : k < 36
  · exact List.all_eq_true.mp scale_powers_chunk_2 k (by simp; omega)
  by_cases h3 : k < 48
  · exact List.all_eq_true.mp scale_powers_chunk_3 k (by simp; omega)
  by_cases h4 : k < 60
  · exact List.all_eq_true.mp scale_powers_chunk_4 k (by simp; omega)
  by_cases h5 : k < 67
  · exact List.all_eq_true.mp scale_powers_chunk_5 k (by simp; omega)
  omega

theorem scale_power_real (k : ℕ) (hk : k < uniqueScales.length) :
    let u := uniqueScales[k]
    let l := scalePowerLows[k]!
    ((l.1 : ℝ) / (l.2 : ℝ)) ≤ ((u.1 : ℝ) / (u.2 : ℝ)) ^ fBin := by
  have hchk : checkScalePower k = true := all_scale_powers_cert k hk
  have hk2 : k < scalePowerLows.length := by
    have hsz : uniqueScales.length = scalePowerLows.length := by decide
    omega
  have hk3 : k < scaleShifts.length := by
    have hsz : uniqueScales.length = scaleShifts.length := by decide
    omega
  unfold checkScalePower at hchk
  simp only [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk2, List.getElem?_eq_getElem hk3,
    Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hun, hud⟩, hln⟩, hld⟩, hvu⟩, hvl⟩, hlog⟩
  have hl_eq : scalePowerLows[k]! = scalePowerLows[k] := getElem!_pos scalePowerLows k hk2
  dsimp only
  rw [hl_eq]
  exact rpow_lower_cert hun hud hln hld (by unfold fBinDen; omega) hvu hvl hlog

def ratPos (p : ℕ × ℕ) : Bool := Nat.blt 0 p.1 && Nat.blt 0 p.2

def perronRowLHS (st : BinState) : RatNat :=
  st.branches.foldl (fun acc br =>
    let l := scalePowerLows[br.scaleIdx]!
    let vc := perronVec[br.child]!
    RatNat.add acc ⟨l.1 * vc.1, l.2 * vc.2⟩) ⟨0, 1⟩

def checkPerronRow (i : ℕ) : Bool :=
  match binaryStates[i]?, perronVec[i]? with
  | some st, some vi =>
    ratPos vi &&
    let lhs := perronRowLHS st
    let rhs : RatNat := ⟨aNum * vi.1, aDen * vi.2⟩
    RatNat.lt rhs lhs
  | _, _ => false

theorem all_perron_rows_cert : (List.range binaryStates.length).all checkPerronRow = true := by
  decide

lemma foldl_add_toReal (bs : List BinBranch) (init : RatNat) (hinit : 0 < init.den)
    (hvalid : ∀ br ∈ bs, br.scaleIdx < scalePowerLows.length ∧ br.child < perronVec.length ∧
      0 < (scalePowerLows[br.scaleIdx]!).2 ∧ 0 < (perronVec[br.child]!).2) :
    let res := bs.foldl (fun acc br =>
      let l := scalePowerLows[br.scaleIdx]!
      let vc := perronVec[br.child]!
      RatNat.add acc ⟨l.1 * vc.1, l.2 * vc.2⟩) init
    0 < res.den ∧
    res.toReal = init.toReal + (bs.map fun br =>
      let l := scalePowerLows[br.scaleIdx]!
      let vc := perronVec[br.child]!
      ((l.1 : ℝ) / (l.2 : ℝ)) * ((vc.1 : ℝ) / (vc.2 : ℝ))).sum := by
  induction bs generalizing init with
  | nil => simp [hinit]
  | cons br rest ih =>
    have hbr := hvalid br List.mem_cons_self
    have hden_term : 0 < (scalePowerLows[br.scaleIdx]!).2 * (perronVec[br.child]!).2 := Nat.mul_pos hbr.2.2.1 hbr.2.2.2
    have hden_next : 0 < (RatNat.add init ⟨(scalePowerLows[br.scaleIdx]!).1 * (perronVec[br.child]!).1,
        (scalePowerLows[br.scaleIdx]!).2 * (perronVec[br.child]!).2⟩).den := Nat.mul_pos hinit hden_term
    have hrest := ih _ hden_next (fun b hb => hvalid b (List.mem_cons_of_mem _ hb))
    refine ⟨hrest.1, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [hrest.2]
    have hadd : (RatNat.add init ⟨(scalePowerLows[br.scaleIdx]!).1 * (perronVec[br.child]!).1,
        (scalePowerLows[br.scaleIdx]!).2 * (perronVec[br.child]!).2⟩).toReal =
        init.toReal + (((scalePowerLows[br.scaleIdx]!).1 : ℝ) / ((scalePowerLows[br.scaleIdx]!).2 : ℝ)) *
          (((perronVec[br.child]!).1 : ℝ) / ((perronVec[br.child]!).2 : ℝ)) := by
      unfold RatNat.add RatNat.toReal
      have h1 : (init.den : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hinit)
      have h2 : ((scalePowerLows[br.scaleIdx]!).2 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hbr.2.2.1)
      have h3 : ((perronVec[br.child]!).2 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hbr.2.2.2)
      push_cast; field_simp [h1, h2, h3]
    rw [hadd]; ring

def checkPerronBounds : Bool :=
  (List.range binaryStates.length).all fun i =>
    match binaryStates[i]? with
    | none => false
    | some st => st.branches.all fun br =>
        Nat.blt br.scaleIdx uniqueScales.length && Nat.blt br.scaleIdx scalePowerLows.length && Nat.blt br.child perronVec.length &&
        Nat.blt 0 (scalePowerLows[br.scaleIdx]!).2 && Nat.blt 0 (perronVec[br.child]!).2

theorem perron_bounds_ok : checkPerronBounds = true := by decide

theorem binaryAutomaton_perron_real (i : ℕ) (hi : i < binaryStates.length) :
    let st := binaryStates[i]
    let vi := perronVec[i]!
    aGrowth * ((vi.1 : ℝ) / (vi.2 : ℝ)) <
      (st.branches.map fun br =>
        let u := uniqueScales[br.scaleIdx]!
        let vc := perronVec[br.child]!
        (((u.1 : ℝ) / (u.2 : ℝ)) ^ fBin) * ((vc.1 : ℝ) / (vc.2 : ℝ))).sum := by
  have hrow := List.all_eq_true.mp all_perron_rows_cert i (List.mem_range.mpr hi)
  have hsz_v : binaryStates.length = perronVec.length := by decide
  have hiv : i < perronVec.length := by omega
  unfold checkPerronRow at hrow
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiv, Bool.and_eq_true] at hrow
  rcases hrow with ⟨hvi_pos, hlt_bool⟩
  have hbnd := List.all_eq_true.mp perron_bounds_ok i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at hbnd
  have hfold := foldl_add_toReal binaryStates[i].branches ⟨0, 1⟩ Nat.zero_lt_one (fun br hbr => by
    have h := hbnd br hbr; exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩)
  have hvi_d : 0 < perronVec[i].2 := by
    unfold ratPos at hvi_pos; simp only [Bool.and_eq_true, Nat.blt_eq] at hvi_pos; exact hvi_pos.2
  have hvi_eq : perronVec[i]! = perronVec[i] := getElem!_pos perronVec i hiv
  dsimp only
  rw [hvi_eq]
  have hrhs_lt : aGrowth * ((perronVec[i].1 : ℝ) / (perronVec[i].2 : ℝ)) < (perronRowLHS binaryStates[i]).toReal := by
    have hlt_nat : (aNum * perronVec[i].1) * (perronRowLHS binaryStates[i]).den <
        (perronRowLHS binaryStates[i]).num * (aDen * perronVec[i].2) := Nat.blt_eq.mp hlt_bool
    have hlt_r : ((aNum * perronVec[i].1 : ℕ) : ℝ) * ((perronRowLHS binaryStates[i]).den : ℝ) <
        ((perronRowLHS binaryStates[i]).num : ℝ) * ((aDen * perronVec[i].2 : ℕ) : ℝ) := by exact_mod_cast hlt_nat
    have h1 : (0 : ℝ) < ((perronRowLHS binaryStates[i]).den : ℝ) := Nat.cast_pos.mpr hfold.1
    have h2 : (0 : ℝ) < ((aDen * perronVec[i].2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by unfold aDen; omega) hvi_d)
    have hdiv : ((aNum * perronVec[i].1 : ℕ) : ℝ) / ((aDen * perronVec[i].2 : ℕ) : ℝ) < (perronRowLHS binaryStates[i]).toReal := by
      unfold RatNat.toReal; rw [div_lt_div_iff₀ h2 h1]; exact hlt_r
    have hrew : aGrowth * ((perronVec[i].1 : ℝ) / (perronVec[i].2 : ℝ)) = ((aNum * perronVec[i].1 : ℕ) : ℝ) / ((aDen * perronVec[i].2 : ℕ) : ℝ) := by
      unfold aGrowth; push_cast; ring
    linarith
  have hlow_sum : (perronRowLHS binaryStates[i]).toReal =
      (binaryStates[i].branches.map fun br =>
        let l := scalePowerLows[br.scaleIdx]!
        let vc := perronVec[br.child]!
        ((l.1 : ℝ) / (l.2 : ℝ)) * ((vc.1 : ℝ) / (vc.2 : ℝ))).sum := by
    have h0 : (⟨0, 1⟩ : RatNat).toReal = 0 := by simp [RatNat.toReal]
    simpa [perronRowLHS, h0] using hfold.2
  have hmono : (binaryStates[i].branches.map fun br =>
      let l := scalePowerLows[br.scaleIdx]!
      let vc := perronVec[br.child]!
      ((l.1 : ℝ) / (l.2 : ℝ)) * ((vc.1 : ℝ) / (vc.2 : ℝ))).sum ≤
      (binaryStates[i].branches.map fun br =>
      let u := uniqueScales[br.scaleIdx]!
      let vc := perronVec[br.child]!
      (((u.1 : ℝ) / (u.2 : ℝ)) ^ fBin) * ((vc.1 : ℝ) / (vc.2 : ℝ))).sum := by
    apply List.sum_le_sum
    intro br hbr
    have hb := hbnd br hbr
    have hk := hb.1.1.1.1
    have hu_eq : uniqueScales[br.scaleIdx]! = uniqueScales[br.scaleIdx] := getElem!_pos uniqueScales br.scaleIdx hk
    dsimp only
    rw [hu_eq]
    exact mul_le_mul_of_nonneg_right (scale_power_real br.scaleIdx hk) (by positivity)
  exact lt_of_lt_of_le (hlow_sum ▸ hrhs_lt) hmono

theorem growth_exceeds_four_pow_alpha : (4 : ℝ) ^ alphaRecord < aGrowth := by
  have hcert : alphaNum * logPosHi 4 1 2 < logPosLo aNum aDen aShift * alphaDen := by decide
  have h1 := logPosLo_le_log (n := aNum) (d := aDen) (k := aShift) (by unfold aDen; omega) (by decide)
  have h2 := log_le_logPosHi (n := 4) (d := 1) (k := 2) (by omega) (by decide)
  have hS : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; positivity
  have haD : (0 : ℝ) < (alphaDen : ℝ) := by unfold alphaDen; positivity
  have hc : (alphaNum : ℝ) * (logPosHi 4 1 2 : ℝ) < (logPosLo aNum aDen aShift : ℝ) * (alphaDen : ℝ) := by exact_mod_cast hcert
  have hlog_lt : alphaRecord * Real.log 4 < Real.log aGrowth := by
    unfold alphaRecord aGrowth
    have h2' : Real.log 4 ≤ (logPosHi 4 1 2 : ℝ) / fpScale := by simpa using h2
    have hmul : ((alphaNum : ℝ) / (alphaDen : ℝ)) * Real.log 4 ≤ ((alphaNum : ℝ) / (alphaDen : ℝ)) * ((logPosHi 4 1 2 : ℝ) / fpScale) :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    have hstrict : ((alphaNum : ℝ) / (alphaDen : ℝ)) * ((logPosHi 4 1 2 : ℝ) / fpScale) < (logPosLo aNum aDen aShift : ℝ) / fpScale := by
      rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos haD hS) hS]
      nlinarith
    linarith
  have ha_pos : (0 : ℝ) < aGrowth := by unfold aGrowth aNum aDen; positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_log ha_pos]
  exact Real.exp_lt_exp.mpr (by linarith)

-- Fast fuel-bounded binary modular exponentiation for explicit QR square roots mod p = 3 (mod 4)
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, base, exp, m =>
      if exp == 0 then 1
      else
        let half := powModFuel fuel ((base * base) % m) (exp / 2) m
        if exp % 2 == 1 then (half * base) % m else half

def isPrimeFast (p : ℕ) : Bool :=
  Nat.blt 1 p && ([2, 3, 5, 7, 11].all fun d => d >= p || p % d != 0)

def checkPaleyChainFast (pc : ℕ × List ℕ) : Bool :=
  let (p, ch) := pc
  isPrimeFast p && p % 4 == 3 && ch.Nodup && ch.all (Nat.blt · p) &&
  let e := (p + 1) / 4
  let indexed := ch.zipIdx
  indexed.all fun (x, i) => indexed.all fun (y, j) =>
    if Nat.blt i j then
      let d := (y + p - x) % p
      let r := powModFuel 8 d e p
      Nat.blt 0 d && (r * r) % p == d
    else true

def paleyChains : List (ℕ × List ℕ) := [
  (3, [0, 1]),
  (7, [0, 1, 2]),
  (11, [0, 1, 4, 5]),
  (31, [0, 1, 8, 5, 2, 9, 10]),
  (59, [0, 1, 28, 17, 22, 4, 26, 20, 29]),
  (103, [0, 1, 29, 92, 2, 61, 17, 30, 93, 18, 19]),
]

theorem paley_chains_valid : paleyChains.all checkPaleyChainFast = true := by
  decide

def crtPrimes : List ℕ := [2, 3, 5, 7, 11, 19, 23, 31, 43, 59, 103]

theorem crt_primes_distinct_and_prime : crtPrimes.Nodup ∧ crtPrimes.all isPrimeFast = true := by
  decide

def paleyRatDen : ℕ := 1000000000000000

lemma paley_reward_rat_bound {p t kp kt qUp : ℕ} (hp : 1 < p)
    (hvp : posShiftValid p 1 kp = true) (hvt : posShiftValid t 1 kt = true)
    (hlo_pos : 0 < logPosLo t 1 kt)
    (hrat : logPosHi p 1 kp * paleyRatDen ≤ qUp * logPosLo t 1 kt) :
    1 - (2 * alphaRecord - 1) * ((qUp : ℝ) / (paleyRatDen : ℝ)) ≤
      1 - (2 * alphaRecord - 1) * (Real.log (p : ℝ) / Real.log (t : ℝ)) := by
  have hS : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; positivity
  have hp_log : Real.log (p : ℝ) ≤ (logPosHi p 1 kp : ℝ) / fpScale := by
    simpa using log_le_logPosHi (n := p) (d := 1) (k := kp) (by omega) hvp
  have ht_log : (logPosLo t 1 kt : ℝ) / fpScale ≤ Real.log (t : ℝ) := by
    simpa using logPosLo_le_log (n := t) (d := 1) (k := kt) (by omega) hvt
  have ht_lo_pos : (0 : ℝ) < (logPosLo t 1 kt : ℝ) / fpScale := div_pos (Nat.cast_pos.mpr hlo_pos) hS
  have hp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hdiv1 : Real.log (p : ℝ) / Real.log (t : ℝ) ≤ (logPosHi p 1 kp : ℝ) / (logPosLo t 1 kt : ℝ) := by
    have h1 : Real.log (p : ℝ) / Real.log (t : ℝ) ≤ ((logPosHi p 1 kp : ℝ) / fpScale) / ((logPosLo t 1 kt : ℝ) / fpScale) := by
      calc Real.log (p : ℝ) / Real.log (t : ℝ)
          ≤ ((logPosHi p 1 kp : ℝ) / fpScale) / Real.log (t : ℝ) := div_le_div_of_nonneg_right hp_log (lt_of_lt_of_le ht_lo_pos ht_log).le
        _ ≤ ((logPosHi p 1 kp : ℝ) / fpScale) / ((logPosLo t 1 kt : ℝ) / fpScale) := div_le_div_of_nonneg_left (le_trans hp_nn hp_log) ht_lo_pos ht_log
    have h2 : ((logPosHi p 1 kp : ℝ) / fpScale) / ((logPosLo t 1 kt : ℝ) / fpScale) = (logPosHi p 1 kp : ℝ) / (logPosLo t 1 kt : ℝ) := by
      field_simp [hS.ne']
    linarith
  have hdiv2 : (logPosHi p 1 kp : ℝ) / (logPosLo t 1 kt : ℝ) ≤ (qUp : ℝ) / (paleyRatDen : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hlo_pos) (by unfold paleyRatDen; positivity)]
    exact_mod_cast hrat
  have ha_pos : 0 ≤ 2 * alphaRecord - 1 := by unfold alphaRecord alphaNum alphaDen; norm_num
  have hmul := mul_le_mul_of_nonneg_left (le_trans hdiv1 hdiv2) ha_pos
  linarith

theorem global_nine_component_budget :
    alphaRecord <
      (1 - (2 * alphaRecord - 1) * (Real.log 3 / Real.log 2)) +
      (1 - (2 * alphaRecord - 1) * (Real.log 7 / Real.log 3)) +
      (1 - (2 * alphaRecord - 1) * (Real.log 11 / Real.log 4)) +
      (1 - (2 * alphaRecord - 1) * (Real.log 31 / Real.log 7)) +
      (1 - (2 * alphaRecord - 1) * (Real.log 59 / Real.log 9)) +
      (1 - (2 * alphaRecord - 1) * (Real.log 103 / Real.log 11)) +
      fBin + f215 + f437 := by
  have h3 := paley_reward_rat_bound (p := 3) (t := 2) (kp := 1) (kt := 1) (qUp := 1584962500721157) (by omega) (by decide) (by decide) (by decide) (by decide)
  have h7 := paley_reward_rat_bound (p := 7) (t := 3) (kp := 2) (kt := 1) (qUp := 1771243749161423) (by omega) (by decide) (by decide) (by decide) (by decide)
  have h11 := paley_reward_rat_bound (p := 11) (t := 4) (kp := 3) (kt := 2) (qUp := 1729715809318649) (by omega) (by decide) (by decide) (by decide) (by decide)
  have h31 := paley_reward_rat_bound (p := 31) (t := 7) (kp := 4) (kt := 2) (qUp := 1764720332103851) (by omega) (by decide) (by decide) (by decide) (by decide)
  have h59 := paley_reward_rat_bound (p := 59) (t := 9) (kp := 5) (kt := 3) (qUp := 1855767264741357) (by omega) (by decide) (by decide) (by decide) (by decide)
  have h103 := paley_reward_rat_bound (p := 103) (t := 11) (kp := 6) (kt := 3) (qUp := 1932832113564683) (by omega) (by decide) (by decide) (by decide) (by decide)
  have hsum : alphaRecord <
      (1 - (2 * alphaRecord - 1) * ((1584962500721157 : ℝ) / (paleyRatDen : ℝ))) +
      (1 - (2 * alphaRecord - 1) * ((1771243749161423 : ℝ) / (paleyRatDen : ℝ))) +
      (1 - (2 * alphaRecord - 1) * ((1729715809318649 : ℝ) / (paleyRatDen : ℝ))) +
      (1 - (2 * alphaRecord - 1) * ((1764720332103851 : ℝ) / (paleyRatDen : ℝ))) +
      (1 - (2 * alphaRecord - 1) * ((1855767264741357 : ℝ) / (paleyRatDen : ℝ))) +
      (1 - (2 * alphaRecord - 1) * ((1932832113564683 : ℝ) / (paleyRatDen : ℝ))) +
      fBin + f215 + f437 := by
    unfold alphaRecord fBin f215 f437 alphaNum alphaDen fBinNum fBinDen f215Num f215Den f437Num f437Den paleyRatDen
    norm_num
  norm_num at h3 h7 h11 h31 h59 h103
  linarith

theorem alpha_record_beats_baseline :
    (473797394875551 : ℝ) / 625000000000000 < alphaRecord := by
  unfold alphaRecord alphaNum alphaDen
  norm_num

#print axioms logUnitLo_le_log
#print axioms log_le_logUnitHi
#print axioms logPosLo_le_log
#print axioms log_le_logPosHi
#print axioms negLogLo_le_neg_log
#print axioms neg_log_le_negLogHi
#print axioms binaryAutomaton_geometry_valid
#print axioms binaryAutomaton_perron_real
#print axioms growth_exceeds_four_pow_alpha
#print axioms paley_chains_valid
#print axioms crt_primes_distinct_and_prime
#print axioms global_nine_component_budget
#print axioms alpha_record_beats_baseline

end SarkozyRecord
