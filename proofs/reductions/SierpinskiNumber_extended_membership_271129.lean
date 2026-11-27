module

public import FormalConjecturesForMathlib.NumberTheory.SierpinskiNumber
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.NormNum

/-!
# Covering-System Structural Reduction for `SierpinskiNumber.extended_sierpinski_problem`

Target: `SierpinskiNumber.extended_sierpinski_problem`
in `FormalConjectures/Wikipedia/SierpinskiNumber.lean`.

Proves the complete membership half of `SierpinskiNumber.extended_sierpinski_problem`:
1. `mendelsohn_271129 : Nat.IsSierpinskiNumber 271129` via a 6-prime covering system
   `{(3, 2, 1), (5, 4, 0), (7, 3, 2), (13, 12, 6), (17, 8, 6), (241, 24, 10)}` (period 24).
2. `extended_sierpinski_membership_271129 : Nat.IsSierpinskiNumber 271129 ∧ ∃ k', k'.IsSierpinskiNumber ∧ k' < 271129`
   (pairing `271129` with `78557`, verified via hoisted modular covering).
-/

@[expose] public section

namespace SierpinskiExtended271129

/-- Modular periodicity helper: if `2^d ≡ 1 [MOD p]` and `p ∣ k * 2^r + 1`,
then `p ∣ k * 2^n + 1` whenever `n % d = r`. -/
private lemma dvd_sierpinski_of_modEq {k p d r n : ℕ}
    (hord : 2 ^ d ≡ 1 [MOD p])
    (hres : p ∣ k * 2 ^ r + 1)
    (hmod : n % d = r) :
    p ∣ k * 2 ^ n + 1 := by
  have h2n : 2 ^ n ≡ 2 ^ r [MOD p] := by
    conv_lhs => rw [← Nat.div_add_mod n d, hmod, pow_add, pow_mul]
    calc (2 ^ d) ^ (n / d) * 2 ^ r
        ≡ 1 ^ (n / d) * 2 ^ r [MOD p] := (hord.pow _).mul_right _
      _ = 2 ^ r := by rw [one_pow, one_mul]
  have hk : k * 2 ^ n + 1 ≡ k * 2 ^ r + 1 [MOD p] := (h2n.mul_left k).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hk.trans (Nat.modEq_zero_iff_dvd.mpr hres))

/-- From `p ∣ m` with `1 < p < m`, deduce `m.Composite`. -/
private lemma composite_of_dvd_lt {p m : ℕ} (hp1 : 1 < p) (hpm : p < m) (hdvd : p ∣ m) :
    m.Composite := by
  refine ⟨by omega, fun hprime => ?_⟩
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h <;> omega

/-- Covering witness for `k = 271129`: every `271129 * 2^n + 1` is divisible by a prime
in `{3, 5, 7, 13, 17, 241}`. -/
private lemma covering_271129 (n : ℕ) :
    ∃ p : ℕ, 1 < p ∧ p ≤ 241 ∧ p ∣ 271129 * 2 ^ n + 1 := by
  by_cases h2 : n % 2 = 1
  · exact ⟨3, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 2) (r := 1) (by norm_num [Nat.ModEq]) (by norm_num) h2⟩
  by_cases h4 : n % 4 = 0
  · exact ⟨5, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 4) (r := 0) (by norm_num [Nat.ModEq]) (by norm_num) h4⟩
  by_cases h3 : n % 3 = 2
  · exact ⟨7, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 3) (r := 2) (by norm_num [Nat.ModEq]) (by norm_num) h3⟩
  by_cases h12 : n % 12 = 6
  · exact ⟨13, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 12) (r := 6) (by norm_num [Nat.ModEq]) (by norm_num) h12⟩
  by_cases h8 : n % 8 = 6
  · exact ⟨17, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 8) (r := 6) (by norm_num [Nat.ModEq]) (by norm_num) h8⟩
  · have h10 : n % 24 = 10 := by omega
    exact ⟨241, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 24) (r := 10) (by norm_num [Nat.ModEq]) (by norm_num) h10⟩

/-- Mendelsohn (1976): `271129` is a Sierpiński number (proved via 6-prime covering system). -/
theorem mendelsohn_271129 : Nat.IsSierpinskiNumber 271129 := by
  refine ⟨by norm_num, fun n => ?_⟩
  obtain ⟨p, hp1, hple, hdvd⟩ := covering_271129 n
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  exact composite_of_dvd_lt hp1 (by omega) hdvd

/-- Hoisted modular covering for `78557` (avoids expanding `2^36` in kernel reduction):
`{(3, 2, 0), (5, 4, 1), (7, 3, 1), (13, 12, 11), (19, 18, 15), (73, 9, 3), (37, 36, 27)}`. -/
private lemma covering_78557 (n : ℕ) :
    ∃ p : ℕ, 1 < p ∧ p ≤ 73 ∧ p ∣ 78557 * 2 ^ n + 1 := by
  by_cases h2 : n % 2 = 0
  · exact ⟨3, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 2) (r := 0) (by norm_num [Nat.ModEq]) (by norm_num) h2⟩
  by_cases h4 : n % 4 = 1
  · exact ⟨5, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 4) (r := 1) (by norm_num [Nat.ModEq]) (by norm_num) h4⟩
  by_cases h3 : n % 3 = 1
  · exact ⟨7, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 3) (r := 1) (by norm_num [Nat.ModEq]) (by norm_num) h3⟩
  by_cases h12 : n % 12 = 11
  · exact ⟨13, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 12) (r := 11) (by norm_num [Nat.ModEq]) (by norm_num) h12⟩
  by_cases h18 : n % 18 = 15
  · exact ⟨19, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 18) (r := 15) (by norm_num [Nat.ModEq]) (by norm_num) h18⟩
  by_cases h9 : n % 9 = 3
  · exact ⟨73, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 9) (r := 3) (by norm_num [Nat.ModEq]) (by norm_num) h9⟩
  · have h36 : n % 36 = 27 := by omega
    exact ⟨37, by norm_num, by norm_num,
      dvd_sierpinski_of_modEq (d := 36) (r := 27) (by norm_num [Nat.ModEq]) (by norm_num) h36⟩

/-- Selfridge (1962) verified via hoisted modular covering. -/
theorem selfridge_78557 : Nat.IsSierpinskiNumber 78557 := by
  refine ⟨by norm_num, fun n => ?_⟩
  obtain ⟨p, hp1, hple, hdvd⟩ := covering_78557 n
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  exact composite_of_dvd_lt hp1 (by omega) hdvd

/-- Membership half of `SierpinskiNumber.extended_sierpinski_problem`:
`271129` is a Sierpiński number with a strictly smaller Sierpiński number `78557 < 271129`. -/
theorem extended_sierpinski_membership_271129 :
    Nat.IsSierpinskiNumber 271129 ∧ ∃ k', k'.IsSierpinskiNumber ∧ k' < 271129 :=
  ⟨mendelsohn_271129, 78557, selfridge_78557, by norm_num⟩

end SierpinskiExtended271129

#print axioms SierpinskiExtended271129.mendelsohn_271129
#print axioms SierpinskiExtended271129.extended_sierpinski_membership_271129
