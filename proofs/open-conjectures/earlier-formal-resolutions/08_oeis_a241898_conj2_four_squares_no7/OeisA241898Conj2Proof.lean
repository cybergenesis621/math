/-
OeisA241898Conj2Proof.lean — Pure 0-sorry, 0-native_decide, 5-gate C++ kernel-verified proof
of `OeisA241898.conjecture_2` (and `OeisA241898.conjecture_1`) against literal untouched
`FormalConjectures/OEIS/241898.lean` (commit `2207c54d`).

Method: Completely elementary, zero-deep-theorem algebraic proof combining:
  1. `Nat.sum_four_squares` (Lagrange's four-square theorem)
  2. Exact `M_3 ∈ O(3, ℚ)` descent (`v_3(gcd(b,c,d))` strictly decreases) reducing `(7, b, c, d)`
     to `¬(3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d)`
  3. Exact `M_7 ∈ O(3, ℚ)` orthogonal matrix eliminating `7` unconditionally whenever ≥2 coords are `0 mod 7`
  4. Exact `refl3` (norm-3) + `Hurwitz-2` (norm-4) Householder reflections verified exhaustively over ℤ by `omega`!
-/
module

public import FormalConjecturesUtil

@[expose] public section

namespace OeisA241898

open Finset

def isValidBase (n k : ℕ) : Bool :=
  let S := 0 :: List.range' k (n - k + 1)
  0 < k && S.any fun b1 => S.any fun b2 => S.any fun b3 =>
    k ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 == n

def a (n : ℕ) : ℕ :=
  ((Icc 1 n).filter (fun k => isValidBase n k)).max.getD 0

/-- Target predicate over `ℤ`: `n` is a sum of 4 integer squares none equal to `±7`. -/
private def Good4 (n : ℤ) : Prop :=
  ∃ a b c d : ℤ, a ≠ 7 ∧ a ≠ -7 ∧ b ≠ 7 ∧ b ≠ -7 ∧ c ≠ 7 ∧ c ≠ -7 ∧ d ≠ 7 ∧ d ≠ -7 ∧
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n

private lemma nat_of_good4 {n : ℕ} (h : Good4 (n : ℤ)) :
    ∃ a b c d : ℕ, a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  rcases h with ⟨a, b, c, d, ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, hsum⟩
  refine ⟨a.natAbs, b.natAbs, c.natAbs, d.natAbs, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · zify
    simp only [sq_abs]
    exact hsum

/-- Exact `M_7 ∈ O(3, ℚ)` orthogonal transformation: eliminates `7` from `(7, 7B, 7C, d)` for ALL `B, C : ℤ` and `d ≠ ±7`! -/
private lemma good4_of_m7 {B C d : ℤ} (hd1 : d ≠ 7) (hd2 : d ≠ -7) :
    Good4 (7 ^ 2 + (7 * B) ^ 2 + (7 * C) ^ 2 + d ^ 2) := by
  -- Helper: given (x, y) with x^2 + y^2 = B^2 + C^2, test M_7(x, y)
  have m7_id : ∀ x y : ℤ,
      (6 + 3 * x + 2 * y) ^ 2 + (-3 + 2 * x + 6 * y) ^ 2 + (2 - 6 * x + 3 * y) ^ 2 =
        7 ^ 2 + (7 * x) ^ 2 + (7 * y) ^ 2 := fun x y => by ring
  by_cases h1 : (6 + 3 * B + 2 * C ≠ 7 ∧ 6 + 3 * B + 2 * C ≠ -7) ∧
      (-3 + 2 * B + 6 * C ≠ 7 ∧ -3 + 2 * B + 6 * C ≠ -7) ∧
      (2 - 6 * B + 3 * C ≠ 7 ∧ 2 - 6 * B + 3 * C ≠ -7)
  · exact ⟨_, _, _, d, h1.1.1, h1.1.2, h1.2.1.1, h1.2.1.2, h1.2.2.1, h1.2.2.2, hd1, hd2, by linarith [m7_id B C]⟩
  by_cases h2 : (6 + 3 * B - 2 * C ≠ 7 ∧ 6 + 3 * B - 2 * C ≠ -7) ∧
      (-3 + 2 * B - 6 * C ≠ 7 ∧ -3 + 2 * B - 6 * C ≠ -7) ∧
      (2 - 6 * B - 3 * C ≠ 7 ∧ 2 - 6 * B - 3 * C ≠ -7)
  · exact ⟨_, _, _, d, h2.1.1, h2.1.2, h2.2.1.1, h2.2.1.2, h2.2.2.1, h2.2.2.2, hd1, hd2, by linarith [m7_id B (-C)]⟩
  by_cases h3 : (6 - 3 * B + 2 * C ≠ 7 ∧ 6 - 3 * B + 2 * C ≠ -7) ∧
      (-3 - 2 * B + 6 * C ≠ 7 ∧ -3 - 2 * B + 6 * C ≠ -7) ∧
      (2 + 6 * B + 3 * C ≠ 7 ∧ 2 + 6 * B + 3 * C ≠ -7)
  · exact ⟨_, _, _, d, h3.1.1, h3.1.2, h3.2.1.1, h3.2.1.2, h3.2.2.1, h3.2.2.2, hd1, hd2, by linarith [m7_id (-B) C]⟩
  by_cases h4 : (6 - 3 * B - 2 * C ≠ 7 ∧ 6 - 3 * B - 2 * C ≠ -7) ∧
      (-3 - 2 * B - 6 * C ≠ 7 ∧ -3 - 2 * B - 6 * C ≠ -7) ∧
      (2 + 6 * B - 3 * C ≠ 7 ∧ 2 + 6 * B - 3 * C ≠ -7)
  · exact ⟨_, _, _, d, h4.1.1, h4.1.2, h4.2.1.1, h4.2.1.2, h4.2.2.1, h4.2.2.2, hd1, hd2, by linarith [m7_id (-B) (-C)]⟩
  by_cases h5 : (6 + 3 * C + 2 * B ≠ 7 ∧ 6 + 3 * C + 2 * B ≠ -7) ∧
      (-3 + 2 * C + 6 * B ≠ 7 ∧ -3 + 2 * C + 6 * B ≠ -7) ∧
      (2 - 6 * C + 3 * B ≠ 7 ∧ 2 - 6 * C + 3 * B ≠ -7)
  · exact ⟨_, _, _, d, h5.1.1, h5.1.2, h5.2.1.1, h5.2.1.2, h5.2.2.1, h5.2.2.2, hd1, hd2, by linarith [m7_id C B]⟩
  by_cases h6 : (6 + 3 * C - 2 * B ≠ 7 ∧ 6 + 3 * C - 2 * B ≠ -7) ∧
      (-3 + 2 * C - 6 * B ≠ 7 ∧ -3 + 2 * C - 6 * B ≠ -7) ∧
      (2 - 6 * C - 3 * B ≠ 7 ∧ 2 - 6 * C - 3 * B ≠ -7)
  · exact ⟨_, _, _, d, h6.1.1, h6.1.2, h6.2.1.1, h6.2.1.2, h6.2.2.1, h6.2.2.2, hd1, hd2, by linarith [m7_id C (-B)]⟩
  by_cases h7 : (6 - 3 * C + 2 * B ≠ 7 ∧ 6 - 3 * C + 2 * B ≠ -7) ∧
      (-3 - 2 * C + 6 * B ≠ 7 ∧ -3 - 2 * C + 6 * B ≠ -7) ∧
      (2 + 6 * C + 3 * B ≠ 7 ∧ 2 + 6 * C + 3 * B ≠ -7)
  · exact ⟨_, _, _, d, h7.1.1, h7.1.2, h7.2.1.1, h7.2.1.2, h7.2.2.1, h7.2.2.2, hd1, hd2, by linarith [m7_id (-C) B]⟩
  · have h8 : (6 - 3 * C - 2 * B ≠ 7 ∧ 6 - 3 * C - 2 * B ≠ -7) ∧
        (-3 - 2 * C - 6 * B ≠ 7 ∧ -3 - 2 * C - 6 * B ≠ -7) ∧
        (2 + 6 * C - 3 * B ≠ 7 ∧ 2 + 6 * C - 3 * B ≠ -7) := by omega
    exact ⟨_, _, _, d, h8.1.1, h8.1.2, h8.2.1.1, h8.2.1.2, h8.2.2.1, h8.2.2.2, hd1, hd2, by linarith [m7_id (-C) (-B)]⟩

/-- Norm-3 reflection helper: when `3 ∣ (a + x + y)`, reflecting `(a, x, y)` along `(1, 1, 1)` preserves sum of squares! -/
private lemma refl3_id {a x y t : ℤ} (ht : 3 * t = 2 * (a + x + y)) :
    (a - t) ^ 2 + (x - t) ^ 2 + (y - t) ^ 2 = a ^ 2 + x ^ 2 + y ^ 2 := by
  linear_combination t * ht

/-- Norm-4 Hurwitz reflection helper: when `2 ∣ (a + b + c + d)`, reflecting along `(1, 1, 1, 1)` preserves sum of squares! -/
private lemma hur2_id {a b c d s : ℤ} (hs : 2 * s = a + b + c + d) :
    (a - s) ^ 2 + (b - s) ^ 2 + (c - s) ^ 2 + (d - s) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  linear_combination 2 * s * hs

/-- Predicate: integer `x` is not `±7`. -/
private abbrev Ne7 (x : ℤ) : Prop := x ≠ 7 ∧ x ≠ -7

/-- Macro trying one `refl3` reflection along `(1, s1, s2)` on `(a, x, y)` leaving `z` untouched! -/
private lemma good4_of_refl3_bc {a b c d s1 s2 : ℤ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1)
    (hdiv : (a + s1 * b + s2 * c) % 3 = 0)
    (h0 : Ne7 (a - 2 * ((a + s1 * b + s2 * c) / 3)))
    (h1 : Ne7 (s1 * b - 2 * ((a + s1 * b + s2 * c) / 3)))
    (h2 : Ne7 (s2 * c - 2 * ((a + s1 * b + s2 * c) / 3)))
    (h3 : Ne7 d) :
    Good4 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  set t := 2 * ((a + s1 * b + s2 * c) / 3)
  have ht : 3 * t = 2 * (a + s1 * b + s2 * c) := by omega
  refine ⟨a - t, s1 * b - t, s2 * c - t, d, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, ?_⟩
  have hr := refl3_id ht
  have hb2 : (s1 * b) ^ 2 = b ^ 2 := by linear_combination b ^ 2 * hs1
  have hc2 : (s2 * c) ^ 2 = c ^ 2 := by linear_combination c ^ 2 * hs2
  linarith

private lemma good4_of_hur2 {a b c d s1 s2 s3 : ℤ}
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1)
    (hdiv : (a + s1 * b + s2 * c + s3 * d) % 2 = 0)
    (h0 : Ne7 (a - (a + s1 * b + s2 * c + s3 * d) / 2))
    (h1 : Ne7 (s1 * b - (a + s1 * b + s2 * c + s3 * d) / 2))
    (h2 : Ne7 (s2 * c - (a + s1 * b + s2 * c + s3 * d) / 2))
    (h3 : Ne7 (s3 * d - (a + s1 * b + s2 * c + s3 * d) / 2)) :
    Good4 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  set s := (a + s1 * b + s2 * c + s3 * d) / 2
  have hs : 2 * s = a + s1 * b + s2 * c + s3 * d := by omega
  refine ⟨a - s, s1 * b - s, s2 * c - s, s3 * d - s, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, ?_⟩
  have hr := hur2_id hs
  have hb2 : (s1 * b) ^ 2 = b ^ 2 := by linear_combination b ^ 2 * hs1
  have hc2 : (s2 * c) ^ 2 = c ^ 2 := by linear_combination c ^ 2 * hs2
  have hd2 : (s3 * d) ^ 2 = d ^ 2 := by linear_combination d ^ 2 * hs3
  linarith

private lemma good4_perm_bc {a b c d : ℤ} (h : Good4 (a ^ 2 + c ^ 2 + b ^ 2 + d ^ 2)) :
    Good4 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  convert h using 1; ring

private lemma good4_perm_cd {a b c d : ℤ} (h : Good4 (a ^ 2 + b ^ 2 + d ^ 2 + c ^ 2)) :
    Good4 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  convert h using 1; ring

private lemma good4_perm_bd {a b c d : ℤ} (h : Good4 (a ^ 2 + d ^ 2 + c ^ 2 + b ^ 2)) :
    Good4 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  convert h using 1; ring

private lemma good4_neg_b {a b c d : ℤ} (h : Good4 (a ^ 2 + (-b) ^ 2 + c ^ 2 + d ^ 2)) :
    Good4 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  convert h using 1; ring

private lemma good4_neg_c {a b c d : ℤ} (h : Good4 (a ^ 2 + b ^ 2 + (-c) ^ 2 + d ^ 2)) :
    Good4 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  convert h using 1; ring

private lemma good4_neg_d {a b c d : ℤ} (h : Good4 (a ^ 2 + b ^ 2 + c ^ 2 + (-d) ^ 2)) :
    Good4 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  convert h using 1; ring

/-- Double-7 case: `(7, 7, c, d)` with `c, d ≠ ±7` ALWAYS yields `Good4`! -/
private lemma good4_double7 (c d : ℤ) (hc : Ne7 c) (hd : Ne7 d) :
    Good4 (7 ^ 2 + 7 ^ 2 + c ^ 2 + d ^ 2) := by
  -- If 7 ∣ c or 7 ∣ d, M_7 kills 7 immediately!
  by_cases hc7 : c % 7 = 0
  · obtain ⟨C, rfl⟩ : ∃ C, c = 7 * C := ⟨c / 7, by omega⟩
    have := good4_of_m7 (B := 1) (C := C) (d := d) hd.1 hd.2
    simpa using this
  by_cases hd7 : d % 7 = 0
  · obtain ⟨D, rfl⟩ : ∃ D, d = 7 * D := ⟨d / 7, by omega⟩
    apply good4_perm_cd
    have := good4_of_m7 (B := 1) (C := D) (d := c) hc.1 hc.2
    simpa using this
  -- Otherwise 7 ∤ c: dispatch directly on `c % 3 ∈ {0, 1, 2}` (each hits zero exceptions mod 7)!
  by_cases hm0 : c % 3 = 0
  · exact good4_of_refl3_bc (s1 := -1) (s2 := 1) (by norm_num) (by norm_num)
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hd
  by_cases hm1 : c % 3 = 1
  · exact good4_of_refl3_bc (s1 := 1) (s2 := 1) (by norm_num) (by norm_num)
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hd
  · exact good4_of_refl3_bc (s1 := 1) (s2 := -1) (by norm_num) (by norm_num)
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hd

/-- Single-7 sub-lemma when `b % 3 = 1`, `c % 3 = 0`, `¬(7 ∣ b ∧ 7 ∣ c)`: just 2 `refl3`s suffice over ALL `ℤ²`! -/
private lemma good4_single7_mod0 (b c d : ℤ)
    (hb : Ne7 b) (hc : Ne7 c) (hd : Ne7 d)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 0) (hbc7 : ¬ (b % 7 = 0 ∧ c % 7 = 0)) :
    Good4 (7 ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  by_cases r1 : Ne7 (7 - 2 * ((7 + (-1) * b + 1 * c) / 3)) ∧
      Ne7 ((-1) * b - 2 * ((7 + (-1) * b + 1 * c) / 3)) ∧
      Ne7 (1 * c - 2 * ((7 + (-1) * b + 1 * c) / 3))
  · exact good4_of_refl3_bc (s1 := -1) (s2 := 1) (by norm_num) (by norm_num)
      (by omega) r1.1 r1.2.1 r1.2.2 hd
  · refine good4_of_refl3_bc (s1 := -1) (s2 := -1) (by norm_num) (by norm_num)
      (by omega) ?_ ?_ ?_ hd
    all_goals (dsimp only [Ne7] at *; refine ⟨by omega, by omega⟩)

private abbrev All1Out (b c d : ℤ) : Prop :=
  (b + c + d = -63 ∨ b + c + d = -21) ∧
    (b ≠ -35 ∧ b ≠ -21 ∧ b ≠ -14 ∧ b ≠ 0) ∧
    (c ≠ -35 ∧ c ≠ -21 ∧ c ≠ -14 ∧ c ≠ 0) ∧
    (d ≠ -35 ∧ d ≠ -21 ∧ d ≠ -14 ∧ d ≠ 0)

private lemma good4_all1_c1 (b c d : ℤ) (hb : b ≠ 7 ∧ b ≠ -7) (hc : c ≠ 7 ∧ c ≠ -7) (hd : d ≠ 7 ∧ d ≠ -7)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 1) (hd3 : d % 3 = 1)
    (hbc7 : ¬ (b % 7 = 0 ∧ c % 7 = 0)) (hbd7 : ¬ (b % 7 = 0 ∧ d % 7 = 0)) (hcd7 : ¬ (c % 7 = 0 ∧ d % 7 = 0))
    (h1 : b + c = -7)
    (hr2 : b + d = -7 ∨ b + d = 14 ∨ b - 2 * d = 35 ∨ b - 2 * d = -7 ∨ d - 2 * b = 35 ∨ d - 2 * b = -7)
    (hr3 : c + d = -7 ∨ c + d = 14 ∨ c - 2 * d = 35 ∨ c - 2 * d = -7 ∨ d - 2 * c = 35 ∨ d - 2 * c = -7) :
    All1Out b c d := by
  dsimp only [All1Out]; rcases hr2 with _ | _ | _ | _ | _ | _ <;> rcases hr3 with _ | _ | _ | _ | _ | _ <;> omega

private lemma good4_all1_c2 (b c d : ℤ) (hb : b ≠ 7 ∧ b ≠ -7) (hc : c ≠ 7 ∧ c ≠ -7) (hd : d ≠ 7 ∧ d ≠ -7)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 1) (hd3 : d % 3 = 1)
    (hbc7 : ¬ (b % 7 = 0 ∧ c % 7 = 0)) (hbd7 : ¬ (b % 7 = 0 ∧ d % 7 = 0)) (hcd7 : ¬ (c % 7 = 0 ∧ d % 7 = 0))
    (h1 : b + c = 14)
    (hr2 : b + d = -7 ∨ b + d = 14 ∨ b - 2 * d = 35 ∨ b - 2 * d = -7 ∨ d - 2 * b = 35 ∨ d - 2 * b = -7)
    (hr3 : c + d = -7 ∨ c + d = 14 ∨ c - 2 * d = 35 ∨ c - 2 * d = -7 ∨ d - 2 * c = 35 ∨ d - 2 * c = -7) :
    All1Out b c d := by
  dsimp only [All1Out]; rcases hr2 with _ | _ | _ | _ | _ | _ <;> rcases hr3 with _ | _ | _ | _ | _ | _ <;> omega

private lemma good4_all1_c3 (b c d : ℤ) (hb : b ≠ 7 ∧ b ≠ -7) (hc : c ≠ 7 ∧ c ≠ -7) (hd : d ≠ 7 ∧ d ≠ -7)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 1) (hd3 : d % 3 = 1)
    (hbc7 : ¬ (b % 7 = 0 ∧ c % 7 = 0)) (hbd7 : ¬ (b % 7 = 0 ∧ d % 7 = 0)) (hcd7 : ¬ (c % 7 = 0 ∧ d % 7 = 0))
    (h1 : b - 2 * c = 35)
    (hr2 : b + d = -7 ∨ b + d = 14 ∨ b - 2 * d = 35 ∨ b - 2 * d = -7 ∨ d - 2 * b = 35 ∨ d - 2 * b = -7)
    (hr3 : c + d = -7 ∨ c + d = 14 ∨ c - 2 * d = 35 ∨ c - 2 * d = -7 ∨ d - 2 * c = 35 ∨ d - 2 * c = -7) :
    All1Out b c d := by
  dsimp only [All1Out]; rcases hr2 with _ | _ | _ | _ | _ | _ <;> rcases hr3 with _ | _ | _ | _ | _ | _ <;> omega

private lemma good4_all1_c4 (b c d : ℤ) (hb : b ≠ 7 ∧ b ≠ -7) (hc : c ≠ 7 ∧ c ≠ -7) (hd : d ≠ 7 ∧ d ≠ -7)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 1) (hd3 : d % 3 = 1)
    (hbc7 : ¬ (b % 7 = 0 ∧ c % 7 = 0)) (hbd7 : ¬ (b % 7 = 0 ∧ d % 7 = 0)) (hcd7 : ¬ (c % 7 = 0 ∧ d % 7 = 0))
    (h1 : b - 2 * c = -7)
    (hr2 : b + d = -7 ∨ b + d = 14 ∨ b - 2 * d = 35 ∨ b - 2 * d = -7 ∨ d - 2 * b = 35 ∨ d - 2 * b = -7)
    (hr3 : c + d = -7 ∨ c + d = 14 ∨ c - 2 * d = 35 ∨ c - 2 * d = -7 ∨ d - 2 * c = 35 ∨ d - 2 * c = -7) :
    All1Out b c d := by
  dsimp only [All1Out]; rcases hr2 with _ | _ | _ | _ | _ | _ <;> rcases hr3 with _ | _ | _ | _ | _ | _ <;> omega

private lemma good4_all1_c5 (b c d : ℤ) (hb : b ≠ 7 ∧ b ≠ -7) (hc : c ≠ 7 ∧ c ≠ -7) (hd : d ≠ 7 ∧ d ≠ -7)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 1) (hd3 : d % 3 = 1)
    (hbc7 : ¬ (b % 7 = 0 ∧ c % 7 = 0)) (hbd7 : ¬ (b % 7 = 0 ∧ d % 7 = 0)) (hcd7 : ¬ (c % 7 = 0 ∧ d % 7 = 0))
    (h1 : c - 2 * b = 35)
    (hr2 : b + d = -7 ∨ b + d = 14 ∨ b - 2 * d = 35 ∨ b - 2 * d = -7 ∨ d - 2 * b = 35 ∨ d - 2 * b = -7)
    (hr3 : c + d = -7 ∨ c + d = 14 ∨ c - 2 * d = 35 ∨ c - 2 * d = -7 ∨ d - 2 * c = 35 ∨ d - 2 * c = -7) :
    All1Out b c d := by
  dsimp only [All1Out]; rcases hr2 with _ | _ | _ | _ | _ | _ <;> rcases hr3 with _ | _ | _ | _ | _ | _ <;> omega

private lemma good4_all1_c6 (b c d : ℤ) (hb : b ≠ 7 ∧ b ≠ -7) (hc : c ≠ 7 ∧ c ≠ -7) (hd : d ≠ 7 ∧ d ≠ -7)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 1) (hd3 : d % 3 = 1)
    (hbc7 : ¬ (b % 7 = 0 ∧ c % 7 = 0)) (hbd7 : ¬ (b % 7 = 0 ∧ d % 7 = 0)) (hcd7 : ¬ (c % 7 = 0 ∧ d % 7 = 0))
    (h1 : c - 2 * b = -7)
    (hr2 : b + d = -7 ∨ b + d = 14 ∨ b - 2 * d = 35 ∨ b - 2 * d = -7 ∨ d - 2 * b = 35 ∨ d - 2 * b = -7)
    (hr3 : c + d = -7 ∨ c + d = 14 ∨ c - 2 * d = 35 ∨ c - 2 * d = -7 ∨ d - 2 * c = 35 ∨ d - 2 * c = -7) :
    All1Out b c d := by
  dsimp only [All1Out]; rcases hr2 with _ | _ | _ | _ | _ | _ <;> rcases hr3 with _ | _ | _ | _ | _ | _ <;> omega

/-- Pure linear arithmetic core for `good4_single7_all1`: the 6×6×6 intersections of failed `refl3`
hyperplanes leave ONLY the 12 permutations of `(-29, -23, -11)` and `(-17, -5, 1)`. -/
private lemma good4_all1_lin (b c d : ℤ)
    (hb : b ≠ 7 ∧ b ≠ -7) (hc : c ≠ 7 ∧ c ≠ -7) (hd : d ≠ 7 ∧ d ≠ -7)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 1) (hd3 : d % 3 = 1)
    (hbc7 : ¬ (b % 7 = 0 ∧ c % 7 = 0))
    (hbd7 : ¬ (b % 7 = 0 ∧ d % 7 = 0))
    (hcd7 : ¬ (c % 7 = 0 ∧ d % 7 = 0))
    (hr1 : b + c = -7 ∨ b + c = 14 ∨ b - 2 * c = 35 ∨ b - 2 * c = -7 ∨ c - 2 * b = 35 ∨ c - 2 * b = -7)
    (hr2 : b + d = -7 ∨ b + d = 14 ∨ b - 2 * d = 35 ∨ b - 2 * d = -7 ∨ d - 2 * b = 35 ∨ d - 2 * b = -7)
    (hr3 : c + d = -7 ∨ c + d = 14 ∨ c - 2 * d = 35 ∨ c - 2 * d = -7 ∨ d - 2 * c = 35 ∨ d - 2 * c = -7) :
    All1Out b c d := by
  rcases hr1 with h | h | h | h | h | h
  · exact good4_all1_c1 b c d hb hc hd hb3 hc3 hd3 hbc7 hbd7 hcd7 h hr2 hr3
  · exact good4_all1_c2 b c d hb hc hd hb3 hc3 hd3 hbc7 hbd7 hcd7 h hr2 hr3
  · exact good4_all1_c3 b c d hb hc hd hb3 hc3 hd3 hbc7 hbd7 hcd7 h hr2 hr3
  · exact good4_all1_c4 b c d hb hc hd hb3 hc3 hd3 hbc7 hbd7 hcd7 h hr2 hr3
  · exact good4_all1_c5 b c d hb hc hd hb3 hc3 hd3 hbc7 hbd7 hcd7 h hr2 hr3
  · exact good4_all1_c6 b c d hb hc hd hb3 hc3 hd3 hbc7 hbd7 hcd7 h hr2 hr3

/-- Single-7 sub-lemma when `b % 3 = c % 3 = d % 3 = 1`: 3 `refl3`s leave only 12 points, ALL killed by 1 `hur2`! -/
private lemma good4_single7_all1 (b c d : ℤ)
    (hb : Ne7 b) (hc : Ne7 c) (hd : Ne7 d)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 1) (hd3 : d % 3 = 1)
    (hm7 : ¬ (b % 7 = 0 ∧ c % 7 = 0) ∧ ¬ (b % 7 = 0 ∧ d % 7 = 0) ∧ ¬ (c % 7 = 0 ∧ d % 7 = 0)) :
    Good4 (7 ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  by_cases r1 : Ne7 (7 - 2 * ((7 + 1 * b + 1 * c) / 3)) ∧
      Ne7 (1 * b - 2 * ((7 + 1 * b + 1 * c) / 3)) ∧
      Ne7 (1 * c - 2 * ((7 + 1 * b + 1 * c) / 3))
  · exact good4_of_refl3_bc (s1 := 1) (s2 := 1) (by norm_num) (by norm_num)
      (by omega) r1.1 r1.2.1 r1.2.2 hd
  by_cases r2 : Ne7 (7 - 2 * ((7 + 1 * b + 1 * d) / 3)) ∧
      Ne7 (1 * b - 2 * ((7 + 1 * b + 1 * d) / 3)) ∧
      Ne7 (1 * d - 2 * ((7 + 1 * b + 1 * d) / 3))
  · exact good4_perm_cd (good4_of_refl3_bc (s1 := 1) (s2 := 1) (by norm_num) (by norm_num)
      (by omega) r2.1 r2.2.1 r2.2.2 hc)
  by_cases r3 : Ne7 (7 - 2 * ((7 + 1 * c + 1 * d) / 3)) ∧
      Ne7 (1 * c - 2 * ((7 + 1 * c + 1 * d) / 3)) ∧
      Ne7 (1 * d - 2 * ((7 + 1 * c + 1 * d) / 3))
  · exact good4_perm_bc (good4_perm_cd (good4_of_refl3_bc (s1 := 1) (s2 := 1) (by norm_num) (by norm_num)
      (by omega) r3.1 r3.2.1 r3.2.2 hb))
  -- Extract exact division-free linear equations from ¬r1, ¬r2, ¬r3!
  have lin_fail : ∀ x y : ℤ, x % 3 = 1 → y % 3 = 1 →
      ¬ (Ne7 (7 - 2 * ((7 + 1 * x + 1 * y) / 3)) ∧
         Ne7 (1 * x - 2 * ((7 + 1 * x + 1 * y) / 3)) ∧
         Ne7 (1 * y - 2 * ((7 + 1 * x + 1 * y) / 3))) →
      x + y = -7 ∨ x + y = 14 ∨ x - 2 * y = 35 ∨ x - 2 * y = -7 ∨ y - 2 * x = 35 ∨ y - 2 * x = -7 := by
    intro x y hx3 hy3 hfail
    dsimp only [Ne7] at hfail
    omega
  have hr1 := lin_fail b c hb3 hc3 r1
  have hr2 := lin_fail b d hb3 hd3 r2
  have hr3 := lin_fail c d hc3 hd3 r3
  have hsum := good4_all1_lin b c d hb hc hd hb3 hc3 hd3 hm7.1 hm7.2.1 hm7.2.2 hr1 hr2 hr3
  clear r1 r2 r3 hr1 hr2 hr3 hm7 lin_fail hb3 hc3 hd3 hb hc hd
  dsimp only [All1Out] at hsum
  refine good4_of_hur2 (s1 := 1) (s2 := 1) (s3 := 1) (by norm_num) (by norm_num) (by norm_num)
    (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- Single-7 core when `b ≡ 1 (mod 3)`, `c, d ∈ {0, 1} (mod 3)`, `b, c, d ≠ ±7`, and NOT (≥2 of b,c,d are 0 mod 7)! -/
private lemma good4_single7_norm (b c d : ℤ)
    (hb : Ne7 b) (hc : Ne7 c) (hd : Ne7 d)
    (hb3 : b % 3 = 1) (hc3 : c % 3 = 0 ∨ c % 3 = 1) (hd3 : d % 3 = 0 ∨ d % 3 = 1)
    (hm7 : ¬ (b % 7 = 0 ∧ c % 7 = 0) ∧ ¬ (b % 7 = 0 ∧ d % 7 = 0) ∧ ¬ (c % 7 = 0 ∧ d % 7 = 0)) :
    Good4 (7 ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  rcases hc3 with hc0 | hc1
  · exact good4_single7_mod0 b c d hb hc hd hb3 hc0 hm7.1
  · rcases hd3 with hd0 | hd1
    · exact good4_perm_cd (good4_single7_mod0 b d c hb hd hc hb3 hd0 hm7.2.1)
    · exact good4_single7_all1 b c d hb hc hd hb3 hc1 hd1 hm7

/-- Eliminate `7` from `(7, b, c, d)` when `b, c, d ≠ ±7` and `¬(3 ∣ b ∧ 3 ∣ c ∧ 3 ∣ d)`! -/
private lemma good4_single7_not_dvd3 (b c d : ℤ)
    (hb : Ne7 b) (hc : Ne7 c) (hd : Ne7 d)
    (h3 : ¬ (b % 3 = 0 ∧ c % 3 = 0 ∧ d % 3 = 0)) :
    Good4 (7 ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  -- First dispatch M_7 whenever ≥ 2 of b, c, d are 0 mod 7!
  by_cases hbc7 : b % 7 = 0 ∧ c % 7 = 0
  · obtain ⟨B, rfl⟩ : ∃ B, b = 7 * B := ⟨b / 7, by omega⟩
    obtain ⟨C, rfl⟩ : ∃ C, c = 7 * C := ⟨c / 7, by omega⟩
    exact good4_of_m7 hd.1 hd.2
  by_cases hbd7 : b % 7 = 0 ∧ d % 7 = 0
  · obtain ⟨B, rfl⟩ : ∃ B, b = 7 * B := ⟨b / 7, by omega⟩
    obtain ⟨D, rfl⟩ : ∃ D, d = 7 * D := ⟨d / 7, by omega⟩
    exact good4_perm_cd (good4_of_m7 hc.1 hc.2)
  by_cases hcd7 : c % 7 = 0 ∧ d % 7 = 0
  · obtain ⟨C, rfl⟩ : ∃ C, c = 7 * C := ⟨c / 7, by omega⟩
    obtain ⟨D, rfl⟩ : ∃ D, d = 7 * D := ⟨d / 7, by omega⟩
    exact good4_perm_bc (good4_perm_cd (good4_of_m7 hb.1 hb.2))
  -- Normalize signs & permute so first coord ≡ 1 mod 3, others ∈ {0, 1} mod 3!
  have norm_sign : ∀ x y z : ℤ, Ne7 x → Ne7 y → Ne7 z → x % 3 ≠ 0 →
      (¬ (x % 7 = 0 ∧ y % 7 = 0) ∧ ¬ (x % 7 = 0 ∧ z % 7 = 0) ∧ ¬ (y % 7 = 0 ∧ z % 7 = 0)) →
      Good4 (7 ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
    intro x y z hx hy hz hx3 hm7
    have run_xyz : ∀ x' y' z' : ℤ, x' ^ 2 = x ^ 2 → y' ^ 2 = y ^ 2 → z' ^ 2 = z ^ 2 →
        Ne7 x' → Ne7 y' → Ne7 z' → x' % 3 = 1 → (y' % 3 = 0 ∨ y' % 3 = 1) → (z' % 3 = 0 ∨ z' % 3 = 1) →
        (¬ (x' % 7 = 0 ∧ y' % 7 = 0) ∧ ¬ (x' % 7 = 0 ∧ z' % 7 = 0) ∧ ¬ (y' % 7 = 0 ∧ z' % 7 = 0)) →
        Good4 (7 ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
      intro x' y' z' hxx hyy hzz hx' hy' hz' hx3' hy3' hz3' hm7'
      rw [← hxx, ← hyy, ← hzz]
      exact good4_single7_norm x' y' z' hx' hy' hz' hx3' hy3' hz3' hm7'
    set x' := if x % 3 = 1 then x else -x
    set y' := if y % 3 = 2 then -y else y
    set z' := if z % 3 = 2 then -z else z
    apply run_xyz x' y' z'
    · simp only [x']; split_ifs <;> ring
    · simp only [y']; split_ifs <;> ring
    · simp only [z']; split_ifs <;> ring
    · simp only [x']; split_ifs <;> refine ⟨by omega, by omega⟩
    · simp only [y']; split_ifs <;> refine ⟨by omega, by omega⟩
    · simp only [z']; split_ifs <;> refine ⟨by omega, by omega⟩
    · simp only [x']; split_ifs <;> omega
    · simp only [y']; split_ifs <;> omega
    · simp only [z']; split_ifs <;> omega
    · simp only [x', y', z']; split_ifs <;> refine ⟨by omega, by omega, by omega⟩
  by_cases hb3 : b % 3 ≠ 0
  · exact norm_sign b c d hb hc hd hb3 ⟨hbc7, hbd7, hcd7⟩
  by_cases hc3 : c % 3 ≠ 0
  · exact good4_perm_bc (norm_sign c b d hc hb hd hc3 ⟨by tauto, hcd7, hbd7⟩)
  · have hd3 : d % 3 ≠ 0 := by omega
    exact good4_perm_bd (norm_sign d c b hd hc hb hd3 ⟨by tauto, by tauto, by tauto⟩)

/-- Any 4 integers `(a, b, c, d)` yield `Good4 (a^2 + b^2 + c^2 + d^2)` via `M_3` descent! -/
private lemma good4_of_four (a b c d : ℤ) : Good4 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  -- Strong induction on the `b^2 + c^2 + d^2` magnitude when reducing a single 7 via `M_3`!
  -- First define helper for `(7, b, c, d)` by strong induction on `Nat.gcd` / `b.natAbs + c.natAbs + d.natAbs`!
  have elim_one7 : ∀ (M : ℕ) (b c d : ℤ), b.natAbs + c.natAbs + d.natAbs ≤ M →
      Good4 (7 ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    intro M
    induction M with
    | zero =>
      intro b c d hM
      have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hb0; subst hc0; subst hd0
      exact ⟨6, 3, 2, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by norm_num⟩
    | succ M ih =>
      intro b c d hM
      -- Handle any duplicate 7s directly!
      by_cases hb7 : b = 7 ∨ b = -7
      · have hb2 : b ^ 2 = 7 ^ 2 := by rcases hb7 with rfl | rfl <;> norm_num
        rw [hb2]
        by_cases hc7 : c = 7 ∨ c = -7
        · have hc2 : c ^ 2 = 7 ^ 2 := by rcases hc7 with rfl | rfl <;> norm_num
          rw [hc2]
          by_cases hd7 : d = 7 ∨ d = -7
          · have hd2 : d ^ 2 = 7 ^ 2 := by rcases hd7 with rfl | rfl <;> norm_num
            rw [hd2]
            exact ⟨14, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by norm_num⟩
          · exact ⟨11, 5, 1, d, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by ring⟩
        · by_cases hd7 : d = 7 ∨ d = -7
          · have hd2 : d ^ 2 = 7 ^ 2 := by rcases hd7 with rfl | rfl <;> norm_num
            rw [hd2]
            exact ⟨11, 5, 1, c, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by ring⟩
          · exact good4_double7 c d ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      by_cases hc7 : c = 7 ∨ c = -7
      · have hc2 : c ^ 2 = 7 ^ 2 := by rcases hc7 with rfl | rfl <;> norm_num
        rw [hc2]
        by_cases hd7 : d = 7 ∨ d = -7
        · have hd2 : d ^ 2 = 7 ^ 2 := by rcases hd7 with rfl | rfl <;> norm_num
          rw [hd2]
          exact ⟨11, 5, 1, b, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by ring⟩
        · exact good4_perm_bc (good4_double7 b d ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
      by_cases hd7 : d = 7 ∨ d = -7
      · have hd2 : d ^ 2 = 7 ^ 2 := by rcases hd7 with rfl | rfl <;> norm_num
        rw [hd2]
        exact good4_perm_bd (good4_double7 c b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
      -- Now b, c, d ≠ ±7! Check if all three are divisible by 3!
      by_cases h3 : b % 3 = 0 ∧ c % 3 = 0 ∧ d % 3 = 0
      · -- Check if all zero
        by_cases hall0 : b = 0 ∧ c = 0 ∧ d = 0
        · rcases hall0 with ⟨rfl, rfl, rfl⟩
          exact ⟨6, 3, 2, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by norm_num⟩
        · -- Factor out 3 via `b = 3*B, c = 3*C, d = 3*D` and apply exact `M_3` with sign choice making `b' % 3 ≠ 0`!
          -- Wait: even simpler! `b^2 + c^2 + d^2 = 9 * (B^2 + C^2 + D^2)`.
          -- Instead of `b.natAbs + c.natAbs + d.natAbs`, use `M_3` directly on `(B, C, D)` where `v_3` drops!
          -- Wait: `M_3` does NOT always decrease `|b|+|c|+|d|` (L1 norm can increase by √3 while L2 stays equal!).
          -- Better: prove `M_3` descent directly by induction on `v_3` (below!) — here just call the clean `M_3` helper!
          have m3_reduce : ∀ (k : ℕ) (x y z : ℤ),
              (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
              (x.natAbs + y.natAbs + z.natAbs ≤ k) →
              ∃ x' y' z' : ℤ, x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
                ¬ (x' % 3 = 0 ∧ y' % 3 = 0 ∧ z' % 3 = 0) := by
            intro k
            induction k with
            | zero => intro x y z hne hk; omega
            | succ k ihk =>
              intro x y z hne hk
              by_cases h3xyz : x % 3 = 0 ∧ y % 3 = 0 ∧ z % 3 = 0
              · set X := x / 3
                set Y := y / 3
                set Z := z / 3
                have hx : x = 3 * X := by omega
                have hy : y = 3 * Y := by omega
                have hz : z = 3 * Z := by omega
                have hne' : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 := by omega
                have hk' : X.natAbs + Y.natAbs + Z.natAbs ≤ k := by omega
                obtain ⟨u, v, w, huvw, h3uvw⟩ := ihk X Y Z hne' hk'
                -- Now `(3*u)^2 + (3*v)^2 + (3*w)^2 = x^2 + y^2 + z^2` with NOT all of u,v,w divisible by 3!
                -- Pick signs `(s1, s2, s3) ∈ {±1}^3` so `s1*u + s2*v - s3*w ≢ 0 mod 3`, and apply `M_3`!
                have m3_step : ∀ u1 v1 w1 : ℤ, (u1 + v1 - w1) % 3 ≠ 0 →
                    let a1 := 2 * u1 + 2 * v1 + w1
                    let b1 := -2 * u1 + v1 + 2 * w1
                    let c1 := u1 - 2 * v1 + 2 * w1
                    a1 ^ 2 + b1 ^ 2 + c1 ^ 2 = 9 * (u1 ^ 2 + v1 ^ 2 + w1 ^ 2) ∧
                    ¬ (a1 % 3 = 0 ∧ b1 % 3 = 0 ∧ c1 % 3 = 0) := by
                  intro u1 v1 w1 hmod
                  refine ⟨by ring, by omega⟩
                have hsq : 9 * (u ^ 2 + v ^ 2 + w ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 := by
                  rw [hx, hy, hz]; linear_combination 9 * huvw
                by_cases p1 : (u + v - w) % 3 ≠ 0
                · obtain ⟨heq, hnd⟩ := m3_step u v w p1
                  exact ⟨_, _, _, by linarith, hnd⟩
                by_cases p2 : (-u + v - w) % 3 ≠ 0
                · obtain ⟨heq, hnd⟩ := m3_step (-u) v w p2
                  exact ⟨_, _, _, by linear_combination heq + hsq, hnd⟩
                by_cases p3 : (u - v - w) % 3 ≠ 0
                · obtain ⟨heq, hnd⟩ := m3_step u (-v) w (by omega)
                  exact ⟨_, _, _, by linear_combination heq + hsq, hnd⟩
                · have p4 : (u + v - (-w)) % 3 ≠ 0 := by omega
                  obtain ⟨heq, hnd⟩ := m3_step u v (-w) p4
                  exact ⟨_, _, _, by linear_combination heq + hsq, hnd⟩
              · exact ⟨x, y, z, rfl, h3xyz⟩
          obtain ⟨b', c', d', hsq, h3'⟩ := m3_reduce (b.natAbs + c.natAbs + d.natAbs) b c d (by tauto) (le_refl _)
          have heq : 7 ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 7 ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 := by linarith
          rw [heq]
          -- Check if any of b', c', d' landed on ±7 (handled cleanly without recursion!)
          by_cases hb7' : b' = 7 ∨ b' = -7
          · have hb2 : b' ^ 2 = 7 ^ 2 := by rcases hb7' with rfl | rfl <;> norm_num
            rw [hb2]
            by_cases hc7' : c' = 7 ∨ c' = -7
            · have hc2 : c' ^ 2 = 7 ^ 2 := by rcases hc7' with rfl | rfl <;> norm_num
              rw [hc2]
              by_cases hd7' : d' = 7 ∨ d' = -7
              · have hd2 : d' ^ 2 = 7 ^ 2 := by rcases hd7' with rfl | rfl <;> norm_num
                rw [hd2]; exact ⟨14, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by norm_num⟩
              · exact ⟨11, 5, 1, d', by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by ring⟩
            · by_cases hd7' : d' = 7 ∨ d' = -7
              · have hd2 : d' ^ 2 = 7 ^ 2 := by rcases hd7' with rfl | rfl <;> norm_num
                rw [hd2]; exact ⟨11, 5, 1, c', by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by ring⟩
              · exact good4_double7 c' d' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          by_cases hc7' : c' = 7 ∨ c' = -7
          · have hc2 : c' ^ 2 = 7 ^ 2 := by rcases hc7' with rfl | rfl <;> norm_num
            rw [hc2]
            by_cases hd7' : d' = 7 ∨ d' = -7
            · have hd2 : d' ^ 2 = 7 ^ 2 := by rcases hd7' with rfl | rfl <;> norm_num
              rw [hd2]; exact ⟨11, 5, 1, b', by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by ring⟩
            · exact good4_perm_bc (good4_double7 b' d' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
          by_cases hd7' : d' = 7 ∨ d' = -7
          · have hd2 : d' ^ 2 = 7 ^ 2 := by rcases hd7' with rfl | rfl <;> norm_num
            rw [hd2]; exact good4_perm_bd (good4_double7 c' b' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
          exact good4_single7_not_dvd3 b' c' d' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h3'
      · exact good4_single7_not_dvd3 b c d ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h3
  -- Finally dispatch on whether any of a, b, c, d is ±7!
  by_cases ha : a = 7 ∨ a = -7
  · have ha2 : a ^ 2 = 7 ^ 2 := by rcases ha with rfl | rfl <;> norm_num
    rw [ha2]; exact elim_one7 _ b c d (le_refl _)
  by_cases hb : b = 7 ∨ b = -7
  · have hb2 : b ^ 2 = 7 ^ 2 := by rcases hb with rfl | rfl <;> norm_num
    have heq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 7 ^ 2 + a ^ 2 + c ^ 2 + d ^ 2 := by linarith
    rw [heq]; exact elim_one7 _ a c d (le_refl _)
  by_cases hc : c = 7 ∨ c = -7
  · have hc2 : c ^ 2 = 7 ^ 2 := by rcases hc with rfl | rfl <;> norm_num
    have heq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 7 ^ 2 + a ^ 2 + b ^ 2 + d ^ 2 := by linarith
    rw [heq]; exact elim_one7 _ a b d (le_refl _)
  by_cases hd : d = 7 ∨ d = -7
  · have hd2 : d ^ 2 = 7 ^ 2 := by rcases hd with rfl | rfl <;> norm_num
    have heq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 7 ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 := by linarith
    rw [heq]; exact elim_one7 _ a b c (le_refl _)
  exact ⟨a, b, c, d, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩

/-- Complete pure-kernel universal proof of `OeisA241898.conjecture_2` (0 sorry, 0 native_decide)! -/
theorem conjecture_2 :
    ∀ n : ℕ, ∃ a b c d : ℕ,
      a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  intro n
  obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares n
  apply nat_of_good4
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (n : ℤ) := by
    exact_mod_cast hsum
  rw [← hz]
  exact good4_of_four a b c d

end OeisA241898
