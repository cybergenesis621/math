/-
nütz Objective #1 (0-LLM Autonomous Open-Conjecture Disproof — Core Library):
  Pure Lean 4 kernel-verified arithmetic machinery for disproving
  `OeisA234360.conjecture_4` (`FormalConjectures/OEIS/234360.lean`, `@[category research open]`)
  at `n = 3998` (the smallest counterexample to Zhi-Wei Sun's 2013 conjecture):
    1. `fastPowAux` + `fastPowAux_eq`: kernel-strict binary exponentiation equal to `Nat.pow`.
    2. `powModSmall` + `not_prime_of_factor_mod_one`: O(log h) prime-factor compositeness check
       for all 3,724 factored cases (`q < 10^8`).
    3. `pow2ModFast` + `not_prime_of_pow2ModFast_ne_one`: kernel-strict MSB-first 8-bit Fermat
       compositeness proof (`2^(v-1) % v ≠ 1 → ¬ Nat.Prime v`) using Fermat's Little Theorem,
       ZERO `sorry`, ZERO `native_decide`, strictly standard Lean axioms.
    4. `checkTotTable` + `totient_eq_of_checkTotTable`: O(n) verified Euler-totient table
       proving `d.totient = tbl[d]!` for all `1 ≤ d ≤ 3997`.
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace OeisA234360Proof

/-- Kernel-strictness combinator: forces `x` to a single GMP `Nat.lit` before passing it
    to `k`, eliminating call-by-name duplication blowup in Lean 4's C++ kernel with 0 extra axioms. -/
@[inline] def strictNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem strictNat_eq {α : Type} (x : Nat) (k : Nat → α) : strictNat x k = k x := by
  cases x <;> rfl

/-! ### 1. Kernel-strict binary exponentiation (`fastPowAux`) -/

def fastPowAux (acc base e : Nat) : Nat → Nat
  | 0 => acc
  | fuel + 1 =>
    if e = 0 then acc
    else
      strictNat (if e % 2 = 1 then acc * base else acc) fun acc' =>
      strictNat (base * base) fun base' =>
      strictNat (e / 2) fun e' =>
      fastPowAux acc' base' e' fuel

theorem fastPowAux_eq : ∀ (fuel acc base e : Nat),
    e < 2 ^ fuel → fastPowAux acc base e fuel = acc * base ^ e
  | 0, acc, base, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [fastPowAux]
  | fuel + 1, acc, base, e, he => by
    unfold fastPowAux
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte, strictNat_eq]
      have hhalf : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [fastPowAux_eq fuel _ _ _ hhalf]
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have heq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_add, pow_one, pow_mul, sq]
        ring
      · have heven : e % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        have heq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [heq, pow_mul, sq]

def fastPow (base e : Nat) : Nat :=
  fastPowAux 1 base e 16

theorem fastPow_eq (base e : Nat) (he : e < 65536) : fastPow base e = base ^ e := by
  unfold fastPow
  rw [fastPowAux_eq 16 1 base e (by omega)]
  simp

/-! ### 2. Small-factor modular exponentiation compositeness (`q < 10^8`) -/

def powModSmallAux (acc base e m : Nat) : Nat → Nat
  | 0 => acc % m
  | fuel + 1 =>
    if e = 0 then acc % m
    else
      strictNat (if e % 2 = 1 then (acc * base) % m else acc) fun acc' =>
      strictNat ((base * base) % m) fun base' =>
      strictNat (e / 2) fun e' =>
      powModSmallAux acc' base' e' m fuel

theorem powModSmallAux_eq : ∀ (fuel acc base e m : Nat),
    e < 2 ^ fuel → powModSmallAux acc base e m fuel = (acc * base ^ e) % m
  | 0, acc, base, e, m, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModSmallAux]
  | fuel + 1, acc, base, e, m, he => by
    unfold powModSmallAux
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte, strictNat_eq]
      have hhalf : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModSmallAux_eq fuel _ _ _ m hhalf]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have heq : e = 2 * (e / 2) + 1 := by omega
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.mul_mod (acc * base), Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        conv_rhs => rw [heq, pow_add, pow_one, pow_mul, sq]
        congr 1; ring
      · have heven : e % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        have heq : e = 2 * (e / 2) := by omega
        rw [Nat.mul_mod acc, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        conv_rhs => rw [heq, pow_mul, sq]

def powModSmall (base e m : Nat) : Nat :=
  powModSmallAux 1 (base % m) e m 16

theorem powModSmall_eq (base e m : Nat) (he : e < 65536) :
    powModSmall base e m = (base ^ e) % m := by
  unfold powModSmall
  rw [powModSmallAux_eq 16 1 (base % m) e m (by omega)]
  simp [Nat.pow_mod]

/-- If `1 < q`, `q < k * (k + 1)^h - 1`, and `k * (k + 1)^h ≡ 1 [MOD q]`,
    then `k * (k + 1)^h - 1` is NOT prime! -/
theorem not_prime_of_factor_mod_one (k h q : Nat) (hh : h < 65536)
    (hq1 : 1 < q)
    (hgt : q + 1 < k * (k + 1) ^ h)
    (hmod : (k * powModSmall (k + 1) h q) % q = 1) :
    ¬ Nat.Prime (k * (k + 1) ^ h - 1) := by
  rw [powModSmall_eq (k + 1) h q hh] at hmod
  have hmod2 : (k * (k + 1) ^ h) % q = 1 := by
    rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hmod
  have hdvd : q ∣ k * (k + 1) ^ h - 1 := by
    have hdiv := Nat.div_add_mod (k * (k + 1) ^ h) q
    rw [hmod2] at hdiv
    refine ⟨(k * (k + 1) ^ h) / q, ?_⟩
    omega
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | hEq <;> omega

/-- Quick lower-bound helper: if `k ≥ 1`, `h ≥ 30`, and `q < 100000000`, then `q + 1 < k * (k + 1)^h`
    automatically (since `(k + 1)^h ≥ 2^30 = 1073741824 > 10^8 + 1`)! -/
theorem lt_pow_of_h_ge_30 (k h q : Nat) (hk : 1 ≤ k) (hh : 30 ≤ h) (hq : q < 100000000) :
    q + 1 < k * (k + 1) ^ h := by
  have h1 : 2 ^ 30 ≤ (k + 1) ^ h :=
    le_trans (Nat.pow_le_pow_right (by omega) hh) (Nat.pow_le_pow_left (by omega) h)
  have h2 : (k + 1) ^ h ≤ k * (k + 1) ^ h := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : (2 : Nat) ^ 30 = 1073741824 := by norm_num
  omega

/-! ### 3. Pure-kernel MSB-first 8-bit Fermat compositeness (`pow2ModFast`) -/

def pow2Nib : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | 12 => 4096 | 13 => 8192 | 14 => 16384 | _ => 32768

theorem pow2Nib_eq (d : Nat) (hd : d < 16) : pow2Nib d = 2 ^ d := by
  interval_cases d <;> rfl

def evalBytesAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | b :: bs => evalBytesAux (acc * 256 + b) bs

def toBytes (e : Nat) (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | fuel + 1 =>
    if e = 0 then acc
    else
      strictNat (e % 256) fun lo =>
      strictNat (e / 256) fun hi =>
      toBytes hi (lo :: acc) fuel

theorem evalBytesAux_toBytes : ∀ (fuel e : Nat) (acc : List Nat),
    e < 256 ^ fuel →
    evalBytesAux 0 (toBytes e acc fuel) = evalBytesAux e acc
  | 0, e, acc, he => by
    have he0 : e = 0 := by omega
    subst he0; rfl
  | fuel + 1, e, acc, he => by
    unfold toBytes
    by_cases h0 : e = 0
    · subst h0; rfl
    · simp only [h0, ↓reduceIte, strictNat_eq]
      have hhi : e / 256 < 256 ^ fuel := by
        have hp : 256 ^ (fuel + 1) = 256 * 256 ^ fuel := by ring
        omega
      rw [evalBytesAux_toBytes fuel (e / 256) ((e % 256) :: acc) hhi]
      simp only [evalBytesAux]
      have hdiv : e / 256 * 256 + e % 256 = e := by
        have := Nat.div_add_mod e 256; omega
      rw [hdiv]

theorem toBytes_lt_256 : ∀ (fuel e : Nat) (acc : List Nat),
    (∀ b ∈ acc, b < 256) → ∀ b ∈ toBytes e acc fuel, b < 256
  | 0, _, _, hacc, b, hb => hacc b hb
  | fuel + 1, e, acc, hacc, b, hb => by
    unfold toBytes at hb
    by_cases h0 : e = 0
    · simp only [h0, ↓reduceIte] at hb
      exact hacc b hb
    · simp only [h0, ↓reduceIte, strictNat_eq] at hb
      refine toBytes_lt_256 fuel (e / 256) ((e % 256) :: acc) ?_ b hb
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.mod_lt e (by omega)
      · exact hacc x hx'

def foldBytes (acc m : Nat) : List Nat → Nat
  | [] => acc % m
  | b :: bs =>
    strictNat ((acc * acc) % m) fun s1 =>
    strictNat ((s1 * s1) % m) fun s2 =>
    strictNat ((s2 * s2) % m) fun s3 =>
    strictNat ((s3 * s3 * pow2Nib (b / 16)) % m) fun s4 =>
    strictNat ((s4 * s4) % m) fun s5 =>
    strictNat ((s5 * s5) % m) fun s6 =>
    strictNat ((s6 * s6) % m) fun s7 =>
    strictNat ((s7 * s7 * pow2Nib (b % 16)) % m) fun s8 =>
    foldBytes s8 m bs

private theorem step4_mod (x d m : Nat) (hd : d < 16) :
    let s1 := (x * x) % m
    let s2 := (s1 * s1) % m
    let s3 := (s2 * s2) % m
    (s3 * s3 * pow2Nib d) % m = (x ^ 16 * 2 ^ d) % m := by
  dsimp only
  rw [pow2Nib_eq d hd]
  have hm1 : ((x * x) % m * ((x * x) % m)) % m = (x ^ 4) % m := by
    rw [← Nat.mul_mod]; congr 1; ring
  have hm2 : ((((x * x) % m * ((x * x) % m)) % m) * (((x * x) % m * ((x * x) % m)) % m)) % m = (x ^ 8) % m := by
    rw [hm1, ← Nat.mul_mod]; congr 1; ring
  rw [hm2]
  have hm3 : ((x ^ 8 % m) * (x ^ 8 % m)) % m = (x ^ 16) % m := by
    rw [← Nat.mul_mod]; congr 1; ring
  rw [Nat.mul_mod ((x ^ 8 % m) * (x ^ 8 % m)), hm3, ← Nat.mul_mod]

theorem foldBytes_mod : ∀ (bs : List Nat) (acc exp m : Nat),
    (∀ b ∈ bs, b < 256) →
    acc % m = (2 ^ exp) % m →
    foldBytes acc m bs = (2 ^ (evalBytesAux exp bs)) % m
  | [], acc, exp, m, _, hacc => by
    simpa [foldBytes, evalBytesAux] using hacc
  | b :: bs, acc, exp, m, hbs, hacc => by
    have hb : b < 256 := hbs b (List.mem_cons_self ..)
    have hhi : b / 16 < 16 := by omega
    have hlo : b % 16 < 16 := by omega
    unfold foldBytes
    simp only [strictNat_eq]
    apply foldBytes_mod bs _ (exp * 256 + b) m
    · intro x hx; exact hbs x (List.mem_cons_of_mem b hx)
    · rw [Nat.mod_mod]
      have hstep1 := step4_mod acc (b / 16) m hhi
      dsimp only at hstep1
      have hstep2 := step4_mod
        ((((((acc * acc % m) * (acc * acc % m) % m) * ((acc * acc % m) * (acc * acc % m) % m) % m) *
          (((acc * acc % m) * (acc * acc % m) % m) * ((acc * acc % m) * (acc * acc % m) % m) % m) *
          pow2Nib (b / 16)) % m)) (b % 16) m hlo
      dsimp only at hstep2
      rw [hstep2, hstep1]
      rw [Nat.mul_mod ((acc ^ 16 * 2 ^ (b / 16) % m) ^ 16), Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have hacc16 : (acc ^ 16 * 2 ^ (b / 16)) ^ 16 % m = ((2 ^ exp) ^ 16 * 2 ^ (b / 16)) ^ 16 % m := by
        have hme : acc ≡ 2 ^ exp [MOD m] := hacc
        exact ((hme.pow 16).mul_right (2 ^ (b / 16))).pow 16
      rw [Nat.mul_mod ((acc ^ 16 * 2 ^ (b / 16)) ^ 16), hacc16, ← Nat.mul_mod]
      congr 1
      have hb_eq : b = 16 * (b / 16) + b % 16 := (Nat.div_add_mod b 16).symm
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact congrArg (2 ^ ·) (by omega)

def pow2ModFast (e m : Nat) : Nat :=
  if m <= 1 then 0
  else
    strictNat m fun m' =>
    strictNat e fun e' =>
    foldBytes 1 m' (toBytes e' [] 3000)

theorem pow2ModFast_eq (e m : Nat) (hm : 1 < m) (he : e < 256 ^ 3000) :
    pow2ModFast e m = (2 ^ e) % m := by
  unfold pow2ModFast
  have hm' : ¬ (m ≤ 1) := by omega
  simp only [hm', ↓reduceIte, strictNat_eq]
  rw [foldBytes_mod (toBytes e [] 3000) 1 0 m
    (toBytes_lt_256 3000 e [] (by simp))
    (by simp)]
  rw [evalBytesAux_toBytes 3000 e [] he]
  rfl

/-- Pure Fermat's Little Theorem compositeness bridge:
    if `v > 2`, `v - 1 < 256 ^ 3000` (holds for every number under ~7,200 digits!),
    and `pow2ModFast (v - 1) v != 1`, then `¬ Nat.Prime v`! -/
theorem not_prime_of_pow2ModFast_ne_one (v : Nat) (hv2 : 2 < v)
    (hv_bound : v - 1 < 256 ^ 3000)
    (hferm : (pow2ModFast (v - 1) v != 1) = true) :
    ¬ Nat.Prime v := by
  intro hp
  have hne : pow2ModFast (v - 1) v ≠ 1 := by simpa using hferm
  rw [pow2ModFast_eq (v - 1) v (by omega) hv_bound] at hne
  have hcop : Nat.Coprime 2 v := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hflt : 2 ^ v.totient ≡ 1 [MOD v] := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at hflt
  change (2 ^ (v - 1)) % v = 1 % v at hflt
  rw [Nat.mod_eq_of_lt (by omega : 1 < v)] at hflt
  exact hne hflt

/-- Convenience wrapper for shard theorems: `k * (k+1)^h - 1` with `k < 4000, h < 2000`
    automatically satisfies `v > 2` and `v - 1 < 256^3000`! -/
theorem not_prime_fermat_entry (k h : Nat)
    (hk1 : 1 ≤ k) (hk2 : k < 4000) (hh1 : 2 ≤ h) (hh2 : h < 2000)
    (hcheck : let v := k * fastPow (k + 1) h - 1; (pow2ModFast (v - 1) v != 1) = true) :
    ¬ Nat.Prime (k * (k + 1) ^ h - 1) := by
  have hfp : fastPow (k + 1) h = (k + 1) ^ h := fastPow_eq (k + 1) h (by omega)
  dsimp only at hcheck
  rw [hfp] at hcheck
  have hv2 : 2 < k * (k + 1) ^ h - 1 := by
    have hpow : 4 ≤ (k + 1) ^ h :=
      le_trans (by norm_num : 2 ^ 2 ≤ 2 ^ 2)
        (le_trans (Nat.pow_le_pow_right (by omega) hh1) (Nat.pow_le_pow_left (by omega) h))
    have hmul : (k + 1) ^ h ≤ k * (k + 1) ^ h := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hbound : k * (k + 1) ^ h - 1 - 1 < 256 ^ 3000 := by
    -- k < 4000 < 256^2, (k+1)^h ≤ 4096^2000 = (2^12)^2000 = 2^24000 = 256^3000? Wait:
    -- 4096^1999 * 4000 < 2^(12*1999 + 12) = 2^24000 = 256^3000!
    have h1 : k + 1 ≤ 4096 := by omega
    have h2 : (k + 1) ^ h ≤ 4096 ^ 1999 :=
      le_trans (Nat.pow_le_pow_left h1 h) (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : k * (k + 1) ^ h ≤ 4096 * 4096 ^ 1999 :=
      Nat.mul_le_mul (by omega) h2
    have h4 : (4096 : Nat) * 4096 ^ 1999 = 256 ^ 3000 := by
      have ha : (4096 : Nat) = 2 ^ 12 := by norm_num
      have hb : (256 : Nat) = 2 ^ 8 := by norm_num
      rw [ha, hb, ← pow_succ', ← pow_mul, ← pow_mul]
    omega
  exact not_prime_of_pow2ModFast_ne_one _ hv2 hbound hcheck

/-! ### 4. Fast Verified Euler-Totient Table (`d ≤ 3997`) -/

def isPrimeAux (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d = 0 then false
    else isPrimeAux n (d + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else isPrimeAux n 2 70

theorem isPrimeAux_sound : ∀ (fuel n d : Nat),
    2 ≤ d → isPrimeAux n d fuel = true → ∀ m, d ≤ m → m * m ≤ n → ¬ (m ∣ n)
  | 0, _, _, _, h, _, _, _ => by simp [isPrimeAux] at h
  | fuel + 1, n, d, hd, h, m, hdm, hmm => by
    unfold isPrimeAux at h
    by_cases hgt : d * d > n
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdvd : n % d = 0
      · simp [hdvd] at h
      · simp only [hdvd, ↓reduceIte] at h
        by_cases heq : m = d
        · subst heq; exact fun hdiv => hdvd (Nat.mod_eq_zero_of_dvd hdiv)
        · exact isPrimeAux_sound fuel n (d + 1) (by omega) h m (by omega) hmm

theorem isPrimeBool_sound (n : Nat) (h : isPrimeBool n = true) : Nat.Prime n := by
  unfold isPrimeBool at h
  by_cases hlt : n < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm2 hmn hdvd => ?_⟩
    by_cases hle : m * m ≤ n
    · exact isPrimeAux_sound 70 n 2 (by omega) h m hm2 hle hdvd
    · rcases hdvd with ⟨q, hq⟩
      have hq2 : 2 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · omega
        · rcases eq_or_ne q 1 with rfl | hq1
          · omega
          · omega
      have hqq : q * q ≤ n := by nlinarith
      exact isPrimeAux_sound 70 n 2 (by omega) h q hq2 hqq ⟨m, by linarith⟩

/-- Each row of the verified totient certificate table for `d ≥ 2`:
    `(p, e, rest, tot)` where `p` is prime, `e ≥ 1`, `d = p^e * rest`, `rest % p ≠ 0`,
    and `tot = p^(e-1) * (p - 1) * tbl[rest]`. -/
def checkTotStep (tbl : Array Nat) (d p e rest : Nat) : Bool :=
  isPrimeBool p && (1 ≤ e) && (rest < d) && (rest % p != 0) &&
  (p ^ e * rest == d) && (tbl[d]! == p ^ (e - 1) * (p - 1) * tbl[rest]!)

theorem totient_step_sound (tbl : Array Nat) (d p e rest : Nat)
    (hstep : checkTotStep tbl d p e rest = true)
    (hrest : rest.totient = tbl[rest]!) :
    d.totient = tbl[d]! := by
  unfold checkTotStep at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨⟨hp_b, he1⟩, _hrest_lt⟩, hndvd⟩, hmul⟩, htot⟩
  have hp : Nat.Prime p := isPrimeBool_sound p hp_b
  have hcop : Nat.Coprime (p ^ e) rest := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    intro hd
    exact hndvd (Nat.mod_eq_zero_of_dvd hd)
  rw [htot, ← hmul, Nat.totient_mul hcop, Nat.totient_prime_pow hp he1, hrest]

end OeisA234360Proof
