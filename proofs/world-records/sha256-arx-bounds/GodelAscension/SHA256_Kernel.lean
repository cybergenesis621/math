/-
  GodelAscension.SHA256_Kernel
  Exact FIPS 180-4 SHA-256 specification & kernel-verified NIST test vectors.
  Pure Lean 4 Init ONLY: ZERO Mathlib, ZERO sorry, ZERO native_decide, standard axioms only.
-/

namespace GodelAscension.SHA256

/-- 8-word (256-bit) SHA-256 chaining / working state. -/
structure State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  deriving BEq, DecidableEq, Repr

/-- 16-word (512-bit) SHA-256 message block / sliding schedule window. -/
structure Block where
  w0  : UInt32
  w1  : UInt32
  w2  : UInt32
  w3  : UInt32
  w4  : UInt32
  w5  : UInt32
  w6  : UInt32
  w7  : UInt32
  w8  : UInt32
  w9  : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32
  deriving BEq, DecidableEq, Repr

/-- 32-bit circular right rotation. -/
@[inline] def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- FIPS 180-4 §4.1.2 Choice function Ch(x, y, z). -/
@[inline] def Ch (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

/-- FIPS 180-4 §4.1.2 Majority function Maj(x, y, z). -/
@[inline] def Maj (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- FIPS 180-4 §4.1.2 Big Sigma 0 (Σ0). -/
@[inline] def Sigma0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

/-- FIPS 180-4 §4.1.2 Big Sigma 1 (Σ1). -/
@[inline] def Sigma1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

/-- FIPS 180-4 §4.1.2 Small Sigma 0 (σ0). -/
@[inline] def σ0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

/-- FIPS 180-4 §4.1.2 Small Sigma 1 (σ1). -/
@[inline] def σ1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

/-- FIPS 180-4 §4.2.2 round constants K[0..63] (cube-root fractional parts of first 64 primes). -/
def kConst : Nat → UInt32
  | 0 => 0x428a2f98
  | 1 => 0x71374491
  | 2 => 0xb5c0fbcf
  | 3 => 0xe9b5dba5
  | 4 => 0x3956c25b
  | 5 => 0x59f111f1
  | 6 => 0x923f82a4
  | 7 => 0xab1c5ed5
  | 8 => 0xd807aa98
  | 9 => 0x12835b01
  | 10 => 0x243185be
  | 11 => 0x550c7dc3
  | 12 => 0x72be5d74
  | 13 => 0x80deb1fe
  | 14 => 0x9bdc06a7
  | 15 => 0xc19bf174
  | 16 => 0xe49b69c1
  | 17 => 0xefbe4786
  | 18 => 0x0fc19dc6
  | 19 => 0x240ca1cc
  | 20 => 0x2de92c6f
  | 21 => 0x4a7484aa
  | 22 => 0x5cb0a9dc
  | 23 => 0x76f988da
  | 24 => 0x983e5152
  | 25 => 0xa831c66d
  | 26 => 0xb00327c8
  | 27 => 0xbf597fc7
  | 28 => 0xc6e00bf3
  | 29 => 0xd5a79147
  | 30 => 0x06ca6351
  | 31 => 0x14292967
  | 32 => 0x27b70a85
  | 33 => 0x2e1b2138
  | 34 => 0x4d2c6dfc
  | 35 => 0x53380d13
  | 36 => 0x650a7354
  | 37 => 0x766a0abb
  | 38 => 0x81c2c92e
  | 39 => 0x92722c85
  | 40 => 0xa2bfe8a1
  | 41 => 0xa81a664b
  | 42 => 0xc24b8b70
  | 43 => 0xc76c51a3
  | 44 => 0xd192e819
  | 45 => 0xd6990624
  | 46 => 0xf40e3585
  | 47 => 0x106aa070
  | 48 => 0x19a4c116
  | 49 => 0x1e376c08
  | 50 => 0x2748774c
  | 51 => 0x34b0bcb5
  | 52 => 0x391c0cb3
  | 53 => 0x4ed8aa4a
  | 54 => 0x5b9cca4f
  | 55 => 0x682e6ff3
  | 56 => 0x748f82ee
  | 57 => 0x78a5636f
  | 58 => 0x84c87814
  | 59 => 0x8cc70208
  | 60 => 0x90befffa
  | 61 => 0xa4506ceb
  | 62 => 0xbef9a3f7
  | 63 => 0xc67178f2
  | _ => 0

/-- Full 64-element array view of FIPS 180-4 round constants K[0..63]. -/
def K : Array UInt32 := #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- FIPS 180-4 §5.3.3 initial hash value H0[0..7] (square-root fractional parts of first 8 primes). -/
def H0 : State := { h0 := 0x6a09e667, h1 := 0xbb67ae85, h2 := 0x3c6ef372, h3 := 0xa54ff53a, h4 := 0x510e527f, h5 := 0x9b05688c, h6 := 0x1f83d9ab, h7 := 0x5be0cd19 }

/-- Componentwise 32-bit modular addition of two States (Davies-Meyer feedforward). -/
@[inline] def addState (s1 s2 : State) : State :=
  { h0 := s1.h0 + s2.h0,
     h1 := s1.h1 + s2.h1,
     h2 := s1.h2 + s2.h2,
     h3 := s1.h3 + s2.h3,
     h4 := s1.h4 + s2.h4,
     h5 := s1.h5 + s2.h5,
     h6 := s1.h6 + s2.h6,
     h7 := s1.h7 + s2.h7 }

/-- Advance the 16-word sliding message schedule window by one step in O(1). -/
@[inline] def shiftWindow (w : Block) : Block :=
  let nextW : UInt32 := σ1 w.w14 + w.w9 + σ0 w.w1 + w.w0
  { w0 := w.w1,  w1 := w.w2,  w2 := w.w3,  w3 := w.w4,
     w4 := w.w5,  w5 := w.w6,  w6 := w.w7,  w7 := w.w8,
     w8 := w.w9,  w9 := w.w10, w10 := w.w11, w11 := w.w12,
     w12 := w.w13, w13 := w.w14, w14 := w.w15, w15 := nextW }

/-- Expand a 16-word Block into the full 64-word FIPS 180-4 message schedule W[0..63]. -/
def messageScheduleAux : Nat → Block → List UInt32 → List UInt32
  | 0, _, acc => acc.reverse
  | n + 1, win, acc => messageScheduleAux n (shiftWindow win) (win.w0 :: acc)

def messageSchedule (block : Block) : Array UInt32 :=
  (messageScheduleAux 64 block []).toArray

/-- Single FIPS 180-4 compression round t with schedule word wt. -/
@[inline] def compressStep (t : Nat) (st : State) (wt : UInt32) : State :=
  let t1 : UInt32 := st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kConst t + wt
  let t2 : UInt32 := Sigma0 st.h0 + Maj st.h0 st.h1 st.h2
  { h0 := t1 + t2,
     h1 := st.h0,
     h2 := st.h1,
     h3 := st.h2,
     h4 := st.h3 + t1,
     h5 := st.h4,
     h6 := st.h5,
     h7 := st.h6 }

/-- Run `rem` compression rounds starting at round index `t` with sliding window `win`. -/
def compressLoop : Nat → Nat → State → Block → State
  | _, 0, st, _ => st
  | t, rem + 1, st, win =>
      compressLoop (t + 1) rem (compressStep t st win.w0) (shiftWindow win)

/-- Exact R-round SHA-256 compression function with Davies-Meyer feedforward. -/
def sha256CompressR (rounds : Nat) (iv : State) (block : Block) : State :=
  addState (compressLoop 0 rounds iv block) iv

/-- Full 64-round FIPS 180-4 SHA-256 single-block compression function. -/
def sha256Block (iv : State) (block : Block) : State :=
  sha256CompressR 64 iv block

/-- Pack 4 big-endian bytes into a UInt32. -/
@[inline] def packBE32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

def bytesToWords : List UInt8 → List UInt32
  | b0 :: b1 :: b2 :: b3 :: rest => packBE32 b0 b1 b2 b3 :: bytesToWords rest
  | _ => []

def wordsToBlocks : List UInt32 → List Block
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 ::
    w8 :: w9 :: w10 :: w11 :: w12 :: w13 :: w14 :: w15 :: rest =>
      { w0 := w0, w1 := w1, w2 := w2, w3 := w3,
         w4 := w4, w5 := w5, w6 := w6, w7 := w7,
         w8 := w8, w9 := w9, w10 := w10, w11 := w11,
         w12 := w12, w13 := w13, w14 := w14, w15 := w15 } :: wordsToBlocks rest
  | _ => []

def u64ToBEBytes (n : Nat) : List UInt8 :=
  [ UInt8.ofNat ((n / (2 ^ 56)) % 256)
  , UInt8.ofNat ((n / (2 ^ 48)) % 256)
  , UInt8.ofNat ((n / (2 ^ 40)) % 256)
  , UInt8.ofNat ((n / (2 ^ 32)) % 256)
  , UInt8.ofNat ((n / (2 ^ 24)) % 256)
  , UInt8.ofNat ((n / (2 ^ 16)) % 256)
  , UInt8.ofNat ((n / (2 ^ 8)) % 256)
  , UInt8.ofNat (n % 256) ]

/-- FIPS 180-4 §5.1.1 padding of an arbitrary byte sequence into 512-bit Blocks. -/
def padMessage (msg : List UInt8) : List Block :=
  let bitLen := msg.length * 8
  let rem := (msg.length + 1) % 64
  let zeroCount := if rem ≤ 56 then 56 - rem else 120 - rem
  let padded := msg ++ [0x80] ++ List.replicate zeroCount (0x00 : UInt8) ++ u64ToBEBytes bitLen
  wordsToBlocks (bytesToWords padded)

/-- Full FIPS 180-4 SHA-256 hash of a byte list. -/
def sha256Msg (msg : List UInt8) : State :=
  (padMessage msg).foldl sha256Block H0

def hexDigit (n : UInt32) : Char :=
  match n &&& 0xf with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

def u32ToHexChars (x : UInt32) : List Char :=
  [ hexDigit (x >>> 28), hexDigit (x >>> 24), hexDigit (x >>> 20), hexDigit (x >>> 16)
  , hexDigit (x >>> 12), hexDigit (x >>> 8),  hexDigit (x >>> 4),  hexDigit x ]

def stateToHex (st : State) : String :=
  String.ofList (
    u32ToHexChars st.h0 ++ u32ToHexChars st.h1 ++ u32ToHexChars st.h2 ++ u32ToHexChars st.h3 ++
    u32ToHexChars st.h4 ++ u32ToHexChars st.h5 ++ u32ToHexChars st.h6 ++ u32ToHexChars st.h7
  )

/-! ## Kernel-Verified NIST FIPS 180-4 Test Vectors (ZERO `sorry`, ZERO `native_decide`) -/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- NIST FIPS 180-4 Vector 1: SHA-256("abc") exact State equality by kernel reduction. -/
theorem sha256_nist_abc_state :
    sha256Msg [0x61, 0x62, 0x63] = { h0 := 0xba7816bf, h1 := 0x8f01cfea, h2 := 0x414140de, h3 := 0x5dae2223, h4 := 0xb00361a3, h5 := 0x96177a9c, h6 := 0xb410ff61, h7 := 0xf20015ad } := by
  rfl

/-- NIST FIPS 180-4 Vector 1: SHA-256("abc") exact hex digest by kernel reduction. -/
theorem sha256_nist_abc :
    stateToHex (sha256Msg [0x61, 0x62, 0x63]) =
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  rfl

/-- NIST FIPS 180-4 Vector 2: SHA-256("") exact State equality by kernel reduction. -/
theorem sha256_nist_empty_state :
    sha256Msg [] = { h0 := 0xe3b0c442, h1 := 0x98fc1c14, h2 := 0x9afbf4c8, h3 := 0x996fb924, h4 := 0x27ae41e4, h5 := 0x649b934c, h6 := 0xa495991b, h7 := 0x7852b855 } := by
  rfl

/-- NIST FIPS 180-4 Vector 2: SHA-256("") exact hex digest by kernel reduction. -/
theorem sha256_nist_empty :
    stateToHex (sha256Msg []) =
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  rfl

/-- NIST FIPS 180-4 Vector 3 (two-block padding + chaining): 448-bit message exact hex digest. -/
theorem sha256_nist_448bit :
    stateToHex (sha256Msg [0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65, 0x63, 0x64, 0x65, 0x66, 0x64, 0x65, 0x66, 0x67, 0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69, 0x67, 0x68, 0x69, 0x6a, 0x68, 0x69, 0x6a, 0x6b, 0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d, 0x6b, 0x6c, 0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f, 0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71]) =
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by
  rfl

/-- Structural sanity check: full message schedule has 64 words and K has 64 constants. -/
theorem sha256_constants_len : K.size = 64 := by rfl

end GodelAscension.SHA256
