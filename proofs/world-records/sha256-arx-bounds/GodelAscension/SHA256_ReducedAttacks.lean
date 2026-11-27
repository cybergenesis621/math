/-
  GodelAscension.SHA256_ReducedAttacks
  Pure Lean 4 Kernel-Verified Reduced-Round FIPS 180-4 SHA-256 Attacks:
    - Track 2A: Standard NIST IV (H0) Preimages of all-zeros digest (R = 16, 17, 18)
    - Track 2B: Standard NIST IV (H0) Full Collisions (R = 19, 20, 21)
    - Track 2B: Semi-Free-Start Collisions (R = 20, 21, 22, 23, 24)
    - Universal Davies-Meyer feedforward collision equivalence theorem
  Pure Lean 4 Init ONLY: ZERO Mathlib, ZERO sorry, ZERO native_decide, standard axioms only.
-/
import GodelAscension.SHA256_Kernel

namespace GodelAscension.SHA256.ReducedAttacks
open GodelAscension.SHA256

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- All-zero 256-bit nothing-up-my-sleeve preimage target state. -/
def zeroState : State := { h0 := 0, h1 := 0, h2 := 0, h3 := 0, h4 := 0, h5 := 0, h6 := 0, h7 := 0 }

private theorem u32_add_right_inj (a b c : UInt32) (h : a + c = b + c) : a = b := by
  have h1 : (a + c) + (0 - c) = (b + c) + (0 - c) := congrArg (fun z => z + (0 - c)) h
  have hc : ∀ x : UInt32, (x + c) + (0 - c) = x := by
    intro x
    rw [UInt32.add_assoc, UInt32.add_comm c (0 - c), UInt32.sub_add_cancel, UInt32.add_zero]
  rw [hc a, hc b] at h1
  exact h1

/-- Universal Davies-Meyer Feedforward Collision Equivalence Theorem:
    For ANY round count `rounds`, ANY shared `iv`, and ANY blocks `m1, m2`,
    a compression-function collision holds iff the pre-feedforward states collide. -/
theorem sha256_feedforward_collision_iff (rounds : Nat) (iv : State) (m1 m2 : Block) :
    sha256CompressR rounds iv m1 = sha256CompressR rounds iv m2 ↔
      compressLoop 0 rounds iv m1 = compressLoop 0 rounds iv m2 := by
  constructor
  · intro h
    simp only [sha256CompressR, addState] at h
    cases h1 : compressLoop 0 rounds iv m1 with | mk a1 b1 c1 d1 e1 f1 g1 h1' =>
    cases h2 : compressLoop 0 rounds iv m2 with | mk a2 b2 c2 d2 e2 f2 g2 h2' =>
    rw [h1, h2] at h
    simp only [State.mk.injEq] at h ⊢
    rcases h with ⟨e0, e1', e2', e3', e4', e5', e6', e7'⟩
    exact ⟨u32_add_right_inj _ _ _ e0, u32_add_right_inj _ _ _ e1',
           u32_add_right_inj _ _ _ e2', u32_add_right_inj _ _ _ e3',
           u32_add_right_inj _ _ _ e4', u32_add_right_inj _ _ _ e5',
           u32_add_right_inj _ _ _ e6', u32_add_right_inj _ _ _ e7'⟩
  · intro h
    simp only [sha256CompressR, h]

/-! ## Track 2A: Standard NIST IV (`H0`) Reduced-Round Preimages of `zeroState` -/

def preimageBlock_R16 : Block := { w0 := 0x03f777b3, w1 := 0xeec88896, w2 := 0x2ebcf339, w3 := 0x38b0c4f5, w4 := 0x99cddf33, w5 := 0xd839f21d, w6 := 0x484ee870, w7 := 0xead9bac4, w8 := 0xe797a6d4, w9 := 0x7725f416, w10 := 0x70be96ca, w11 := 0x5d9534fb, w12 := 0x6eede467, w13 := 0xa5271be1, w14 := 0x89ee1905, w15 := 0x15615eab }
theorem sha256_preimage_R16_std_iv : sha256CompressR 16 H0 preimageBlock_R16 = zeroState := by rfl

def preimageBlock_R17 : Block := { w0 := 0x10eb89a7, w1 := 0x5ed8671c, w2 := 0xcba9006d, w3 := 0x1a5826ff, w4 := 0x1017bd93, w5 := 0xa121f248, w6 := 0x504ee8d4, w7 := 0xdde5a8d0, w8 := 0x64f63e71, w9 := 0x182aaae4, w10 := 0xf3e8a0ce, w11 := 0xb15e91d8, w12 := 0x7196615f, w13 := 0x1c5840c2, w14 := 0x7d688ba7, w15 := 0x83cda148 }
theorem sha256_preimage_R17_std_iv : sha256CompressR 17 H0 preimageBlock_R17 = zeroState := by rfl

def preimageBlock_R18 : Block := { w0 := 0xfd7d405c, w1 := 0xc3c3fdc5, w2 := 0x2e4e5bcb, w3 := 0x8fc0da75, w4 := 0x9ff743bf, w5 := 0xb5eaf756, w6 := 0x0d52449e, w7 := 0x42a20f66, w8 := 0x2b627cb4, w9 := 0x9aa4334c, w10 := 0xa1cc2209, w11 := 0x65f19fcc, w12 := 0x6633ce9a, w13 := 0xdb186f04, w14 := 0x10ca3555, w15 := 0xccd12dcb }
theorem sha256_preimage_R18_std_iv : sha256CompressR 18 H0 preimageBlock_R18 = zeroState := by rfl

/-! ## Track 2B-1: Standard NIST IV (`H0`) Full Reduced-Round Collisions -/

def fullCollM1_R19 : Block := { w0 := 0xffffffff, w1 := 0xffffffff, w2 := 0xffffffff, w3 := 0x88fdbfff, w4 := 0x4fcd54fb, w5 := 0xea8429bd, w6 := 0x00000000, w7 := 0x00000000, w8 := 0x47352d17, w9 := 0x824206d7, w10 := 0x00000000, w11 := 0x00000000, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def fullCollM2_R19 : Block := { w0 := 0xffffffff, w1 := 0xffffffff, w2 := 0xffffffff, w3 := 0x76e81fb3, w4 := 0x56b889d2, w5 := 0x37f81787, w6 := 0x5215e4d0, w7 := 0x9057ab8d, w8 := 0x31a7ac2a, w9 := 0x824206d7, w10 := 0x00000000, w11 := 0x1215a04c, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def fullCollDigest_R19 : State := { h0 := 0x1a4e2314, h1 := 0x32bba843, h2 := 0x8f3a24a9, h3 := 0x6cd44cd1, h4 := 0x829ab88b, h5 := 0xd2794db5, h6 := 0xd6513532, h7 := 0x2ec4c41b }
theorem sha256_full_collision_R19_std_iv : fullCollM1_R19 ≠ fullCollM2_R19 ∧ sha256CompressR 19 H0 fullCollM1_R19 = sha256CompressR 19 H0 fullCollM2_R19 := by
  have h1 : sha256CompressR 19 H0 fullCollM1_R19 = fullCollDigest_R19 := rfl
  have h2 : sha256CompressR 19 H0 fullCollM2_R19 = fullCollDigest_R19 := rfl
  exact ⟨by decide, h1.trans h2.symm⟩

def fullCollM1_R20 : Block := { w0 := 0x097c977b, w1 := 0x12004830, w2 := 0x46b21754, w3 := 0x088dffff, w4 := 0x7692c736, w5 := 0xe74ef537, w6 := 0x00000000, w7 := 0x00000000, w8 := 0x90875b0e, w9 := 0x9985e3bb, w10 := 0x00000000, w11 := 0x00000000, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def fullCollM2_R20 : Block := { w0 := 0x097c977b, w1 := 0x12004830, w2 := 0x46b21754, w3 := 0x08920000, w4 := 0x43e5dc56, w5 := 0xc2b202b9, w6 := 0x5007fc5f, w7 := 0xeff4ff80, w8 := 0xbeb487ef, w9 := 0x9985e3bb, w10 := 0x00000000, w11 := 0xfffbffff, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def fullCollDigest_R20 : State := { h0 := 0x89806965, h1 := 0x6e1fd202, h2 := 0x3db4203e, h3 := 0x252c4147, h4 := 0x7f52245b, h5 := 0x54062a89, h6 := 0x48651465, h7 := 0x87babd95 }
theorem sha256_full_collision_R20_std_iv : fullCollM1_R20 ≠ fullCollM2_R20 ∧ sha256CompressR 20 H0 fullCollM1_R20 = sha256CompressR 20 H0 fullCollM2_R20 := by
  have h1 : sha256CompressR 20 H0 fullCollM1_R20 = fullCollDigest_R20 := rfl
  have h2 : sha256CompressR 20 H0 fullCollM2_R20 = fullCollDigest_R20 := rfl
  exact ⟨by decide, h1.trans h2.symm⟩

def fullCollM1_R21 : Block := { w0 := 0x16def1da, w1 := 0xdbc85292, w2 := 0xd8540123, w3 := 0x088dffff, w4 := 0x416bc281, w5 := 0x6274136b, w6 := 0x00000000, w7 := 0x00000000, w8 := 0x77fb471a, w9 := 0xdfd6c6eb, w10 := 0x00000000, w11 := 0x00000000, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def fullCollM2_R21 : Block := { w0 := 0x16def1da, w1 := 0xdbc85292, w2 := 0xd8540123, w3 := 0x08920000, w4 := 0x4098f267, w5 := 0x6137af1c, w6 := 0x0002eff9, w7 := 0x0ffaec1f, w8 := 0x45e25c3b, w9 := 0xdfd6c6eb, w10 := 0x00000000, w11 := 0xfffbffff, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def fullCollDigest_R21 : State := { h0 := 0xcc08aa24, h1 := 0xc21f49c1, h2 := 0x1255ba02, h3 := 0xe1060c5a, h4 := 0x91143931, h5 := 0xb760513f, h6 := 0x1447cfad, h7 := 0x1cfdb679 }
theorem sha256_full_collision_R21_std_iv : fullCollM1_R21 ≠ fullCollM2_R21 ∧ sha256CompressR 21 H0 fullCollM1_R21 = sha256CompressR 21 H0 fullCollM2_R21 := by
  have h1 : sha256CompressR 21 H0 fullCollM1_R21 = fullCollDigest_R21 := rfl
  have h2 : sha256CompressR 21 H0 fullCollM2_R21 = fullCollDigest_R21 := rfl
  exact ⟨by decide, h1.trans h2.symm⟩

/-! ## Track 2B-2: Semi-Free-Start (Shared Custom IV) Reduced-Round Collisions -/

def sfsIV_R20 : State := { h0 := 0xeaed0c4d, h1 := 0xeb138896, h2 := 0x8c14eea9, h3 := 0x2364c889, h4 := 0xef98c137, h5 := 0x1cf7e0d2, h6 := 0xea5639a7, h7 := 0xe4811b8e }
def sfsCollM1_R20 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x088dffff, w4 := 0xcaacd7c6, w5 := 0x69ce3bbb, w6 := 0x00000000, w7 := 0x00000000, w8 := 0xbf4dd3a6, w9 := 0x11a7a880, w10 := 0x00000000, w11 := 0x00000000, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollM2_R20 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x08920000, w4 := 0xffdbcca6, w5 := 0x7ea816fd, w6 := 0xfffc0045, w7 := 0xafebffe7, w8 := 0x6d5edfc7, w9 := 0x11a7a880, w10 := 0x00000000, w11 := 0xfffbffff, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollDigest_R20 : State := { h0 := 0x05859737, h1 := 0x101587e2, h2 := 0x669486b1, h3 := 0x364b71cd, h4 := 0xbeb04fb5, h5 := 0x0937fafe, h6 := 0x8184700c, h7 := 0xf6116814 }
theorem sha256_sfs_collision_R20 : sfsCollM1_R20 ≠ sfsCollM2_R20 ∧ sha256CompressR 20 sfsIV_R20 sfsCollM1_R20 = sha256CompressR 20 sfsIV_R20 sfsCollM2_R20 := by
  have h1 : sha256CompressR 20 sfsIV_R20 sfsCollM1_R20 = sfsCollDigest_R20 := rfl
  have h2 : sha256CompressR 20 sfsIV_R20 sfsCollM2_R20 = sfsCollDigest_R20 := rfl
  exact ⟨by decide, h1.trans h2.symm⟩

def sfsIV_R21 : State := { h0 := 0x76a75b0f, h1 := 0xf43bce74, h2 := 0x5c8a2745, h3 := 0x1c617023, h4 := 0xd4a452fa, h5 := 0xf87382af, h6 := 0x0ee3f39c, h7 := 0x2ac54871 }
def sfsCollM1_R21 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x088dffff, w4 := 0xee359228, w5 := 0xd33a0da3, w6 := 0x00000000, w7 := 0x00000000, w8 := 0xd39ea862, w9 := 0x9cef65e1, w10 := 0x00000000, w11 := 0x00000000, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollM2_R21 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x08920000, w4 := 0xdb428948, w5 := 0xe36d40de, w6 := 0x0007fc20, w7 := 0x3014041f, w8 := 0x9a911143, w9 := 0x9cef65e1, w10 := 0x00000000, w11 := 0xfffbffff, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollDigest_R21 : State := { h0 := 0x98f91307, h1 := 0x2a4c0a2f, h2 := 0xdf14437f, h3 := 0x812b82f4, h4 := 0x2e5a012f, h5 := 0xc953be75, h6 := 0x30fa2887, h7 := 0xc56ff531 }
theorem sha256_sfs_collision_R21 : sfsCollM1_R21 ≠ sfsCollM2_R21 ∧ sha256CompressR 21 sfsIV_R21 sfsCollM1_R21 = sha256CompressR 21 sfsIV_R21 sfsCollM2_R21 := by
  have h1 : sha256CompressR 21 sfsIV_R21 sfsCollM1_R21 = sfsCollDigest_R21 := rfl
  have h2 : sha256CompressR 21 sfsIV_R21 sfsCollM2_R21 = sfsCollDigest_R21 := rfl
  exact ⟨by decide, h1.trans h2.symm⟩

def sfsIV_R22 : State := { h0 := 0xb77cc068, h1 := 0xebf72634, h2 := 0xcb8910e9, h3 := 0x72f0aa8b, h4 := 0xc8126b5e, h5 := 0x99918210, h6 := 0xc10c7a14, h7 := 0xcfd8ac65 }
def sfsCollM1_R22 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x088dffff, w4 := 0x93fce328, w5 := 0x740167ba, w6 := 0xd3400547, w7 := 0x00000000, w8 := 0x4dbe84fc, w9 := 0x25196aa0, w10 := 0x00000000, w11 := 0x00000000, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollM2_R22 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x08920000, w4 := 0xa68bf848, w5 := 0x05bd292d, w6 := 0x63650127, w7 := 0xcfecfbdf, w8 := 0x17eb90dc, w9 := 0x25196aa0, w10 := 0x00000000, w11 := 0xfffbffff, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollDigest_R22 : State := { h0 := 0x01b15990, h1 := 0x79a72752, h2 := 0x49af2f71, h3 := 0x9380ebcf, h4 := 0x42550d49, h5 := 0xeabea975, h6 := 0xc15fd3f4, h7 := 0x59358760 }
theorem sha256_sfs_collision_R22 : sfsCollM1_R22 ≠ sfsCollM2_R22 ∧ sha256CompressR 22 sfsIV_R22 sfsCollM1_R22 = sha256CompressR 22 sfsIV_R22 sfsCollM2_R22 := by
  have h1 : sha256CompressR 22 sfsIV_R22 sfsCollM1_R22 = sfsCollDigest_R22 := rfl
  have h2 : sha256CompressR 22 sfsIV_R22 sfsCollM2_R22 = sfsCollDigest_R22 := rfl
  exact ⟨by decide, h1.trans h2.symm⟩

def sfsIV_R23 : State := { h0 := 0xbe6492d6, h1 := 0xa600a2de, h2 := 0x1699cf26, h3 := 0xc03645c5, h4 := 0xcf69699c, h5 := 0x3a6f43b6, h6 := 0x3ce9355e, h7 := 0x8f5ffff9 }
def sfsCollM1_R23 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x088dffff, w4 := 0xaf266c84, w5 := 0x4537f922, w6 := 0xe8119b04, w7 := 0x773af80b, w8 := 0x1d07e8f2, w9 := 0x35abfcde, w10 := 0x00000000, w11 := 0x00000000, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollM2_R23 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x08920000, w4 := 0xa8f55763, w5 := 0x848b0c35, w6 := 0xe84f9065, w7 := 0x6753ffab, w8 := 0x57b4b70a, w9 := 0x35abfcde, w10 := 0x00000000, w11 := 0xfffbffff, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollDigest_R23 : State := { h0 := 0x3f1c4a14, h1 := 0x5294ef41, h2 := 0xce488a91, h3 := 0xbece1b15, h4 := 0xd97c7c7e, h5 := 0xc0913019, h6 := 0xe60cc4b3, h7 := 0x9cc82300 }
theorem sha256_sfs_collision_R23 : sfsCollM1_R23 ≠ sfsCollM2_R23 ∧ sha256CompressR 23 sfsIV_R23 sfsCollM1_R23 = sha256CompressR 23 sfsIV_R23 sfsCollM2_R23 := by
  have h1 : sha256CompressR 23 sfsIV_R23 sfsCollM1_R23 = sfsCollDigest_R23 := rfl
  have h2 : sha256CompressR 23 sfsIV_R23 sfsCollM2_R23 = sfsCollDigest_R23 := rfl
  exact ⟨by decide, h1.trans h2.symm⟩

def sfsIV_R24 : State := { h0 := 0xc52359b6, h1 := 0x613cade6, h2 := 0x23b5a35d, h3 := 0x8b7ec987, h4 := 0xccecf235, h5 := 0x0502547b, h6 := 0xc63137a2, h7 := 0x96faf3bf }
def sfsCollM1_R24 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x088dffff, w4 := 0x83fa5f7c, w5 := 0x7c291c03, w6 := 0x426b5e46, w7 := 0x1a8690e6, w8 := 0x606dbc19, w9 := 0xe4264867, w10 := 0x00000000, w11 := 0x00000000, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollM2_R24 : Block := { w0 := 0x00000000, w1 := 0x00000000, w2 := 0x00000000, w3 := 0x08920000, w4 := 0x82096f9a, w5 := 0x847c3fa7, w6 := 0x82836141, w7 := 0x1a808885, w8 := 0x525ea4f9, w9 := 0xe4264867, w10 := 0x00000000, w11 := 0xfffbffff, w12 := 0x00000000, w13 := 0x00000000, w14 := 0x00000000, w15 := 0x00000000 }
def sfsCollDigest_R24 : State := { h0 := 0x52bba367, h1 := 0xe6669211, h2 := 0xc239ee41, h3 := 0xd436aef8, h4 := 0xbaeb5ae4, h5 := 0x11b0c68a, h6 := 0xfa8c03ef, h7 := 0x80d58a07 }
theorem sha256_sfs_collision_R24 : sfsCollM1_R24 ≠ sfsCollM2_R24 ∧ sha256CompressR 24 sfsIV_R24 sfsCollM1_R24 = sha256CompressR 24 sfsIV_R24 sfsCollM2_R24 := by
  have h1 : sha256CompressR 24 sfsIV_R24 sfsCollM1_R24 = sfsCollDigest_R24 := rfl
  have h2 : sha256CompressR 24 sfsIV_R24 sfsCollM2_R24 = sfsCollDigest_R24 := rfl
  exact ⟨by decide, h1.trans h2.symm⟩

end GodelAscension.SHA256.ReducedAttacks
