module

/-!
# Pure-Init Kernel Certificate Module for Erdős Problem #36 Lower Bound (`c = 19/50 = 0.38`)

Zero Mathlib imports. All 157 computational certificate checks (600-step rotation trig table
plus 13 exact integer dual boxes × 12 checks each) are verified purely by Lean's kernel via `rfl`.
-/

@[expose] public section

namespace Erdos36

def G_val : Nat := 150
def SC_val : Nat := 1000000000
def DC_val : Nat := 100000
def CHUNK_val : Nat := 100
def MASK32 : Nat := 0xFFFFFFFF

def cosPacked : Nat := 0x7734bdd177323b4b772e0c807728318e7720aa9f771777e8770c99ad7700103b76f1dbed76e1fd2776d0745e76bd420d76a866c07691e30d7679b795765fe50576446c1876274d9376088a4775e8231175c618da75a26c97757d1f48755631f9752da5c275037bc774d7b53674aa534a747b5749744ac2847418965a73e4d43273af7d81737893c57340188a73060d6672ca73f9728d4df0724e9d02720e62f271cca18d71895aac7144903370fe441070b6783c706d2ebb7022699c6fd62af86f8874f36f3949bc6ee8ab8b6e969ca46e431f556dee35f66d97e2e86d4028996ce7097e6c8c88196c30a6f46bd368a26b74cfc36b14defe6ab399046a51009169ed18696987e35b6921643d68b99df06850935e67e64779677abd3f670df7b3669ff9e46630c6e865c061dd654ecded64dc0e466468262263f318c2637ce96e63059b79628d323c6213b11861991b76611d74c760a0c0846023022e5fa43d4b5f24756b5ea3ae245e21eb145d9f2fe05d1b80325c96dfbd5c11523b5b8adb6b5b037f135a7b410159f2250859682f0058dd62ca5851c44a57c5576d5738202356aa2264561b622b558be37b54fbaa5c546abad853d919035346c8f352b3cec252202e93518bec8950f70cce5061938f4fcb85004f34e5574e9db8cd4e0603a24d6dca184cd510754c3bdb024ba22e0d4b080de54a6d7edf49d2855249372596489b640947ff450b4762ccfc46c600434628e344458b7a6b44edca21444fd6d543b1a4f4431338f24274973e41d5c44f4136c49940979c933ff850b53f58e5783eb95f543e19c2c63d7a14473cda58543c3a93683b9aca003afb00983a5b3bac39bb7fb9391bd13a387c34ac37dcae88373d434b369df76d35fecf67355fcfb134c0fcc234225b0e3383ef0c32e5bd2b3247c9df31aa1995310cb0bc306f93bd2fd2c7042f364ef52e9a2ff72dfe6e6a2d630eae2cc815212c2d861b2b9365f32af9b8fe2a60838b29c7c9e8292f905e2897db332800aea9276a0f0026d40071263e873225a9a7772515656d2481c53e23eecb0d235c7afd22cad9282239e9a421a9b085211a31d5208b719c1ffd73dd1f703c931ee3cfb61e5831361dcd65001d436ef81cba52ff1c3214ed1baab8951b2441c51a9eb4431a1a13ce199664201913a8ec1891e5dc18111e95179156b5171291d21694d37c16181f39159c788a1521e2e814a861c4142ff88713b8aa9213427b3e12cd6dde125985ba11e6c613117532231104cd1810959a1c10279c4d0fbad6c10f4f4c870ee500a20e7bf6100e142fc30dadb0a50d487b970ce4936f0c81fafc0c20b5020bc0c43d0b622b5e0b04ed0c0aa90be70a4e8a8209f56b67099db11809475e0a08f274ab089ef75c084ce87507fc4a4407ad1f0d075f690807132a6406c86545067f1bc406374ff005f103cd05ac39540568f2730527310e04e6f6fe04a84610046b2007042f869a03f57b7603bd003b0386167f0350bfce031cfda602ead17c02ba3cb7028b40b6025ddeca023218390207ee3e01df620701b874b801932769016f7b26014d70ef012d09b9010e466d00f127e800d5aefb00bbdc6b00a3b0f3008d2d40007851f300651fa2005396d90043b813003583c50028fa53001e1c180014e961000d627200078780000358b50000d62f000000000000d62f000358b500078780000d62720014e961001e1c180028fa53003583c50043b813005396d900651fa2007851f3008d2d4000a3b0f300bbdc6b00d5aefb00f127e8010e466d012d09b9014d70ef016f7b260193276901b874b801df62070207ee3e02321839025ddeca028b40b602ba3cb702ead17c031cfda60350bfce0386167f03bd003b03f57b76042f869a046b200704a8461004e6f6fe0527310e0568f27305ac395405f103cd06374ff0067f1bc406c8654507132a64075f690807ad1f0d07fc4a44084ce875089ef75c08f274ab09475e0a099db11809f56b670a4e8a820aa90be70b04ed0c0b622b5e0bc0c43d0c20b5020c81fafc0ce4936f0d487b970dadb0a50e142fc30e7bf6100ee500a20f4f4c870fbad6c110279c4d10959a1c1104cd181175322311e6c613125985ba12cd6dde13427b3e13b8aa92142ff88714a861c41521e2e8159c788a16181f391694d37c171291d2179156b518111e951891e5dc1913a8ec199664201a1a13ce1a9eb4431b2441c51baab8951c3214ed1cba52ff1d436ef81dcd65001e5831361ee3cfb61f703c931ffd73dd208b719c211a31d521a9b0852239e9a422cad928235c7afd23eecb0d2481c53e2515656d25a9a777263e873226d40071276a0f002800aea92897db33292f905e29c7c9e82a60838b2af9b8fe2b9365f32c2d861b2cc815212d630eae2dfe6e6a2e9a2ff72f364ef52fd2c704306f93bd310cb0bc31aa19953247c9df32e5bd2b3383ef0c34225b0e34c0fcc2355fcfb135fecf67369df76d373d434b37dcae88387c34ac391bd13a39bb7fb93a5b3bac3afb00983b9aca003c3a93683cda58543d7a14473e19c2c63eb95f543f58e5783ff850b540979c934136c49941d5c44f4274973e431338f243b1a4f4444fd6d544edca21458b7a6b4628e34446c600434762ccfc47ff450b489b64094937259649d285524a6d7edf4b080de54ba22e0d4c3bdb024cd510754d6dca184e0603a24e9db8cd4f34e5574fcb85005061938f50f70cce518bec8952202e9352b3cec25346c8f353d91903546abad854fbaa5c558be37b561b622b56aa22645738202357c5576d5851c44a58dd62ca59682f0059f225085a7b41015b037f135b8adb6b5c11523b5c96dfbd5d1b80325d9f2fe05e21eb145ea3ae245f24756b5fa43d4b6023022e60a0c084611d74c761991b766213b118628d323c63059b79637ce96e63f318c26468262264dc0e46654ecded65c061dd6630c6e8669ff9e4670df7b3677abd3f67e647796850935e68b99df06921643d6987e35b69ed18696a5100916ab399046b14defe6b74cfc36bd368a26c30a6f46c8c88196ce7097e6d4028996d97e2e86dee35f66e431f556e969ca46ee8ab8b6f3949bc6f8874f36fd62af87022699c706d2ebb70b6783c70fe44107144903371895aac71cca18d720e62f2724e9d02728d4df072ca73f973060d667340188a737893c573af7d8173e4d4327418965a744ac284747b574974aa534a74d7b53675037bc7752da5c2755631f9757d1f4875a26c9775c618da75e8231176088a4776274d9376446c18765fe5057679b7957691e30d76a866c076bd420d76d0745e76e1fd2776f1dbed7700103b770c99ad771777e87720aa9f7728318e772e0c8077323b4b7734bdd177359400
def sinPacked : Nat := 0x3afb00983a5b3bac39bb7fb9391bd13a387c34ac37dcae88373d434b369df76d35fecf67355fcfb134c0fcc234225b0e3383ef0c32e5bd2b3247c9df31aa1995310cb0bc306f93bd2fd2c7042f364ef52e9a2ff72dfe6e6a2d630eae2cc815212c2d861b2b9365f32af9b8fe2a60838b29c7c9e8292f905e2897db332800aea9276a0f0026d40071263e873225a9a7772515656d2481c53e23eecb0d235c7afd22cad9282239e9a421a9b085211a31d5208b719c1ffd73dd1f703c931ee3cfb61e5831361dcd65001d436ef81cba52ff1c3214ed1baab8951b2441c51a9eb4431a1a13ce199664201913a8ec1891e5dc18111e95179156b5171291d21694d37c16181f39159c788a1521e2e814a861c4142ff88713b8aa9213427b3e12cd6dde125985ba11e6c613117532231104cd1810959a1c10279c4d0fbad6c10f4f4c870ee500a20e7bf6100e142fc30dadb0a50d487b970ce4936f0c81fafc0c20b5020bc0c43d0b622b5e0b04ed0c0aa90be70a4e8a8209f56b67099db11809475e0a08f274ab089ef75c084ce87507fc4a4407ad1f0d075f690807132a6406c86545067f1bc406374ff005f103cd05ac39540568f2730527310e04e6f6fe04a84610046b2007042f869a03f57b7603bd003b0386167f0350bfce031cfda602ead17c02ba3cb7028b40b6025ddeca023218390207ee3e01df620701b874b801932769016f7b26014d70ef012d09b9010e466d00f127e800d5aefb00bbdc6b00a3b0f3008d2d40007851f300651fa2005396d90043b813003583c50028fa53001e1c180014e961000d627200078780000358b50000d62f000000000000d62f000358b500078780000d62720014e961001e1c180028fa53003583c50043b813005396d900651fa2007851f3008d2d4000a3b0f300bbdc6b00d5aefb00f127e8010e466d012d09b9014d70ef016f7b260193276901b874b801df62070207ee3e02321839025ddeca028b40b602ba3cb702ead17c031cfda60350bfce0386167f03bd003b03f57b76042f869a046b200704a8461004e6f6fe0527310e0568f27305ac395405f103cd06374ff0067f1bc406c8654507132a64075f690807ad1f0d07fc4a44084ce875089ef75c08f274ab09475e0a099db11809f56b670a4e8a820aa90be70b04ed0c0b622b5e0bc0c43d0c20b5020c81fafc0ce4936f0d487b970dadb0a50e142fc30e7bf6100ee500a20f4f4c870fbad6c110279c4d10959a1c1104cd181175322311e6c613125985ba12cd6dde13427b3e13b8aa92142ff88714a861c41521e2e8159c788a16181f391694d37c171291d2179156b518111e951891e5dc1913a8ec199664201a1a13ce1a9eb4431b2441c51baab8951c3214ed1cba52ff1d436ef81dcd65001e5831361ee3cfb61f703c931ffd73dd208b719c211a31d521a9b0852239e9a422cad928235c7afd23eecb0d2481c53e2515656d25a9a777263e873226d40071276a0f002800aea92897db33292f905e29c7c9e82a60838b2af9b8fe2b9365f32c2d861b2cc815212d630eae2dfe6e6a2e9a2ff72f364ef52fd2c704306f93bd310cb0bc31aa19953247c9df32e5bd2b3383ef0c34225b0e34c0fcc2355fcfb135fecf67369df76d373d434b37dcae88387c34ac391bd13a39bb7fb93a5b3bac3afb00983b9aca003c3a93683cda58543d7a14473e19c2c63eb95f543f58e5783ff850b540979c934136c49941d5c44f4274973e431338f243b1a4f4444fd6d544edca21458b7a6b4628e34446c600434762ccfc47ff450b489b64094937259649d285524a6d7edf4b080de54ba22e0d4c3bdb024cd510754d6dca184e0603a24e9db8cd4f34e5574fcb85005061938f50f70cce518bec8952202e9352b3cec25346c8f353d91903546abad854fbaa5c558be37b561b622b56aa22645738202357c5576d5851c44a58dd62ca59682f0059f225085a7b41015b037f135b8adb6b5c11523b5c96dfbd5d1b80325d9f2fe05e21eb145ea3ae245f24756b5fa43d4b6023022e60a0c084611d74c761991b766213b118628d323c63059b79637ce96e63f318c26468262264dc0e46654ecded65c061dd6630c6e8669ff9e4670df7b3677abd3f67e647796850935e68b99df06921643d6987e35b69ed18696a5100916ab399046b14defe6b74cfc36bd368a26c30a6f46c8c88196ce7097e6d4028996d97e2e86dee35f66e431f556e969ca46ee8ab8b6f3949bc6f8874f36fd62af87022699c706d2ebb70b6783c70fe44107144903371895aac71cca18d720e62f2724e9d02728d4df072ca73f973060d667340188a737893c573af7d8173e4d4327418965a744ac284747b574974aa534a74d7b53675037bc7752da5c2755631f9757d1f4875a26c9775c618da75e8231176088a4776274d9376446c18765fe5057679b7957691e30d76a866c076bd420d76d0745e76e1fd2776f1dbed7700103b770c99ad771777e87720aa9f7728318e772e0c8077323b4b7734bdd1773594007734bdd177323b4b772e0c807728318e7720aa9f771777e8770c99ad7700103b76f1dbed76e1fd2776d0745e76bd420d76a866c07691e30d7679b795765fe50576446c1876274d9376088a4775e8231175c618da75a26c97757d1f48755631f9752da5c275037bc774d7b53674aa534a747b5749744ac2847418965a73e4d43273af7d81737893c57340188a73060d6672ca73f9728d4df0724e9d02720e62f271cca18d71895aac7144903370fe441070b6783c706d2ebb7022699c6fd62af86f8874f36f3949bc6ee8ab8b6e969ca46e431f556dee35f66d97e2e86d4028996ce7097e6c8c88196c30a6f46bd368a26b74cfc36b14defe6ab399046a51009169ed18696987e35b6921643d68b99df06850935e67e64779677abd3f670df7b3669ff9e46630c6e865c061dd654ecded64dc0e466468262263f318c2637ce96e63059b79628d323c6213b11861991b76611d74c760a0c0846023022e5fa43d4b5f24756b5ea3ae245e21eb145d9f2fe05d1b80325c96dfbd5c11523b5b8adb6b5b037f135a7b410159f2250859682f0058dd62ca5851c44a57c5576d5738202356aa2264561b622b558be37b54fbaa5c546abad853d919035346c8f352b3cec252202e93518bec8950f70cce5061938f4fcb85004f34e5574e9db8cd4e0603a24d6dca184cd510754c3bdb024ba22e0d4b080de54a6d7edf49d2855249372596489b640947ff450b4762ccfc46c600434628e344458b7a6b44edca21444fd6d543b1a4f4431338f24274973e41d5c44f4136c49940979c933ff850b53f58e5783eb95f543e19c2c63d7a14473cda58543c3a93683b9aca00

def cosU (idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight cosPacked (32 * (idx % (4 * G_val)))) MASK32

def sinU (idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight sinPacked (32 * (idx % (4 * G_val)))) MASK32

def absDiff (a b : Nat) : Nat := (a - b) + (b - a)

def checkTrigStep (k : Nat) : Bool :=
  let u := cosU k; let v := sinU k
  let u1 := cosU 1; let v1 := sinU 1
  let un := cosU (k + 1); let vn := sinU (k + 1)
  let cP := u * u1 + SC_val * (v + v1)
  let cN := v * v1 + SC_val * (u + u1)
  let sP := v * u1 + u * v1 + 2 * SC_val * SC_val
  let sN := SC_val * (u + v + u1 + v1)
  let ec := absDiff (un * SC_val + cN) (cP + SC_val * SC_val)
  let es := absDiff (vn * SC_val + sN) (sP + SC_val * SC_val)
  Nat.ble u (2 * SC_val) && Nat.ble v (2 * SC_val) &&
  Nat.ble ec 2000000000 && Nat.ble es 2000000000

def checkTrigLoop : Nat → Bool
  | 0 => Nat.beq (cosU 0) (2 * SC_val) && Nat.beq (sinU 0) SC_val
  | k + 1 => checkTrigStep k && checkTrigLoop k

def ihatPList : List Nat := [127324, 0, 0, 0, 25465, 0, 0, 0, 14147, 0, 0, 0]
def ihatNList : List Nat := [0, 0, 42441, 0, 0, 0, 18189, 0, 0, 0, 11575, 0]

structure BoxCert where
  p1 : Nat
  p2 : Nat
  q1p : Nat
  q1n : Nat
  q2p : Nat
  q2n : Nat
  z1 : Nat
  z2 : Nat
  a0p : Nat
  a0n : Nat
  a1p : Nat
  a1n : Nat
  a2p : Nat
  a2n : Nat
  l0p : Nat
  l0n : Nat
  b2p : Nat
  mp1 : Nat
  mp2 : Nat
  mq1 : Nat
  mq2 : Nat
  mz1 : Nat
  mz2 : Nat
  bn : List Nat
  gp : List Nat
  gn : List Nat
  z0p : Nat
  z0n : Nat
  c0p : List Nat
  c0n : List Nat
  s0p : List Nat
  s0n : List Nat
  eq_i : Nat
  ep_i : Nat
  qChunks : List Nat
  pChunks : List Nat

def betaPN (B : BoxCert) (k : Nat) : Nat × Nat :=
  match Nat.beq k 1 with
  | true => (B.b2p, B.bn.getD 1 0)
  | false => (0, B.bn.getD k 0)

def uPN (B : BoxCert) (k : Nat) : Nat × Nat :=
  match Nat.beq k 1 with
  | true =>
    let p := 4 * B.c0p.getD 1 0 * B.bn.getD 1 0 + B.mp2 * DC_val
    let n := 2 * (B.p1 + B.p2) * B.b2p + 4 * B.c0n.getD 1 0 * B.bn.getD 1 0 + B.mp1 * DC_val
    (p, n)
  | false =>
    let bnk := B.bn.getD k 0
    let p := (ihatNList.getD k 0 + 4 * B.c0p.getD k 0) * bnk
    let n := (ihatPList.getD k 0 + 4 * B.c0n.getD k 0) * bnk
    (p, n)

def vPN (B : BoxCert) (k : Nat) : Nat × Nat :=
  match Nat.beq k 1 with
  | true =>
    let p := 2 * (B.q1n + B.q2n) * B.b2p + 4 * B.s0p.getD 1 0 * B.bn.getD 1 0 + B.mq2 * DC_val
    let n := 2 * (B.q1p + B.q2p) * B.b2p + 4 * B.s0n.getD 1 0 * B.bn.getD 1 0 + B.mq1 * DC_val
    (p, n)
  | false =>
    let bnk := B.bn.getD k 0
    let ihp := ihatPList.getD k 0
    let ihn := ihatNList.getD k 0
    let gpk := B.gp.getD k 0
    let gnk := B.gn.getD k 0
    let p := ihp * gnk + ihn * gpk + 4 * B.s0p.getD k 0 * bnk
    let n := ihp * gpk + ihn * gnk + 4 * B.s0n.getD k 0 * bnk
    (p, n)

def lamzPN (B : BoxCert) : Nat × Nat :=
  let p := 2 * B.a1n * DC_val + 4 * B.a2p * B.z0p + B.mz2 * DC_val
  let n := 2 * B.a1p * DC_val + 4 * B.a2p * B.z0n + 2 * B.a2n * (B.z1 + B.z2) + B.mz1 * DC_val
  (p, n)

def trigDot (jOff m : Nat) : List Nat → List Nat → List Nat → List Nat → Nat → Nat → Nat × Nat
  | bp :: bps, bn :: bns, gp :: gps, gn :: gns, pA, nA =>
    let idx := m * jOff
    let c := cosU idx
    let s := sinU idx
    trigDot jOff (m + 1) bps bns gps gns
      (pA + bp * c + bn * SC_val + gp * s + gn * SC_val)
      (nA + bn * c + bp * SC_val + gn * s + gp * SC_val)
  | _, _, _, _, pA, nA => (pA, nA)

def jqNode (a0p a0n a1p a1n a2p a2n eq_i : Nat)
    (bps bns gps gns : List Nat) (j : Nat) : Nat :=
  let dxp := j - 2 * G_val
  let dxn := 2 * G_val - j
  let dx := dxp + dxn
  let dx2 := dx * dx
  let G2 := G_val * G_val
  let S2 := 2 * SC_val
  let pPoly := (a0p * G2 + a1p * dxp * G_val + a1n * dxn * G_val + a2p * dx2) * S2
  let nPoly := (a0n * G2 + a1p * dxn * G_val + a1n * dxp * G_val + a2n * dx2) * S2
  let pn := trigDot (j + 2 * G_val) 1 bps bns gps gns 0 0
  let pTot := pPoly + pn.1 * G2 + eq_i
  let nTot := nPoly + pn.2 * G2
  let w := match Nat.beq j 0 with | true => 1 | false => match Nat.beq j (4 * G_val) with | true => 1 | false => 2
  w * (pTot - nTot)

def jqLoop (a0p a0n a1p a1n a2p a2n eq_i : Nat)
    (bps bns gps gns : List Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, j, acc =>
    jqLoop a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns n (j + 1)
      (acc + jqNode a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns j)

def jpNode (l0p l0n lzp lzn ep_i : Nat)
    (ups uns vps vns : List Nat) (j : Nat) : Nat :=
  let dup := j - G_val
  let dun := G_val - j
  let S2 := 2 * SC_val
  let pLin := (l0p * DC_val * G_val + lzp * dun + lzn * dup) * S2
  let nLin := (l0n * DC_val * G_val + lzp * dup + lzn * dun) * S2
  let pn := trigDot (j + 3 * G_val) 1 ups uns vps vns 0 0
  let pTot := pLin + pn.2 * G_val + ep_i
  let nTot := nLin + pn.1 * G_val
  let w := match Nat.beq j 0 with | true => 1 | false => match Nat.beq j (2 * G_val) with | true => 1 | false => 2
  w * (pTot - nTot)

def jpLoop (l0p l0n lzp lzn ep_i : Nat)
    (ups uns vps vns : List Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, j, acc =>
    jpLoop l0p l0n lzp lzn ep_i ups uns vps vns n (j + 1)
      (acc + jpNode l0p l0n lzp lzn ep_i ups uns vps vns j)

def listOf12 (f : Nat → Nat) : List Nat :=
  [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11]

def sum12Nat (f : Nat → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11

def kNum3PN (B : BoxCert) : Nat × Nat :=
  let DC2 := DC_val * DC_val
  let z0sq := (B.z0p + B.z0n) * (B.z0p + B.z0n)
  let q12p := B.q1p * B.q2p + B.q1n * B.q2n
  let q12n := B.q1p * B.q2n + B.q1n * B.q2p
  let quadSum := sum12Nat (fun k =>
    let ck := B.c0p.getD k 0 + B.c0n.getD k 0
    let sk := B.s0p.getD k 0 + B.s0n.getD k 0
    2 * B.bn.getD k 0 * (ck * ck + sk * sk))
  let pos :=
    3 * (B.a0p + B.l0p) * DC2 + 2 * B.a2p * DC2 +
    3 * (2 * B.a2n * B.z1 * B.z2 + B.mz1 * B.z1 * DC_val +
         2 * B.b2p * (B.p1 * B.p2 + q12p) +
         (B.mp1 * B.p1 + B.mq1 * B.q1p + B.mq2 * B.q2n) * DC_val)
  let neg :=
    3 * (B.a0n + B.l0n) * DC2 + 2 * B.a2n * DC2 +
    3 * (2 * B.a2p * z0sq + B.mz2 * B.z2 * DC_val +
         2 * B.b2p * q12n +
         (B.mp2 * B.p2 + B.mq1 * B.q1n + B.mq2 * B.q2p) * DC_val +
         quadSum)
  (pos, neg)

def checkBoxHead (B : BoxCert) : Bool :=
  let sumQ1 := sum12Nat (fun k => absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0)
  let sumQ2 := sum12Nat (fun k => (k + 1) * (k + 1) * (absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0))
  let sumP1 := sum12Nat (fun k => absDiff (uPN B k).1 (uPN B k).2 + absDiff (vPN B k).1 (vPN B k).2)
  let sumP2 := sum12Nat (fun k => (k + 1) * (k + 1) * (absDiff (uPN B k).1 (uPN B k).2 + absDiff (vPN B k).1 (vPN B k).2))
  let sumIodd := sum12Nat (fun k => match Nat.beq (k % 2) 0 with
    | true => absDiff (betaPN B k).1 (betaPN B k).2 + B.gp.getD k 0 + B.gn.getD k 0
    | false => 0)
  let okEQ := Nat.ble (500000000 * (B.a2p + B.a2n) + 308425250 * sumQ2 + 225000000 * sumQ1) B.eq_i
  let okEP := Nat.ble (6168505 * sumP2 + 4500000 * sumP1) (3 * B.ep_i)
  let jq := B.qChunks.sum
  let jp := B.pChunks.sum
  let okJQ := Nat.blt 0 jq
  let kpn := kNum3PN B
  let cK := 4 * G_val * G_val * G_val * SC_val
  let lhsPos := 10 * kpn.1 * cK
  let rhsTot := (10 * kpn.2 + 9 * sumIodd * DC_val) * cK +
                jp * (30 * G_val * DC_val) +
                38005 * jq * (30 * DC_val)
  okEQ && okEP && okJQ && Nat.ble rhsTot lhsPos

def checkOneQChunk (B : BoxCert) (c : Nat) : Bool :=
  let j := c * CHUNK_val
  let rem := (4 * G_val + 1) - j
  let len := match Nat.ble CHUNK_val rem with | true => CHUNK_val | false => rem
  Nat.beq
    (jqLoop B.a0p B.a0n B.a1p B.a1n B.a2p B.a2n B.eq_i
      (listOf12 (fun k => (betaPN B k).1))
      (listOf12 (fun k => (betaPN B k).2))
      (listOf12 (fun k => B.gp.getD k 0))
      (listOf12 (fun k => B.gn.getD k 0))
      len j 0)
    (B.qChunks.getD c 0)

def checkOnePChunk (B : BoxCert) (c : Nat) : Bool :=
  let lz := lamzPN B
  let j := c * CHUNK_val
  let rem := (2 * G_val + 1) - j
  let len := match Nat.ble CHUNK_val rem with | true => CHUNK_val | false => rem
  Nat.beq
    (jpLoop B.l0p B.l0n lz.1 lz.2 B.ep_i
      (listOf12 (fun k => (uPN B k).1))
      (listOf12 (fun k => (uPN B k).2))
      (listOf12 (fun k => (vPN B k).1))
      (listOf12 (fun k => (vPN B k).2))
      len j 0)
    (B.pChunks.getD c 0)

structure BoxVerified (B : BoxCert) : Prop where
  head_ok : checkBoxHead B = true
  qlen : B.qChunks.length = 7
  plen : B.pChunks.length = 4
  qchunk_ok : ∀ c < 7, checkOneQChunk B c = true
  pchunk_ok : ∀ c < 4, checkOnePChunk B c = true

def box0 : BoxCert :=
  ⟨0, 50000, 0, 50000, 50000, 0, 4000, 100000,
   54526, 0, 0, 21311, 0, 25754, 0, 2, 0,
   0, 0, 0, 0, 0, 0,
   [0, 0, 32705, 38963, 0, 9798, 0, 10566, 0, 2954, 0, 1167], [0, 0, 0, 0, 10981, 0, 0, 2405, 1561, 2297, 0, 928], [15062, 98749, 22598, 4764, 0, 1102, 2490, 0, 0, 0, 355, 0], 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 10610, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 3333, 3129, 0, 2943, 0, 681, 0, 1044, 0, 132], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   1373630792268000, 73503731032151644, [22899238359008000, 365254272169211394000, 973003796085847285000, 11235054312957181000, 372278621610544000, 114791782683778000, 0], [0, 3222504616386539792, 11177220016821637300, 128426381032151644]⟩

def box1 : BoxCert :=
  ⟨0, 50000, 0, 50000, 0, 5000, 0, 4000,
   62515, 0, 0, 71828, 0, 37740, 0, 9, 5,
   0, 0, 0, 55610, 44615, 0,
   [0, 0, 0, 60311, 0, 29174, 0, 17713, 2934, 3993, 0, 75], [160118, 0, 0, 0, 0, 4798, 12741, 17280, 0, 5034, 0, 3386], [0, 111976, 19945, 72158, 20347, 0, 0, 0, 578, 0, 596, 0], 0, 0, [0, 0, 0, 1, 0, 0, 0, 1, 3535, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 3333, 0, 0, 5000], [0, 0, 0, 1884, 0, 3021, 0, 1892, 0, 0, 0, 0],
   2997176679737750, 264881841409697235, [164517939949785750, 22139418658815032000, 957405572342534920000, 165063804246404227000, 205138057247927165500, 129122942957095000, 0], [10273830470863065055, 8728435372197641170, 25760736492385966500, 0]⟩

def box2 : BoxCert :=
  ⟨0, 50000, 5000, 0, 50000, 0, 0, 4000,
   61017, 0, 33344, 0, 0, 35371, 0, 68, 435,
   0, 0, 32318, 0, 0, 0,
   [0, 0, 3526, 57176, 0, 32537, 0, 19657, 0, 6546, 0, 1615], [0, 6424, 0, 40213, 30701, 14454, 5367, 0, 0, 0, 0, 0], [112870, 0, 9900, 0, 0, 0, 0, 7396, 3147, 8513, 2528, 2516], 0, 0, [0, 0, 0, 0, 0, 57, 0, 0, 0, 75, 0, 0], [0, 0, 6667, 130, 0, 0, 0, 43, 0, 0, 0, 155], [0, 0, 6667, 5000, 0, 1667, 0, 0, 0, 811, 0, 1725], [0, 0, 0, 0, 0, 0, 0, 1667, 0, 0, 0, 0],
   2855552812699750, 240825530890847839, [186793202683386500, 245345167688134898000, 639837044043824221000, 464441709308273120000, 193989630012871000, 35741412372275500, 0], [19321102413971615610, 17780670786345661716, 9109042118072425922, 0]⟩

def box3 : BoxCert :=
  ⟨0, 14000, 0, 5000, 5000, 0, 0, 4000,
   59971, 0, 672, 0, 0, 26425, 0, 70, 68107,
   0, 18745, 0, 0, 0, 0,
   [0, 0, 0, 11074, 23198, 12214, 6226, 0, 189, 63, 534, 113], [0, 0, 0, 400, 937, 1183, 41, 0, 0, 420, 314, 217], [4592, 2885, 2711, 0, 0, 0, 0, 23, 39, 0, 0, 0], 0, 0, [0, 0, 0, 1667, 5208, 1514, 0, 0, 3333, 3333, 0, 0], [0, 0, 0, 0, 0, 0, 5466, 0, 0, 0, 2167, 3333], [0, 0, 0, 1667, 39, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1667, 1667, 0],
   693751370840250, 25770890508922582, [8960683546386000, 23012705808346724500, 677464008632655620000, 634519183940218350000, 14992443163472002000, 4505198754616500, 0], [4046218006280308256, 5342105448731510872, 2513113321695149992, 0]⟩

def box4 : BoxCert :=
  ⟨23000, 50000, 0, 5000, 5000, 0, 0, 4000,
   51780, 0, 0, 796, 0, 23047, 0, 4606, 0,
   38321, 0, 0, 0, 0, 0,
   [0, 11718, 49399, 40452, 0, 0, 0, 6270, 1283, 0, 0, 3], [0, 0, 0, 463, 59, 0, 41, 453, 0, 0, 0, 104], [279, 2683, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0], 0, 0, [0, 23333, 3333, 0, 0, 0, 0, 3227, 0, 0, 0, 1667], [0, 0, 0, 6027, 0, 0, 0, 0, 5000, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   565027412804000, 133759992735934649, [40661976254671000, 229896728896678240000, 463874525928349474000, 435555716296479556000, 220588431730511066000, 37279364447300000, 0], [66842096975640494342, 32422147319132015224, 61977307950562697636, 0]⟩

def box5 : BoxCert :=
  ⟨14000, 18500, 0, 1700, 1700, 0, 0, 4000,
   56584, 0, 0, 1167, 0, 24458, 0, 2855, 35098,
   0, 5125, 0, 0, 0, 0,
   [0, 0, 36638, 47870, 37363, 15241, 562, 0, 2202, 4685, 2720, 1242], [445, 0, 0, 466, 2017, 334, 0, 0, 0, 0, 106, 0], [0, 4210, 0, 0, 0, 0, 0, 593, 0, 0, 0, 35], 0, 0, [0, 0, 1667, 0, 3216, 5000, 1667, 0, 0, 0, 1015, 0], [0, 0, 0, 2151, 0, 0, 0, 0, 3333, 0, 0, 3815], [0, 0, 0, 33, 317, 0, 216, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 109, 0],
   1302717610970250, 143864301897186974, [8296535916760000, 62431506589634145000, 634333307273672344500, 599827343727035329500, 53412046434820816000, 8706604485699000, 0], [22865828654393828728, 10647702578616290576, 22951009559941930132, 0]⟩

def box6 : BoxCert :=
  ⟨18500, 20800, 0, 600, 600, 0, 0, 2000,
   54917, 0, 0, 351, 0, 22819, 0, 3503, 27470,
   0, 0, 0, 0, 0, 0,
   [0, 0, 44893, 46448, 33004, 9447, 782, 0, 1658, 1312, 420, 0], [0, 0, 0, 0, 98, 0, 0, 206, 311, 0, 0, 0], [228, 1526, 0, 0, 0, 396, 0, 0, 0, 0, 90, 85], 0, 0, [0, 0, 1667, 0, 3333, 6667, 5000, 0, 0, 455, 5000, 0], [0, 0, 0, 3215, 0, 0, 0, 0, 3333, 0, 0, 0], [0, 0, 0, 0, 0, 14, 0, 0, 568, 0, 202, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   931838932164000, 140941718803846164, [4349616730964000, 93508451859032155000, 591848311758140764000, 574521817820749346000, 90126672277497045000, 5982700187947000, 0], [40904018510233649564, 58646424092303914312, 48970106014642293620, 0]⟩

def box7 : BoxCert :=
  ⟨18500, 20800, 0, 1700, 0, 600, 0, 2000,
   55665, 0, 0, 8692, 0, 24082, 0, 3496, 26556,
   0, 0, 0, 23104, 34609, 0,
   [0, 0, 40442, 48022, 31105, 12284, 0, 1282, 723, 1917, 333, 461], [0, 0, 0, 0, 0, 0, 2957, 3448, 4754, 5915, 3828, 1918], [3910, 47895, 28429, 23009, 4097, 0, 0, 0, 0, 0, 0, 0], 0, 0, [0, 0, 1667, 0, 1667, 6638, 0, 0, 0, 0, 1667, 3333], [0, 0, 0, 1667, 0, 0, 0, 0, 3333, 1667, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1667, 1667, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1667, 0, 0, 3333, 10000],
   1897995092957500, 226272886258370834, [8488839536010000, 103156960885113215000, 886400472070467550000, 288684029297338960000, 71721970437829905000, 40999328002750000, 0], [142684278561548984020, 74387931386787872252, 3532877279840958220, 0]⟩

def box8 : BoxCert :=
  ⟨18500, 20800, 600, 0, 1700, 0, 0, 2000,
   55009, 0, 0, 4475, 0, 23052, 0, 3393, 26756,
   0, 0, 11366, 0, 0, 0,
   [0, 0, 44131, 46564, 32023, 9752, 756, 618, 1694, 1404, 298, 0], [0, 0, 3913, 6824, 11161, 1608, 0, 0, 0, 0, 0, 0], [0, 16269, 0, 0, 0, 0, 230, 2593, 0, 743, 259, 606], 0, 0, [0, 0, 1667, 0, 3333, 6667, 3333, 0, 0, 1667, 5000, 0], [0, 0, 0, 3263, 0, 0, 0, 1667, 3333, 0, 0, 0], [0, 0, 1667, 1486, 0, 1667, 1667, 1667, 95, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1113, 0],
   1201906487139250, 192765227657107919, [17561646861036500, 132138733566275121500, 626581207018263778000, 538046728283173126500, 53236297325321004000, 4547169873028500, 0], [22253229367245539830, 79961013319792849578, 65917423016121098758, 0]⟩

def box9 : BoxCert :=
  ⟨18500, 20800, 0, 1700, 1700, 0, 2000, 4000,
   53877, 0, 154, 0, 0, 22391, 0, 3713, 19061,
   7370, 0, 0, 15051, 57552, 0,
   [0, 0, 44732, 40062, 21017, 5931, 2847, 5153, 3072, 1504, 0, 292], [0, 0, 0, 0, 11092, 9368, 2435, 3767, 4395, 4546, 1781, 795], [64565, 78819, 47138, 5062, 0, 0, 0, 0, 0, 0, 0, 0], 0, 0, [0, 0, 1667, 0, 1667, 6667, 3333, 0, 0, 1667, 0, 4257], [0, 0, 0, 3231, 0, 0, 0, 0, 919, 0, 0, 0], [0, 0, 1667, 2205, 3333, 1667, 0, 0, 1667, 3333, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1667, 0, 0, 0, 8333],
   1875713953835500, 259777923539045622, [24061538890348000, 262181306284623579000, 1065696109667445705000, 21033238535061822000, 1080602890570368000, 22086918706096000, 0], [173334773258934092316, 36318107752007949996, 2591999057225644716, 26759673539045622]⟩

def box10 : BoxCert :=
  ⟨20800, 23000, 0, 1700, 1700, 0, 0, 4000,
   51661, 0, 0, 793, 0, 21161, 0, 4312, 1495,
   24315, 0, 0, 0, 0, 0,
   [0, 0, 51210, 36650, 6625, 0, 1643, 7149, 1479, 825, 0, 1068], [0, 0, 0, 318, 47, 0, 0, 518, 0, 42, 0, 144], [117, 2652, 0, 0, 0, 56, 0, 0, 0, 0, 83, 0], 0, 0, [0, 0, 1667, 0, 0, 0, 8333, 1667, 0, 0, 0, 2978], [0, 0, 0, 5000, 0, 0, 0, 0, 3333, 5000, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   714393856741000, 138800580861865899, [9196354057042000, 204116692369916611000, 488749350157841419000, 461403872019862867000, 195737512490690581000, 4914031376684000, 0], [55266974440618912318, 66085457666389053058, 48425006037565663224, 0]⟩

def box11 : BoxCert :=
  ⟨14000, 23000, 0, 5000, 0, 1700, 0, 4000,
   57189, 0, 0, 28907, 0, 27366, 0, 2275, 18835,
   0, 0, 0, 37052, 37543, 0,
   [0, 0, 28373, 47946, 17912, 16202, 0, 8889, 1647, 3992, 146, 1072], [50892, 0, 0, 0, 0, 0, 9393, 7194, 3480, 5894, 3608, 3178], [0, 71965, 31442, 50340, 11992, 248, 0, 0, 0, 0, 0, 0], 0, 0, [0, 0, 1667, 0, 1667, 3333, 0, 0, 0, 0, 1667, 1667], [0, 0, 0, 1662, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1667, 1102, 0, 0], [0, 0, 1667, 0, 0, 3307, 0, 1877, 0, 0, 5000, 5968],
   2515748209648250, 271342792579730092, [35276801622680750, 61175575959110038000, 940574671071504460000, 197468183700831999000, 150706249713200563000, 82000746165725000, 0], [98458085050086230092, 119443958114648821800, 20722074018323502196, 0]⟩

def box12 : BoxCert :=
  ⟨14000, 23000, 1700, 0, 5000, 0, 0, 4000,
   56652, 0, 12286, 0, 0, 26350, 0, 2301, 19948,
   0, 0, 16290, 0, 0, 0,
   [0, 0, 32496, 49196, 22230, 16754, 0, 6782, 0, 3271, 0, 1281], [0, 0, 0, 26334, 15454, 5290, 0, 0, 0, 0, 0, 0], [47937, 0, 419, 0, 0, 0, 4473, 3923, 468, 509, 289, 921], 0, 0, [0, 0, 1667, 0, 2006, 5000, 0, 0, 0, 1573, 0, 0], [0, 0, 0, 2374, 0, 0, 0, 2803, 0, 0, 0, 688], [0, 0, 1667, 1667, 1667, 1667, 0, 1667, 0, 0, 0, 1151], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1112, 0, 0],
   1625802920847500, 221481126708911215, [65725862052075000, 181706850114568345000, 600221703280956020000, 547927817464775680000, 20071092253985480000, 26758477723590000, 0], [6944989504157896130, 30082605704342875800, 28462488000704743010, 0]⟩

set_option maxRecDepth 8000 in
theorem trig_ok : checkTrigLoop (4 * G_val) = true := rfl

private theorem forall_lt_7 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ c, c < 7 → P c
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3
  | 4, _ => h4 | 5, _ => h5 | 6, _ => h6
  | c + 7, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 7 c))

private theorem forall_lt_4 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ c, c < 4 → P c
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3
  | c + 4, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 4 c))

private theorem box0_h : checkBoxHead box0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_q0 : checkOneQChunk box0 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_q1 : checkOneQChunk box0 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_q2 : checkOneQChunk box0 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_q3 : checkOneQChunk box0 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_q4 : checkOneQChunk box0 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_q5 : checkOneQChunk box0 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_q6 : checkOneQChunk box0 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_p0 : checkOnePChunk box0 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_p1 : checkOnePChunk box0 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_p2 : checkOnePChunk box0 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box0_p3 : checkOnePChunk box0 3 = true := rfl
theorem box0_ok : BoxVerified box0 :=
  ⟨box0_h, rfl, rfl,
   forall_lt_7 box0_q0 box0_q1 box0_q2 box0_q3 box0_q4 box0_q5 box0_q6,
   forall_lt_4 box0_p0 box0_p1 box0_p2 box0_p3⟩

private theorem box1_h : checkBoxHead box1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_q0 : checkOneQChunk box1 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_q1 : checkOneQChunk box1 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_q2 : checkOneQChunk box1 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_q3 : checkOneQChunk box1 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_q4 : checkOneQChunk box1 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_q5 : checkOneQChunk box1 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_q6 : checkOneQChunk box1 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_p0 : checkOnePChunk box1 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_p1 : checkOnePChunk box1 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_p2 : checkOnePChunk box1 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box1_p3 : checkOnePChunk box1 3 = true := rfl
theorem box1_ok : BoxVerified box1 :=
  ⟨box1_h, rfl, rfl,
   forall_lt_7 box1_q0 box1_q1 box1_q2 box1_q3 box1_q4 box1_q5 box1_q6,
   forall_lt_4 box1_p0 box1_p1 box1_p2 box1_p3⟩

private theorem box2_h : checkBoxHead box2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_q0 : checkOneQChunk box2 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_q1 : checkOneQChunk box2 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_q2 : checkOneQChunk box2 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_q3 : checkOneQChunk box2 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_q4 : checkOneQChunk box2 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_q5 : checkOneQChunk box2 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_q6 : checkOneQChunk box2 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_p0 : checkOnePChunk box2 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_p1 : checkOnePChunk box2 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_p2 : checkOnePChunk box2 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box2_p3 : checkOnePChunk box2 3 = true := rfl
theorem box2_ok : BoxVerified box2 :=
  ⟨box2_h, rfl, rfl,
   forall_lt_7 box2_q0 box2_q1 box2_q2 box2_q3 box2_q4 box2_q5 box2_q6,
   forall_lt_4 box2_p0 box2_p1 box2_p2 box2_p3⟩

private theorem box3_h : checkBoxHead box3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_q0 : checkOneQChunk box3 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_q1 : checkOneQChunk box3 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_q2 : checkOneQChunk box3 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_q3 : checkOneQChunk box3 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_q4 : checkOneQChunk box3 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_q5 : checkOneQChunk box3 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_q6 : checkOneQChunk box3 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_p0 : checkOnePChunk box3 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_p1 : checkOnePChunk box3 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_p2 : checkOnePChunk box3 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box3_p3 : checkOnePChunk box3 3 = true := rfl
theorem box3_ok : BoxVerified box3 :=
  ⟨box3_h, rfl, rfl,
   forall_lt_7 box3_q0 box3_q1 box3_q2 box3_q3 box3_q4 box3_q5 box3_q6,
   forall_lt_4 box3_p0 box3_p1 box3_p2 box3_p3⟩

private theorem box4_h : checkBoxHead box4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_q0 : checkOneQChunk box4 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_q1 : checkOneQChunk box4 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_q2 : checkOneQChunk box4 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_q3 : checkOneQChunk box4 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_q4 : checkOneQChunk box4 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_q5 : checkOneQChunk box4 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_q6 : checkOneQChunk box4 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_p0 : checkOnePChunk box4 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_p1 : checkOnePChunk box4 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_p2 : checkOnePChunk box4 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box4_p3 : checkOnePChunk box4 3 = true := rfl
theorem box4_ok : BoxVerified box4 :=
  ⟨box4_h, rfl, rfl,
   forall_lt_7 box4_q0 box4_q1 box4_q2 box4_q3 box4_q4 box4_q5 box4_q6,
   forall_lt_4 box4_p0 box4_p1 box4_p2 box4_p3⟩

private theorem box5_h : checkBoxHead box5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_q0 : checkOneQChunk box5 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_q1 : checkOneQChunk box5 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_q2 : checkOneQChunk box5 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_q3 : checkOneQChunk box5 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_q4 : checkOneQChunk box5 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_q5 : checkOneQChunk box5 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_q6 : checkOneQChunk box5 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_p0 : checkOnePChunk box5 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_p1 : checkOnePChunk box5 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_p2 : checkOnePChunk box5 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box5_p3 : checkOnePChunk box5 3 = true := rfl
theorem box5_ok : BoxVerified box5 :=
  ⟨box5_h, rfl, rfl,
   forall_lt_7 box5_q0 box5_q1 box5_q2 box5_q3 box5_q4 box5_q5 box5_q6,
   forall_lt_4 box5_p0 box5_p1 box5_p2 box5_p3⟩

private theorem box6_h : checkBoxHead box6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_q0 : checkOneQChunk box6 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_q1 : checkOneQChunk box6 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_q2 : checkOneQChunk box6 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_q3 : checkOneQChunk box6 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_q4 : checkOneQChunk box6 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_q5 : checkOneQChunk box6 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_q6 : checkOneQChunk box6 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_p0 : checkOnePChunk box6 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_p1 : checkOnePChunk box6 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_p2 : checkOnePChunk box6 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box6_p3 : checkOnePChunk box6 3 = true := rfl
theorem box6_ok : BoxVerified box6 :=
  ⟨box6_h, rfl, rfl,
   forall_lt_7 box6_q0 box6_q1 box6_q2 box6_q3 box6_q4 box6_q5 box6_q6,
   forall_lt_4 box6_p0 box6_p1 box6_p2 box6_p3⟩

private theorem box7_h : checkBoxHead box7 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_q0 : checkOneQChunk box7 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_q1 : checkOneQChunk box7 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_q2 : checkOneQChunk box7 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_q3 : checkOneQChunk box7 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_q4 : checkOneQChunk box7 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_q5 : checkOneQChunk box7 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_q6 : checkOneQChunk box7 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_p0 : checkOnePChunk box7 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_p1 : checkOnePChunk box7 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_p2 : checkOnePChunk box7 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box7_p3 : checkOnePChunk box7 3 = true := rfl
theorem box7_ok : BoxVerified box7 :=
  ⟨box7_h, rfl, rfl,
   forall_lt_7 box7_q0 box7_q1 box7_q2 box7_q3 box7_q4 box7_q5 box7_q6,
   forall_lt_4 box7_p0 box7_p1 box7_p2 box7_p3⟩

private theorem box8_h : checkBoxHead box8 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_q0 : checkOneQChunk box8 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_q1 : checkOneQChunk box8 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_q2 : checkOneQChunk box8 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_q3 : checkOneQChunk box8 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_q4 : checkOneQChunk box8 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_q5 : checkOneQChunk box8 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_q6 : checkOneQChunk box8 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_p0 : checkOnePChunk box8 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_p1 : checkOnePChunk box8 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_p2 : checkOnePChunk box8 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box8_p3 : checkOnePChunk box8 3 = true := rfl
theorem box8_ok : BoxVerified box8 :=
  ⟨box8_h, rfl, rfl,
   forall_lt_7 box8_q0 box8_q1 box8_q2 box8_q3 box8_q4 box8_q5 box8_q6,
   forall_lt_4 box8_p0 box8_p1 box8_p2 box8_p3⟩

private theorem box9_h : checkBoxHead box9 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_q0 : checkOneQChunk box9 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_q1 : checkOneQChunk box9 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_q2 : checkOneQChunk box9 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_q3 : checkOneQChunk box9 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_q4 : checkOneQChunk box9 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_q5 : checkOneQChunk box9 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_q6 : checkOneQChunk box9 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_p0 : checkOnePChunk box9 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_p1 : checkOnePChunk box9 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_p2 : checkOnePChunk box9 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box9_p3 : checkOnePChunk box9 3 = true := rfl
theorem box9_ok : BoxVerified box9 :=
  ⟨box9_h, rfl, rfl,
   forall_lt_7 box9_q0 box9_q1 box9_q2 box9_q3 box9_q4 box9_q5 box9_q6,
   forall_lt_4 box9_p0 box9_p1 box9_p2 box9_p3⟩

private theorem box10_h : checkBoxHead box10 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_q0 : checkOneQChunk box10 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_q1 : checkOneQChunk box10 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_q2 : checkOneQChunk box10 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_q3 : checkOneQChunk box10 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_q4 : checkOneQChunk box10 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_q5 : checkOneQChunk box10 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_q6 : checkOneQChunk box10 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_p0 : checkOnePChunk box10 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_p1 : checkOnePChunk box10 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_p2 : checkOnePChunk box10 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box10_p3 : checkOnePChunk box10 3 = true := rfl
theorem box10_ok : BoxVerified box10 :=
  ⟨box10_h, rfl, rfl,
   forall_lt_7 box10_q0 box10_q1 box10_q2 box10_q3 box10_q4 box10_q5 box10_q6,
   forall_lt_4 box10_p0 box10_p1 box10_p2 box10_p3⟩

private theorem box11_h : checkBoxHead box11 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_q0 : checkOneQChunk box11 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_q1 : checkOneQChunk box11 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_q2 : checkOneQChunk box11 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_q3 : checkOneQChunk box11 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_q4 : checkOneQChunk box11 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_q5 : checkOneQChunk box11 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_q6 : checkOneQChunk box11 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_p0 : checkOnePChunk box11 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_p1 : checkOnePChunk box11 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_p2 : checkOnePChunk box11 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box11_p3 : checkOnePChunk box11 3 = true := rfl
theorem box11_ok : BoxVerified box11 :=
  ⟨box11_h, rfl, rfl,
   forall_lt_7 box11_q0 box11_q1 box11_q2 box11_q3 box11_q4 box11_q5 box11_q6,
   forall_lt_4 box11_p0 box11_p1 box11_p2 box11_p3⟩

private theorem box12_h : checkBoxHead box12 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_q0 : checkOneQChunk box12 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_q1 : checkOneQChunk box12 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_q2 : checkOneQChunk box12 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_q3 : checkOneQChunk box12 3 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_q4 : checkOneQChunk box12 4 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_q5 : checkOneQChunk box12 5 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_q6 : checkOneQChunk box12 6 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_p0 : checkOnePChunk box12 0 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_p1 : checkOnePChunk box12 1 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_p2 : checkOnePChunk box12 2 = true := rfl
set_option maxRecDepth 8000 in
private theorem box12_p3 : checkOnePChunk box12 3 = true := rfl
theorem box12_ok : BoxVerified box12 :=
  ⟨box12_h, rfl, rfl,
   forall_lt_7 box12_q0 box12_q1 box12_q2 box12_q3 box12_q4 box12_q5 box12_q6,
   forall_lt_4 box12_p0 box12_p1 box12_p2 box12_p3⟩

end Erdos36
