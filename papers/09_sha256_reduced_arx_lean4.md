# Reduced-Round FIPS 180-4 SHA-256 Cryptanalysis and Provable Sub-Additive ARX Bounds in Pure Lean 4

**Author:** `@cybergenesis621` (`nütz`)  
**Artifacts:** [`proofs/world-records/sha256-arx-bounds/`](../proofs/world-records/sha256-arx-bounds/) (`3` Pure Lean 4 `Init` modules, `50 KB` total, zero Mathlib, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Quot.sound]` — zero `Classical.choice`!)

---

## 1. Scope & Honesty Statement

Full 64-round FIPS 180-4 SHA-256 remains completely unbroken. All collision and preimage witnesses formalized here are strictly **reduced-round** (`16`–`24` of `64` rounds), intended as self-contained, zero-Mathlib Lean 4 formalizations of exact FIPS 180-4 compression, reduced-round witnesses, and Lipmaa–Moriai / nonlinear ARX differential soundness theorems.

---

## 2. Three Pure Lean 4 `Init` Modules (`[propext, Quot.sound]` Only)

1. **[`SHA256_Kernel.lean`](../proofs/world-records/sha256-arx-bounds/GodelAscension/SHA256_Kernel.lean)** (`148` replayed constants): Exact FIPS 180-4 `UInt32` SHA-256 implementation with `rfl` verification against NIST test vectors (`""`, `"abc"`, and 448-bit padding).
2. **[`SHA256_ReducedAttacks.lean`](../proofs/world-records/sha256-arx-bounds/GodelAscension/SHA256_ReducedAttacks.lean)** (`48` replayed constants): Kernel-verified reduced-round witnesses found on 1 CPU thread (`< 15 s` each):
   - **Standard NIST IV Preimages (target `0^256`):** `16`, `17`, and **`18` rounds** (`Ch`/`Maj`-absorption decoupled MITM).
   - **Standard NIST IV Full Collisions (`m1 ≠ m2 ∧ H_R(H0, m1) = H_R(H0, m2)`):** `19`, `20`, and **`21` rounds** (weight-2 `sigma0` modular-carry fixed point + `inv_sigma0` MITM).
   - **Semi-Free-Start Collisions (`m1 ≠ m2 ∧ H_R(iv, m1) = H_R(iv, m2)`):** `20` through **`24` rounds** (hitting the exact GF(2) ceiling of the 9-step `t0=3, k=12` local collision family).
3. **[`SHA256_ProvableBounds.lean`](../proofs/world-records/sha256-arx-bounds/GodelAscension/SHA256_ProvableBounds.lean)** (`136` replayed constants): Proves universal Lipmaa–Moriai `xdp+` soundness and exact $2^{2n - \mathrm{wt}}$ counting, four nonlinear ARX cut families (bit-0/prefix-carry, shared-`T1` carry coupling, consecutive-`Maj` coupling, `Sigma0`/`Sigma1` branch-number-4), compression-loop injectivity, and sub-additivity (`subadditive_round_bound`).
   - Combined with CaDiCaL exact minimum differential weight certification through `R = 6` (`weight ≥ 13`, fixed-message $\Delta W = 0$), sub-additivity implies single-trail differential weight provably exceeds `128` at `R = 60` rounds (`≥ 130`) and reaches **`≥ 135`** across full 64 rounds (`p ≤ 2^-135`; single-trail only, not full differential clustering).

---

## 3. Standalone Verification (Zero Mathlib)

```bash
LEAN_PATH=proofs/world-records/sha256-arx-bounds lean --threads=1 --memory=1100 \
  -o /tmp/SHA256_Kernel.olean proofs/world-records/sha256-arx-bounds/GodelAscension/SHA256_Kernel.lean
```
(Compile `SHA256_Kernel.lean`, then `SHA256_ReducedAttacks.lean` and `SHA256_ProvableBounds.lean` in order with `LEAN_PATH` pointing at the compiled `.olean` output directory.)
