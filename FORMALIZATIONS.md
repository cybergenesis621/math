# Supporting Formalizations, Optimization Records & Structural Reductions

This catalog collects the supporting Lean 4 formalizations, secondary optimization bounds, reduced-round cryptographic verifications, open-conjecture resolutions, and structural reductions accompanying the [7 flagship results in `README.md`](README.md).

Every Lean 4 file listed below compiles with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **standard Lean axioms only** (verified by `python3 verify/lean_hygiene_audit.py --root .` in GitHub Actions CI).

---

## 1. Analytic & Additive Optimization Bounds

| Problem | Verified Result | Prior Literature Reference | Artifacts & Verification | Note |
| :--- | :--- | :--- | :--- | :--- |
| **Sidon Set Constant $C_{5a}$**<br>(Erdős #30, Hou–Zhao framework) | **$\sqrt{ab} < 0.942809048611$** (`n=4096, L=12`, `63.96×` smaller gap above $2\sqrt{2}/3$) + universal all-$n$ covering theorem | `0.942809491152*` (`[Var26]`); `0.94304` (`[COT26]`) | Lean 4.33.1 proof [`Sidon_C5a_ExactBarrier.lean`](proofs/world-records/sidon-c5a-erdos30/Sidon_C5a_ExactBarrier.lean) + `98,305`-check exact 256-bit integer cert · submitted as [`teorth/optimizationproblems#426`](https://github.com/teorth/optimizationproblems/pull/426) | [`03`](papers/03_sidon_c5a_and_sarkozy_c4b.md) |
| **Furstenberg–Sárközy $C_{4b}$**<br>(Naslund CRT framework) | **$C_{4b} \ge 0.7580758319355759$** (`+1.347e-10` refinement, zero-slack 31-state binary automaton + rescaled $215^6, 437^6$ codes) | `0.7580758318008816` (`[Nas2026b]`) | Lean 4.33.1 proof [`Sarkozy_C4b_WorldRecord.lean`](proofs/world-records/sarkozy-c4b/Sarkozy_C4b_WorldRecord.lean) + `9/9` pass on unmodified `[Nas2026b]` stdlib exact rational verifiers · submitted as [`teorth/optimizationproblems#427`](https://github.com/teorth/optimizationproblems/pull/427) | [`03`](papers/03_sidon_c5a_and_sarkozy_c4b.md) |
| **Reduced-Round SHA-256**<br>FIPS 180-4 & ARX Bounds | Pure Lean 4 FIPS 180-4 kernel + `18`-rd preimage, `21`-rd full collision, `24`-rd SFS collision + Lipmaa–Moriai/ARX soundness (`64`-rd single-trail LB `weight ≥ 135`) | Reduced-round formalization (full 64-round SHA-256 unbroken) | **3 Pure Lean 4 `Init` modules** (`50 KB`, `[propext, Quot.sound]` only, **cloud-verified in GitHub Actions CI**) in [`sha256-arx-bounds/`](proofs/world-records/sha256-arx-bounds/) | [`09`](papers/09_sha256_reduced_arx_lean4.md) |

*Caveats:*
- Translating the $C_{5a}$ covering certificate relies on `[HZ26, Lemma 2.1]`, and the `98,305` finite inequalities at $n = 4096$ are checked in exact 256-bit integer arithmetic (universal all-$n$ identities and final bound comparison are in Lean 4).
- For $C_{4b}$, the two large odd DAGs (`q215`, `q437`) are checked by `[Nas2026b]`'s unmodified stdlib exact rational verifiers while the binary automaton, Paley chains, `log`/`rpow` kernel, and global budget are in Lean 4.
- SHA-256 results are strictly reduced-round (`16`–`24` of `64` rounds) and single-trail differential bounds; full 64-round SHA-256 is unaffected.

---

## 2. Formal Proofs of Open Conjectures (`google-deepmind/formal-conjectures`)

### Uncontested Open Targets (`proofs/open-conjectures/`)
1. **`Green84.green_84.variants.ultraflat_mod`** ([`.lean`](proofs/open-conjectures/Green84.green_84.variants.ultraflat_mod.lean), [note](papers/06_green84_ultraflat_mod_katz_lean4.md)): `3,333`-line self-contained Lean 4.33.1 proof of Ben Green's Open Problem #84 via Katz's degree-3 character-sum bound (Stepanov–Schmidt Hasse derivatives + `ℂ[X]` Euler product, zero `PowerSeries`), proving $Q = \{p^3 - 1 \mid p \text{ prime}\}$ admits $|A_q| = p \sim q^{1/3}$ with $|\widehat{1_{A_q}}(r)| \le 2\sqrt{p} \le 3 q^{1/6}$.
2. **`Green35.green_35.lower`** ([`.lean`](proofs/open-conjectures/Green35_green_35_lower.lean)): Fourier-free direct `ℝ≥0∞` variational $L^2$ dual certificate (`M = 128`) proving $c(2) \ge \sqrt{1143/2000} > \sqrt{4/7}$ (`11.7 s`). *Caveat: stronger unformalized bounds exist in literature (Martin–O'Bryant 2007, White 2022, Rechnitzer 2026) and `formal-conjectures` has metadata-only PR `#8254`.*
3. **`Erdos36.erdos_36.variants.upper`** ([`.lean`](proofs/open-conjectures/Erdos36.erdos_36.variants.upper.lean)): Elementary finite-sum 4th-moment proof (`K = 140`) giving $\limsup M(N)/N \le 2380756799/6250000000 = 0.380921087840$ (beating Haugland 2022 & AlphaEvolve 2025; *not* a new raw numerical record vs `optimizationproblems` `0.3808585504` / PR `#419`).
4. **`Erdos36.erdos_36.variants.lower`** ([`.lean`](proofs/open-conjectures/Erdos36.erdos_36.variants.lower.lean) + [`Erdos36Lower/`](proofs/open-conjectures/Erdos36Lower/)): Elementary finite-$N$ discrete Fourier + 13-box dual LP proof (zero `MeasureTheory`, all `157` cert checks by `rfl`) giving $\liminf M(N)/N \ge 19/50 = 0.38$ (beating White 2022 `0.379005`; matches the formal `0.3800` threshold of `optimizationproblems` PR `#420` using 13 boxes vs 28, below PR `#420`'s unformalized `0.38059*`).
5. **Earlier Formal Resolutions (`proofs/open-conjectures/earlier-formal-resolutions/`):**
   - `VCDimConvex` (sharp `k = 2` in all $\mathbb{R}^{n+1}$)
   - `OeisA92243.conjecture1` (`n = 261,150`)
   - `OeisA234360.conjecture_4` disproof (`n = 3998`)
   - `TxGraffiti` #3 disproof (`Arxiv/2507.17780/3`)
   - `OeisA189286`
   - `OeisA241898` (four squares; prior literature noted in file)

### Concurrent Independent OEIS Formal Proofs/Disproofs (`proofs/open-conjectures/`)
*Honest attribution note:* Concurrent independent formalizations of these 7 OEIS entries appeared during the same window (see [note `05`](papers/05_formal_open_conjectures_notes.md)):
- `OeisA46969.conjecture1`
- `OeisA60841.conjecture1`
- `OeisA357513.general_supercongruence`
- `OeisA86766.conjecture2` (includes Pure Init `[propext, Quot.sound]` proof compiled green in GitHub Actions CI)
- `OeisA189409.conjecture_1`
- `OeisA208425.conjecture_2`
- `OeisA208425.conjecture_3`

### Seven Structural Reductions (`proofs/reductions/`)
- `OeisA280864`, `OeisA4290`, `OeisA215926 ↔ AlmostPerfectNumbers`, `OeisA108866`, `SierpinskiNumber` (`271129` + `78557`), `OeisA217785`, and `Erdos686` ($k \in \{2, 4\}$).

---

## Verification Command (Mathlib-Dependent Proofs)

```bash
python3 verify/verify_all_lean.py --mathlib-root /path/to/formal-conjectures --threads 1 --memory 1100
```
