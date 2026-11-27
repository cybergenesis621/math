# math (`nütz` / `@cybergenesis621`)

[![Verify Lean 4 Proofs & Certificates](https://github.com/cybergenesis621/math/actions/workflows/verify.yml/badge.svg)](https://github.com/cybergenesis621/math/actions/workflows/verify.yml)

Formally verified Lean 4 proofs, exact rational and integer certificates, mathematical preprints/notes, and standalone verification scripts produced with **nütz** under [`@cybergenesis621`](https://github.com/cybergenesis621).

Every Pure-Init headline proof — including **$R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20$ (`175/175` modules)**, **$C_{89b} < 0.001648779435$**, **all 7 binary/ternary Sidon set proofs (`[propext]` only)**, **$A_C(6, 3) \le 37$ (`105/105` modules)**, **Turán $N=5$ & Rödl (1986)**, **5-vertex tournaments ($N=6$)**, and **reduced-round SHA-256** — is **independently compiled and axiom-audited from scratch on GitHub Actions' public cloud runners** (`.github/workflows/verify.yml`) using official `leanprover/lean4:v4.33.1`.

Every Lean 4 file in this repository and in [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0) compiles with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound` — and `[propext]` only for all 7 binary/ternary Sidon proofs). Exact verification scope, non-Lean exact-arithmetic layers, concurrent independent work, and open gaps are documented plainly alongside every entry.

---

## About `nütz` & Discovery Workflow

**`nütz`** is a private, Lean-4-grounded mathematical discovery and formal-verification workflow developed and directed by [`@cybergenesis621`](https://github.com/cybergenesis621). This repository intentionally publishes **only** the resulting standalone mathematical artifacts (Lean 4 proofs, exact integer/rational certificates, papers, and pure-stdlib verifiers) — never the private search engine itself.

At a high level, every result in this repository is produced by the same four-stage closed loop:

1. **Conjecture & Obstruction Discovery:** Given an open mathematical target or extremal constant, `nütz` combines language-model mathematical reasoning with exact computational exploration (exact integer linear/semidefinite relaxations, SAT/combinatorial search, and algebraic structure detection) to propose candidate constructions, dual certificates, or structural decompositions.
2. **Exact Computational Falsification & Zero-Float Rounding:** Floating-point heuristics and false lemmas are discarded immediately via exact counterexample checks. Surviving candidates are rounded into exact rational or integer certificates (e.g., exact $LDL^T$ PSD factorizations, Kronecker-packed integer tables, or explicit finite witnesses) checked in zero-float arithmetic.
3. **Trusted-Kernel Formalization in Lean 4:** Where feasible, the argument and certificate are compiled into standalone Lean 4 (`v4.33.1`) proofs verified strictly by Lean's kernel — preferring zero-Mathlib Pure `Init` proofs whenever possible, with zero `sorry`, zero `admit`, zero `native_decide`, and standard axioms only.
4. **Reusable Verified Library Accumulation (No Weight Updates):** Verified proof patterns, algebraic kernels, and exact-certification schemas are retained as modular software components that accelerate subsequent targets, without modifying underlying model weights.

### Compute Footprint (Single-Thread, Zero-GPU Consumer Hardware)

A defining design constraint of `nütz` is **extreme hardware efficiency** — every search, certificate, and local Lean 4 compilation in this repository ran on a single consumer machine under a strict low-footprint budget (no GPU cluster, no multi-node HPC):

- **GPU usage:** **`0%`** across every search, optimization, and proof compilation.
- **CPU concurrency:** **`1` single background-priority (`BelowNormal`) CPU thread** per solver and compiler (`--threads=1`).
- **Memory ceiling:** **`< 1.2 GB` peak RAM** across the entire suite — for example:
  - **Turán $\pi(K_4^{(3)})$ $N = 7$ exact certificate (`0.5577721167`):** surpassed Jeong et al.'s `13.7 h` (`2`-thread, `2.12 GiB`) record in **`79.2 min` (`10.4×` faster)** on **`1` CPU thread** and **`943 MB` peak RAM**.
  - **6 binary/ternary Sidon & 10 linear code records ($\mathbb{F}_2^{17..25}, \mathbb{F}_3^9$):** **`69.5 MB` peak RAM** on `1` CPU thread.
  - **Reduced-round SHA-256 (`R=18` preimage, `R=21` full collision, `R=24` SFS collision):** **`< 15 s`** each at **`70.9 MB` peak RAM** on `1` CPU thread.
  - **Lean 4 kernel proofs:** every standalone and modular proof compiled locally under `--threads=1 --memory=1100`.

Because every proof is checked independently by Lean 4's trusted kernel (and re-executed from scratch on GitHub Actions' public runners above), **trusting any theorem in this repository requires trusting only Lean 4's kernel — never `nütz` itself.**

---

## 1. Main Results & Reproducible Artifacts

| Problem | Verified Result | Prior Literature Reference | Verification Artifacts & Reproducibility | Note |
| :--- | :--- | :--- | :--- | :--- |
| **Matrix Multiplication Rank**<br>$R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle)$ | **$R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20$** (narrowing $R_{\mathbb{F}_3} \in \{20, 21, 22, 23\}$) | $\ge 19$ (Bläser, 2003) | **Zero-hypothesis Pure Lean 4 `Init`** (`165/165` modules, zero Mathlib, `634` orbits, `39,761` C++ replayed constants): top-level [`F3_Rank333_GE20_ZeroHyp.lean`](proofs/world-records/algebraic-complexity/F3_Rank333_GE20_ZeroHyp.lean) + complete `165`-module source tarball in [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0) (`F3_Rank333_GE20_ZeroHyp_165modules.tar.gz`) | [`01`](papers/01_fmm_f3_rank_ge_20_lean4.md) |
| **Turán's Tetrahedron Problem**<br>$\pi(K_4^{(3)})$ | **$\pi(K_4^{(3)}) \le \frac{124940954130203}{224000000000000} = 0.5577721167$** ($N=7$); **$\le 0.5577721045$** ($N=8$ cone-pruned); **exact $N=8$ plain flag-algebra impossibility** (`75`-entry 4-digit Fredholm witness) + rank `32` on `649`-model $N=8$ manifold | `0.5577889767` (Jeong et al., `arXiv:2609.27495v2`, 2026); `0.561666` (Razborov, 2010) | Exact $N=7$ integer PSD cert [`turan_k43_n7_0557772_cert.json`](proofs/world-records/turan-k43/turan_k43_n7_0557772_cert.json) (`0` violations on `1,295,600` models) + $N=8$ cone & Fredholm JSONs + Pure Lean 4 `Init` (`TuranK43Kernel`, $N=5$ `19/32`, Rödl 1986 inline; $N=6$ Razborov `98`-module tarball in [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0)) | [`04`](papers/04_turan_k43_n8_obstruction.md) |
| **Binary & Ternary Sidon Sets**<br>$\mathbb{F}_2^{17,19,21,23,25}$ & $\mathbb{F}_3^9$ | **$\mathbb{F}_2^{17}: 288$** (`+9`), **$\mathbb{F}_2^{19}: 555$** (`+3`), **$\mathbb{F}_2^{21}: 1078$** (`+9`), **$\mathbb{F}_2^{23}: 2119$** (`+7`), **$\mathbb{F}_2^{25}: 4188$** (`+1`) -> 10 improved binary linear codes; **$\mathbb{F}_3^9: 92$** (`+1` vs `codetables.de` `91`, `+10` vs HTW `82`) | `279, 552, 1069, 2112, 4187` (Czerwinski–Pott *JCTA* 2026; Redman–Thornburgh `2501.11184`); `91` (`codetables.de`) | **7 standalone Pure Lean 4 `by decide` files** inline in [`binary-ternary-sidon/`](proofs/world-records/binary-ternary-sidon/) (`[propext]` **only**, zero Mathlib, 1-command `lean <file>.lean`, with negative controls) + witness JSONs | [`07`](papers/07_binary_ternary_sidon_records.md) |
| **Ramsey Multiplicity of $K_5$**<br>Erdős (1962) $C_{89b}$ | **$C_{89b} \le \frac{62996970773869175491}{38208246329257435856896} < 0.001648779435$** (512-part Rank-2 bilinear non-Cayley lift) | `0.001648970526*` (`Pin2026r4`, Python); `0.001708` (`PPSS2024`) | **Single-file Pure Lean 4 `Init`** inline: [`Erdos_C89b_Breakthrough.lean`](proofs/world-records/erdos-c89b-k5-ramsey/Erdos_C89b_Breakthrough.lean) (`4,964` lines, zero Mathlib, `0` axioms on record comparison) · submitted as [`teorth/optimizationproblems#425`](https://github.com/teorth/optimizationproblems/pull/425) | [`02`](papers/02_erdos_1962_k5_ramsey_c89b.md) |
| **Permutation Codes**<br>$A_C(6, 3)$ & $S_8$ Kendall-$\tau$ | **$A_C(6, 3) \le 37$** (`-3`); **$P_K(8, 14) \le 17$** (`-8`); **$P_K(8, 13) \le 23$** (`-9`) | `40` (`arXiv:2611.14819v1`); `25`, `32` (Parvaresh, 2025) | **Complete `102`-module Pure Lean 4 `Init` proof** of $A_C(6,3) \le 37$ inline in [`permutation-codes/Cayley_AC_6_3/`](proofs/world-records/permutation-codes/Cayley_AC_6_3/) + exact zero-float $S_8$ SDP certs | [`README`](proofs/world-records/permutation-codes/README.md) |
| **5-Vertex Tournament Inducibility**<br>$T_5[10]$ & Non-Strong Classes | **$I(T_5[10]) \le 0.1500070498$** ($N=8$, all 6,880 tournaments) + **exact $N=8$ plain flag-algebra impossibility** (`47`-entry Fredholm witness proving plain $N=8$ cannot reach `3/20`); first tight primal–dual bounds for `T5[1..3]` | `T5[10]` open (Coregliano–Parente–Sato, 2019); `T5[1..3]` unpublished | Inline `N=6` Pure Lean 4 proofs (`T5=5/16`, `T9=15/128`, `T4, R5, T11, K4-`) + Fredholm witness JSON in [`tournament-inducibility/`](proofs/world-records/tournament-inducibility/) + complete `267`-module $N=7$ tarball & $N=8$ cert in [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0) | [`08`](papers/08_tournament5_inducibility_obstruction.md) |
| **Sidon Set Constant $C_{5a}$**<br>(Erdős #30, Hou–Zhao framework) | **$\sqrt{ab} < 0.942809048611$** (`n=4096, L=12`, `63.96×` smaller gap above $2\sqrt{2}/3$) + universal all-$n$ covering theorem | `0.942809491152*` (`[Var26]`); `0.94304` (`[COT26]`) | Lean 4.33.1 proof [`Sidon_C5a_ExactBarrier.lean`](proofs/world-records/sidon-c5a-erdos30/Sidon_C5a_ExactBarrier.lean) + `98,305`-check exact 256-bit integer cert · submitted as [`teorth/optimizationproblems#426`](https://github.com/teorth/optimizationproblems/pull/426) | [`03`](papers/03_sidon_c5a_and_sarkozy_c4b.md) |
| **Furstenberg–Sárközy $C_{4b}$**<br>(Naslund CRT framework) | **$C_{4b} \ge 0.7580758319355759$** (`+1.347e-10` refinement, zero-slack 31-state binary automaton + rescaled $215^6, 437^6$ codes) | `0.7580758318008816` (`[Nas2026b]`) | Lean 4.33.1 proof [`Sarkozy_C4b_WorldRecord.lean`](proofs/world-records/sarkozy-c4b/Sarkozy_C4b_WorldRecord.lean) + `9/9` pass on unmodified `[Nas2026b]` stdlib exact rational verifiers · submitted as [`teorth/optimizationproblems#427`](https://github.com/teorth/optimizationproblems/pull/427) | [`03`](papers/03_sidon_c5a_and_sarkozy_c4b.md) |
| **Reduced-Round SHA-256**<br>FIPS 180-4 & ARX Bounds | Pure Lean 4 FIPS 180-4 kernel + `18`-rd preimage, `21`-rd full collision, `24`-rd SFS collision + Lipmaa–Moriai/ARX soundness (`64`-rd single-trail LB `weight ≥ 135`) | Reduced-round formalization (full 64-round SHA-256 unbroken) | **3 Pure Lean 4 `Init` modules** (`50 KB`, `[propext, Quot.sound]` only) inline in [`sha256-arx-bounds/`](proofs/world-records/sha256-arx-bounds/) | [`09`](papers/09_sha256_reduced_arx_lean4.md) |

---

## 2. Formal Proofs of Open Conjectures & Structural Reductions (`google-deepmind/formal-conjectures`)

### Uncontested Open Targets (`proofs/open-conjectures/`)
1. **`Green84.green_84.variants.ultraflat_mod`** ([`.lean`](proofs/open-conjectures/Green84.green_84.variants.ultraflat_mod.lean), [note](papers/06_green84_ultraflat_mod_katz_lean4.md)): `3,333`-line self-contained Lean 4.33.1 proof of Ben Green's Open Problem #84 via Katz's degree-3 character-sum bound (Stepanov–Schmidt Hasse derivatives + `ℂ[X]` Euler product, zero `PowerSeries`), proving $Q = \{p^3 - 1 \mid p \text{ prime}\}$ admits $|A_q| = p \sim q^{1/3}$ with $|\widehat{1_{A_q}}(r)| \le 2\sqrt{p} \le 3 q^{1/6}$.
2. **`Green35.green_35.lower`** ([`.lean`](proofs/open-conjectures/Green35_green_35_lower.lean)): Fourier-free direct `ℝ≥0∞` variational $L^2$ dual certificate (`M = 128`) proving $c(2) \ge \sqrt{1143/2000} > \sqrt{4/7}$ (`11.7 s`). *Caveat: stronger non-formalized bounds exist in literature (Martin–O'Bryant 2007, White 2022, Rechnitzer 2026) and `formal-conjectures` has metadata-only PR `#8254`.*
3. **`Erdos36.erdos_36.variants.upper`** ([`.lean`](proofs/open-conjectures/Erdos36.erdos_36.variants.upper.lean)): Elementary finite-sum 4th-moment proof (`K = 140`) giving $\limsup M(N)/N \le 2380756799/6250000000 = 0.380921087840$ (beating Haugland 2022 & AlphaEvolve 2025; *not* a new raw numerical record vs `optimizationproblems` `0.3808585504` / PR `#419`).
4. **`Erdos36.erdos_36.variants.lower`** ([`.lean`](proofs/open-conjectures/Erdos36.erdos_36.variants.lower.lean) + [`Erdos36Lower/`](proofs/open-conjectures/Erdos36Lower/)): Elementary finite-$N$ discrete Fourier + 13-box dual LP proof (zero `MeasureTheory`, all `157` cert checks by `rfl`) giving $\liminf M(N)/N \ge 19/50 = 0.38$ (beating White 2022 `0.379005`; matches the formal `0.3800` threshold of `optimizationproblems` PR `#420` using 13 boxes vs 28, below PR `#420`'s unformalized `0.38059*`).
5. **Earlier Formal Resolutions (`proofs/open-conjectures/earlier-formal-resolutions/`):** `VCDimConvex` (sharp `k = 2` in all $\mathbb{R}^{n+1}$), `OeisA92243.conjecture1` (`n = 261,150`), `OeisA234360.conjecture_4` disproof (`n = 3998`), `TxGraffiti` #3 disproof (`Arxiv/2507.17780/3`), `OeisA189286`, and `OeisA241898` (four squares; prior literature noted in file).
6. **Seven Independent OEIS Formal Proofs/Disproofs (`proofs/open-conjectures/`):** `OeisA46969.conjecture1`, `OeisA60841.conjecture1`, `OeisA357513.general_supercongruence`, `OeisA86766.conjecture2` (including Pure Init `[propext, Quot.sound]` proof), `OeisA189409.conjecture_1`, `OeisA208425.conjecture_2`, `OeisA208425.conjecture_3` (*concurrent independent formalizations appeared during the same window; see [note 05](papers/05_formal_open_conjectures_notes.md)*).
7. **Seven Structural Reductions (`proofs/reductions/`):** `OeisA280864`, `OeisA4290`, `OeisA215926 ↔ AlmostPerfectNumbers`, `OeisA108866`, `SierpinskiNumber` (`271129` + `78557`), `OeisA217785`, and `Erdos686` ($k \in \{2, 4\}$).

---

## 3. Local Verification Commands (Zero Third-Party Python Dependencies)

### Static Lean 4 Hygiene Check (`0` sorry / admit / native_decide / custom axiom)
```bash
python verify/lean_hygiene_audit.py --root .
```

### Standalone Pure Lean 4 `Init` Proofs (Zero Mathlib Required — Lean `v4.33.1`)
```bash
# C_89b (K_5 Ramsey multiplicity < 0.001648779435)
lean --threads=1 --memory=1100 proofs/world-records/erdos-c89b-k5-ramsey/Erdos_C89b_Breakthrough.lean

# Binary & Ternary Sidon Sets (all 7 files, [propext] only)
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_17_K288_Direct.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_19_K555.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_21_K1078.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_23_K2119.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_25_K4188.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F3_9_K92_R2.lean

# Rödl (1986) & OeisA86766 Pure Init
lean --threads=1 --memory=1100 proofs/world-records/turan-k43/TuranK43_Stability_Rodl1986.lean
lean --threads=1 --memory=1100 proofs/open-conjectures/OeisA86766.conjecture2_pure_init.lean
```

### Full Sharded Pure-Init Archives ([Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0))
Download `F3_Rank333_GE20_ZeroHyp_165modules.tar.gz` (`6.7 MB`, all `165` modules for $R_{\mathbb{F}_3}(\langle 3,3,3 \rangle) \ge 20$), `TuranK43_N6_Razborov_98modules.tar.gz` (`0.3 MB`), or `Tourn5_N7_Uncond_267modules.tar.gz` (`2.1 MB`) from [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0) and compile in topological dependency order using Lean 4 alone (`0` Mathlib).

### Mathlib-Dependent Proofs
```bash
python verify/verify_all_lean.py --mathlib-root /path/to/formal-conjectures --threads 1 --memory 1100
```

---

## 4. Explicit Scope Boundaries & Caveats

1. **$R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle)$:** Exact rank remains open in $\{20, 21, 22, 23\}$.
2. **Turán $\pi(K_4^{(3)})$:** Conjecture $5/9$ remains open. The $N = 7$ (`0.5577721167`) and $N = 8$ cone (`0.5577721045`) certificates and $N = 8$ Fredholm witness are verified in exact integer / `Fraction` arithmetic (full Lean 4 formalization extends through $N = 6$ Razborov `< 0.561666`).
3. **$C_{5a}$ & $C_{4b}$:** Translating the $C_{5a}$ covering certificate relies on `[HZ26, Lemma 2.1]`, and the `98,305` finite inequalities at $n = 4096$ are checked in exact 256-bit integer arithmetic (universal all-$n$ identities and final bound comparison are in Lean 4). For $C_{4b}$, the two large odd DAGs (`q215`, `q437`) are checked by `[Nas2026b]`'s unmodified stdlib exact rational verifiers while the binary automaton, Paley chains, `log`/`rpow` kernel, and global budget are in Lean 4.
4. **Permutation Codes ($S_8$):** $A_C(6, 3) \le 37$ is fully Lean-4 verified (`102` modules inline); $P_K(8, 14) \le 17$ and $P_K(8, 13) \le 23$ are exact zero-float SDP certificates not yet compiled in Lean 4.
5. **5-Vertex Tournaments:** $I(T_5[10]) = 3/20$ remains open; Lean 4 certificates check exact `LDL^T` slack inequalities over `CoreKernel`.
6. **SHA-256:** Strictly reduced-round (`16`–`24` of `64` rounds) and single-trail differential bounds; full 64-round SHA-256 is unaffected.
7. **Formal Conjectures:** `Green35` and `Erdos36` solve open `formal-conjectures` targets while stronger unformalized bounds exist in informal/optimization literature; the 7 OEIS proofs had concurrent independent formalizations during the same window.

---

## Citation

See [`CITATION.cff`](CITATION.cff).
