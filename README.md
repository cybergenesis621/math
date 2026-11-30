# math (`nütz` / `@cybergenesis621`)

[![Verify Lean 4 Proofs & Certificates](https://github.com/cybergenesis621/math/actions/workflows/verify.yml/badge.svg)](https://github.com/cybergenesis621/math/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24609497.svg)](https://doi.org/10.5281/zenodo.24609497)

Formally verified Lean 4 proofs, zero-table exact integer certificates, mathematical notes, and standalone verifiers produced with **nütz** under [`@cybergenesis621`](https://github.com/cybergenesis621).

Every flagship proof and exact certificate below is **independently verified from scratch on GitHub Actions' public `ubuntu-latest` runners** (`.github/workflows/verify.yml`) — zero local trust required:
- **Lean 4.33.1 (`Init` only, zero Mathlib):** `$R_{\mathbb{F}_3}(\langle 3,3,3 \rangle) \ge 20$` (`175/175` modules), `$A_C(6,3) \le 37$` (`105/105` modules), **Erdős #128 $\beta(G) \le \frac{329}{12500} < \frac{27}{1024}$** (`39/39` modules, all finite $n$), `$C_{89b} < 0.001648779435$`, all `7` binary/ternary Sidon set proofs (`[propext]` only), Turán $N=5$ & Rödl (1986), 5-vertex tournament $N=6$ proofs, and reduced-round SHA-256 (`0` `sorry`, `0` `admit`, `0` `native_decide`, standard axioms only).
- **Exact Mathlib Statement Bridge (`Lean 4.33.1` + Mathlib):** [`F3_Rank333_TextbookBridge.lean`](proofs/world-records/algebraic-complexity/F3_Rank333_TextbookBridge.lean) proves exact `↔` equivalence between `Nutz.F3Substitution.HasBilinearRankLe fullM3 r` and textbook Mathlib `Matrix (Fin 3) (Fin 3) (ZMod 3)` (`A * B`).
- **Zero-Table Exact `__int128` C99 (`gcc -O3` in CI):** [`verify/verify_turan_n7_all_models.c`](verify/verify_turan_n7_all_models.c) enumerates all `23` canonical 5-graphs & `964` canonical 6-graphs from scratch and exhaustively certifies **all `1,295,600` non-isomorphic $K_4^{(3)}$-free 7-graphs** (`2,896,601` min-degree extensions, `0` violations, bit-exact `max_C7 = 539744921842476960`) in **`~13 s`**.
- **Exhaustive Raw Sidon & Linear-Code Verification (Python stdlib in CI):** [`verify/verify_sidon_codes.py`](verify/verify_sidon_codes.py) re-checks all **`11,787,165` raw binary pairwise XORs**, all **`4,278` ternary $\mathbb{F}_3^9$ sums**, and exact $\mathbb{F}_2$/$\mathbb{F}_3$ parity-check matrix ranks for all **`10` binary linear codes** in **`< 1 s`**.

*(Supporting formalizations — including Ben Green #84 via Katz's character-sum bound (`open-math-agents#5158`, merged), $C_{5a}$ (`teorth/optimizationproblems#426`, merged), $C_{4b}$ (`#427`, merged), `Green35`, `Erdos36`, reduced-round SHA-256, earlier formal resolutions, OEIS formalizations (`#5213`, `#5238`, merged), and structural reductions — are cataloged separately in [`FORMALIZATIONS.md`](FORMALIZATIONS.md).)*

---

## 1. Seven Flagship Results

| # | Open Problem | Verified Result | Prior Literature Reference | Independent Verification & Artifacts | Paper |
|---:|:---|:---|:---|:---|:---|
| **1** | **Matrix Multiplication Rank**<br>$R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle)$ | **$R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20$** (and non-vacuous bracket $20 \le R_{\mathbb{F}_3} \le 23$) | $\ge 19$ (Bläser, 2003) | **GitHub CI Pure Lean 4 `Init` (`175/175` modules)** from [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0) (`F3_Rank333_GE20_ZeroHyp_165modules.tar.gz`) + **Mathlib Textbook Bridge** [`F3_Rank333_TextbookBridge.lean`](proofs/world-records/algebraic-complexity/F3_Rank333_TextbookBridge.lean) on `Matrix (Fin 3) (Fin 3) (ZMod 3)` (`[propext, Classical.choice, Quot.sound]`) | [`01`](papers/01_fmm_f3_rank_ge_20_lean4.md) |
| **2** | **Turán's Tetrahedron Problem**<br>$\pi(K_4^{(3)})$ | **$\pi(K_4^{(3)}) \le \frac{124940954130203}{224000000000000} \approx 0.5577721167$** ($N=7$, zero bootstrap); **$\le 0.5577721045$** ($N=8$ cone); **exact $N=8$ plain flag-algebra impossibility** (`75`-entry 4-digit Fredholm witness) + rank `32` on `649`-model $N=8$ manifold | `0.5577889767` (Jeong et al., `arXiv:2609.27495v2`, 2026); `0.561666` (Razborov, 2010) | **GitHub CI Zero-Table C99 `__int128` Verifier** [`verify_turan_n7_all_models.c`](verify/verify_turan_n7_all_models.c) (`13.5 s`, `0` violations across all `1,295,600` 7-graphs from [`turan_k43_n7_0557772_cert.json`](proofs/world-records/turan-k43/turan_k43_n7_0557772_cert.json)) + Pure Lean 4 `Init` (`N=5`, Rödl 1986 inline; `N=6` Razborov `98`-module tarball in [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0)) | [`04`](papers/04_turan_k43_n8_obstruction.md) |
| **3** | **Binary & Ternary Sidon Sets + Linear Codes**<br>$\mathbb{F}_2^{17,19,21,23,25}$ & $\mathbb{F}_3^9$ | **$\mathbb{F}_2^{17}: 288$** (`+9`), **$\mathbb{F}_2^{19}: 555$** (`+3`), **$\mathbb{F}_2^{21}: 1078$** (`+9`), **$\mathbb{F}_2^{23}: 2119$** (`+7`), **$\mathbb{F}_2^{25}: 4188$** (`+1`) $\Rightarrow$ **10 improved binary linear codes** (`[288,270,6]_2` .. `[4188,4162,6]_2` & `d=5`); **$\mathbb{F}_3^9: 92$** (`+1` vs dual affine cap `91`, `+10` vs HTW `82`) | `279, 552, 1069, 2112, 4187` (Czerwinski–Pott *JCTA* 2026; Redman–Thornburgh `2501.11184`); `91` (`codetables.de` affine section) | **GitHub CI Pure Lean 4 `by decide`** (`7` standalone files in [`binary-ternary-sidon/`](proofs/world-records/binary-ternary-sidon/), **`[propext]` only**) + **GitHub CI raw XOR/rank audit** [`verify_sidon_codes.py`](verify/verify_sidon_codes.py) (`11.79M` pairs) + **Magma & parity-check exports** in [`code_exports/`](proofs/world-records/binary-ternary-sidon/code_exports/) | [`07`](papers/07_binary_ternary_sidon_records.md) |
| **4** | **Ramsey Multiplicity of $K_5$**<br>Erdős (1962) $C_{89b}$ | **$C_{89b} \le \frac{62996970773869175491}{38208246329257435856896} < 0.001648779435$** (512-part Rank-2 bilinear non-Cayley lift) | `0.001648970526*` (`Pin2026r4`, Python); `0.001708` (`PPSS2024`) | **GitHub CI Single-File Pure Lean 4 `Init`** [`Erdos_C89b_Breakthrough.lean`](proofs/world-records/erdos-c89b-k5-ramsey/Erdos_C89b_Breakthrough.lean) (`4,964` lines, zero Mathlib) · **merged on `main`** in [`teorth/optimizationproblems#461`](https://github.com/teorth/optimizationproblems/pull/461) (from [`#425`](https://github.com/teorth/optimizationproblems/pull/425)) | [`02`](papers/02_erdos_1962_k5_ramsey_c89b.md) |
| **5** | **Permutation Codes**<br>$A_C(6, 3)$ & $S_8$ Kendall-$\tau$ | **$A_C(6, 3) \le 37$** (`-3`); **$P_K(8, 14) \le 17$** (`-8`); **$P_K(8, 13) \le 23$** (`-9`) | `40` (`arXiv:2611.14819v1`); `25`, `32` (Parvaresh, 2025) | **GitHub CI Pure Lean 4 `Init` (`105/105` modules inline)** for $A_C(6,3) \le 37$ in [`permutation-codes/Cayley_AC_6_3/`](proofs/world-records/permutation-codes/Cayley_AC_6_3/) + exact zero-float $S_8$ SDP certs | [`README`](proofs/world-records/permutation-codes/README.md) |
| **6** | **5-Vertex Tournament Inducibility**<br>$T_5[10]$ & Non-Strong Classes | **$I(T_5[10]) \le 0.1500070498$** ($N=8$, all 6,880 tournaments) + **exact $N=8$ plain flag-algebra impossibility** (`47`-entry Fredholm witness proving plain $N=8$ cannot reach `3/20`); first tight bounds for `T5[1..3]` | `T5[10]` open (Coregliano–Parente–Sato, 2019); `T5[1..3]` unpublished | **GitHub CI Pure Lean 4 `Init`** (`N=6` inline proofs `T5=5/16, T9=15/128, T4, R5, T11, K4-`) + Fredholm witness JSON in [`tournament-inducibility/`](proofs/world-records/tournament-inducibility/) + complete `267`-module $N=7$ tarball & $N=8$ cert in [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0) | [`08`](papers/08_tournament5_inducibility_obstruction.md) |
| **7** | **Erdős Problem #128 (Sparse Half Conjecture)**<br>Triangle-Free Graphs $\beta(G)$ | **$\beta(G) \le \frac{329}{12500} = 0.026320 < \frac{27}{1024}$** unconditionally for **all finite $n \in \mathbb{N}$** (zero $O(1/n)$ error) | `27/1024 = 0.0263671875` asymptotic (Razborov, 2022) | **GitHub CI Pure Lean 4 `Init` (`39/39` modules inline)** in [`erdos128-triangle-free/lean/`](proofs/world-records/erdos128-triangle-free/lean/) (`9,944` lines, zero Mathlib, `[propext, Classical.choice, Quot.sound]`, `beats_razborov_27_1024` zero axioms) | [`10`](papers/10_erdos128_triangle_free_lean4.md) |

---

## 2. One-Command Local Reproduction (Zero Third-Party Dependencies)

```bash
# 1. Static Lean 4 hygiene audit (0 sorry / admit / native_decide / custom axioms)
python3 verify/lean_hygiene_audit.py --root .

# 2. Exhaustive raw verification of all 6 Sidon sets (11,787,165 binary XORs + 4,278 F_3^9 sums) & 10 code ranks (~1 s)
python3 verify/verify_sidon_codes.py

# 3. Exhaustive zero-table exact __int128 verification of Turan pi(K_4^(3)) <= 0.5577721167 across ALL 1,295,600 7-graphs (~13 s)
gcc -O3 -std=c99 -Wall -Wextra verify/verify_turan_n7_all_models.c -o verify_turan_n7
./verify_turan_n7 proofs/world-records/turan-k43/turan_k43_n7_0557772_cert.json

# 4. Exact rational & N=8 structural certificate audit
python3 verify/verify_turan_n7_cert.py

# 5. Standalone Pure Lean 4 Init proofs (zero Mathlib — official leanprover/lean4:v4.33.1)
lean --threads=1 --memory=1100 proofs/world-records/erdos-c89b-k5-ramsey/Erdos_C89b_Breakthrough.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_17_K288_Direct.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F3_9_K92_R2.lean
lean --threads=1 --memory=1100 proofs/world-records/turan-k43/TuranK43_Stability_Rodl1986.lean
```

Full sharded Pure-Init archives (`F3_Rank333_GE20_ZeroHyp_165modules.tar.gz`, `TuranK43_N6_Razborov_98modules.tar.gz`, `Tourn5_N7_Uncond_267modules.tar.gz`) are hosted in [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0) and compiled cleanly with `verify/compile_dag.py` using Lean 4 alone (`0` Mathlib).

---

## 3. Methodology: Compiled `0-LLM` Discovery and Iterative Self-Refinement

Most current work in automated mathematics places a language model inside the inner search loop. A cluster of GPUs samples thousands of candidate derivations, checks them against a verifier, and discards nearly all of them. When a proof is found, the compute is spent and nothing carries forward; the next open problem begins from scratch with the same token cost, the same hardware footprint, and the same stochastic search.

**`nütz`**—developed and directed by [`@cybergenesis621`](https://github.com/cybergenesis621)—separates mathematical architecture from mathematical discovery, and compounds its progress in software rather than weights. This repository intentionally publishes **only** the resulting standalone mathematical artifacts (Lean 4 proofs, exact integer/rational certificates, papers, and pure-stdlib/C99 read-only verifiers), never the private search engine itself.

Language models and human intuition are used offline to study a problem's structure, build fast computational falsifiers that eliminate false conjectures in seconds, and compile the surviving mathematical machinery into a standalone native engine. Once compiled, the language model is removed entirely. During search, optimization, and certificate construction, `nütz` executes strictly `0-LLM` on commodity CPU hardware, with zero GPU acceleration and zero runtime token expenditure.

Inside each run, `nütz` improves its own bounds autonomously through a closed counterexample-guided loop. Starting from a minimal relaxation, the engine extracts the sharpest surviving adversarial structure at every step, tests whether it corresponds to a realizable mathematical object or an artifact of the relaxation, and dynamically synthesizes new exact inequalities, cuts, or case splits specifically aimed at eliminating it. Every candidate lemma is audited numerically against exact ground-truth constructions before entering the active solver, allowing the `0-LLM` core to tighten bounds iteratively without human intervention.

Across problems, the workflow compounds monotonically as a growing library of verified software modules. Each new symmetry reduction, falsification oracle, optimization pass, and Lean 4 certificate emitter remains compiled in software—with zero weight updates, zero catastrophic forgetting, and full surgical rollback—so every subsequent frontier inherits the exact machinery earned on earlier ones.

What makes this architecture rigorous is the asymmetry between discovering a proof and checking one. None of the search machinery enters the trusted base. Once `nütz` converges on a bound or construction, all floating-point traces are discarded, an exact integer or rational witness is extracted, and a self-contained Lean 4 proof is emitted. From that point onward, the only judge is the Lean 4 kernel: zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only, verified continuously in public CI, and reproducible on an ordinary laptop.

Every result published in this repository—formal bounds on open Erdős problems, Ramsey multiplicity records, Turán densities, and Sidon constructions merged into community registries such as `teorth/optimizationproblems` and `open-math-agents`—comes out of this workflow. Because the targets are open problems and unbroken quantitative frontiers, benchmark contamination does not apply; no prior proof or construction existed to memorize.

Pure mathematics is simply the cleanest proving ground available, because a single flawed step fails the kernel. Compiling domain structure into a self-refining `0-LLM` discovery engine, and sealing its output inside a formal verifier, turns automated discovery from a recurring runtime inference bill into compounding, auditable software.

### Compute Footprint (Zero-GPU Commodity CPU)

Every flagship result above was discovered and verified on commodity CPU hardware with **`0%` GPU usage** and zero runtime LLM inference:

- **Turán $\pi(K_4^{(3)})$ $N = 7$ exact certificate (`0.5577721167`):** surpassed Jeong et al.'s `13.7 h` (`2`-thread, `2.12 GiB`) record in **`79.2 min` (`10.4×` faster)** on **`1` CPU thread** and **`943 MB` peak RAM**.
- **6 binary/ternary Sidon & 10 linear code records ($\mathbb{F}_2^{17..25}, \mathbb{F}_3^9$):** **`69.5 MB` peak RAM** on `1` CPU thread.
- **Reduced-round SHA-256 (`R=18` preimage, `R=21` full collision, `R=24` SFS collision):** **`< 15 s`** each at **`70.9 MB` peak RAM** on `1` CPU thread.
- **Lean 4 kernel proofs:** every standalone and modular proof compiles cleanly under `--threads=1 --memory=1100` (and is re-executed from scratch on GitHub Actions' public `ubuntu-latest` runners).

Trusting any theorem in this repository requires trusting only Lean 4's kernel and standard exact arithmetic—never `nütz` itself. For independent replays, research collaborations, or applied verification inquiries, open an issue or reach out via [`@cybergenesis621`](https://github.com/cybergenesis621).

---

## 4. Explicit Scope Boundaries & Caveats

1. **$R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle)$:** Exact rank remains open in $\{20, 21, 22, 23\}$.
2. **Turán $\pi(K_4^{(3)})$:** Conjecture $5/9$ remains open. The $N = 7$ (`0.5577721167`) bound is exhaustively verified from scratch over all `1,295,600` 7-graphs in exact `__int128` C99 (`verify/verify_turan_n7_all_models.c`, live in GitHub Actions CI); the $N = 8$ cone (`0.5577721045`) and $N = 8$ Fredholm witness are verified in exact integer / `Fraction` arithmetic; full Lean 4 kernel formalization currently extends through $N = 6$ Razborov (`< 0.561666`).
3. **Binary/Ternary Sidon Sets & Linear Codes:** Markus Grassl's online `codetables.de` tables cover binary linear codes up to $n \le 256$; our 10 binary linear codes span $287 \le n \le 4188$ (matching the Sidon literature of Czerwinski–Pott *JCTA* 2026 & Redman–Thornburgh `2501.11184`). Standard Magma verification scripts & parity-check matrices are exported in [`code_exports/`](proofs/world-records/binary-ternary-sidon/code_exports/).
4. **Permutation Codes ($S_8$):** $A_C(6, 3) \le 37$ is fully Lean-4 verified (`105` modules inline, cloud-verified in CI); $P_K(8, 14) \le 17$ and $P_K(8, 13) \le 23$ are exact zero-float SDP certificates not yet compiled in Lean 4.
5. **5-Vertex Tournaments:** $I(T_5[10]) = 3/20$ remains open; Lean 4 certificates check exact `LDL^T` slack inequalities over `CoreKernel`.
6. **Erdős Problem #128 ($\beta(G)$):** Conjecture $1/50 = 0.02$ remains open; our `39`-module Pure Lean 4 proof establishes the unconditional all-$n$ bound $\beta(G) \le 329/12500 = 0.02632 < 27/1024$ (`|S| ≥ ⌊n/2⌋`, zero $O(1/n)$ error).
7. **Supporting Formalizations:** See [`FORMALIZATIONS.md`](FORMALIZATIONS.md) for full caveats on `C_5a`, `C_4b`, `Green84`, `Green35`, `Erdos36`, SHA-256, and the 7 OEIS entries with concurrent independent formalizations.

---

## Citation

Archived permanently on Zenodo under DOI **[`10.5281/zenodo.24609497`](https://doi.org/10.5281/zenodo.24609497)** — see [`CITATION.cff`](CITATION.cff) for structured citation metadata.
