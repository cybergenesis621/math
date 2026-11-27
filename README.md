# math — Formally Verified Mathematical Bounds, Certificates & Lean 4 Proofs (**nütz**)

A curated, self-contained public repository of **machine-checked Lean 4 proofs**, **exact rational/integer certificates**, **arXiv-ready mathematical notes**, and **standalone verification scripts** discovered and formally verified with **nütz** ([`@cybergenesis621`](https://github.com/cybergenesis621)), spanning algebraic complexity, Ramsey theory, harmonic analysis, additive combinatorics, extremal hypergraph theory, coding theory, and number theory.

> **Verification Standard:** Every Lean 4 proof in this repository contains **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms** (`#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`; pure-Init proofs additionally require **zero Mathlib**). Every limitation, open gap, or concurrent external priority status is documented plainly alongside each result.

---

## Verified Scoreboard

### 1. World Records & Frontier Structural Results

| Domain & Target | Headline Verified Result | Prior Best / Baseline | Formal & Exact Verification | Write-Up |
| :--- | :--- | :--- | :--- | :--- |
| **Algebraic Complexity**<br>$R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle)$ | **$20 \le R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \le 23$** (breaks Bläser's 23-year barrier $19 \to 20$ over $\mathbb{F}_3$) | $\ge 19$ (Bläser 2003) | **Zero-Hypothesis Pure Lean 4 `Init`** (`165/165` modules, `634` orbits, `39,761` C++ replayed constants, dual-kernel audited) · [`algebraic-complexity/`](proofs/world-records/algebraic-complexity/) | [`01_fmm_f3_rank_ge_20_lean4.md`](papers/01_fmm_f3_rank_ge_20_lean4.md) |
| **Ramsey Multiplicity**<br>Erdős (1962) $C_{89b}$ ($K_5$) | **$C_{89b} \le \frac{62996970773869175491}{38208246329257435856896} < 0.001648779435$** (512-part Rank-2 bilinear non-Cayley quartic $C_4$-frustration lift) | `0.001648970526*` (`Pin2026r4`, Python-only) | **100% Standalone Pure Lean 4 `Init`** (`4,964` lines, `1,137` replayed constants, `0` axioms on record inequality, dual-kernel audited) · [`erdos-c89b-k5-ramsey/`](proofs/world-records/erdos-c89b-k5-ramsey/) | [`02_erdos_1962_k5_ramsey_c89b.md`](papers/02_erdos_1962_k5_ramsey_c89b.md) |
| **Additive Combinatorics**<br>Sidon Set Constant $C_{5a}$ (Erdős #30) | **$\sqrt{ab} < 0.942809048611$** (`63.96×` tighter gap above $2\sqrt{2}/3$) + **universal all-$n$ exact covering theorem** | `0.942809491152*` (`[Var26]`) | **Lean 4.33.1** universal all-$n$ proof (`10/10` theorems) + exact 256-bit integer cert (`98,305/98,305` checks) · [`sidon-c5a-erdos30/`](proofs/world-records/sidon-c5a-erdos30/) | [`03_sidon_c5a_and_sarkozy_c4b.md`](papers/03_sidon_c5a_and_sarkozy_c4b.md) |
| **Additive Combinatorics**<br>Furstenberg–Sárközy $C_{4b}$ | **$C_{4b} \ge 0.7580758319355759$** (`+1.347e-10` gain, zero-slack 31-state binary automaton + zero-loss $215^6, 437^6$ rescaling) | `0.7580758318008816` (`[Nas2026b]`) | **Lean 4.33.1** proof (`1,452` lines, $2^{64}$ fixed-point `Real.log`/`Real.rpow`, `13/13` theorems) + unmodified stdlib rational checks (`9/9` components) · [`sarkozy-c4b/`](proofs/world-records/sarkozy-c4b/) | [`03_sidon_c5a_and_sarkozy_c4b.md`](papers/03_sidon_c5a_and_sarkozy_c4b.md) |
| **Extremal Hypergraphs**<br>Turán (1941) $\pi(K_4^{(3)})$ | **$15.4\text{M}\times$ $N=8$ manifold compression (`649` models, exact rank `32`)** + **first zero-float $N=8$ plain flag-algebra impossibility** (`nnz=75`, 4-digit witness) + **Rödl (1986) Lean 4 proof** | Open ($5/9$ conjecture) | **Standalone Pure Lean 4 `Init`** Rödl (1986) proof (`3.87 s`) + exact integer $N=8$ witness JSON (`14,680` exact `Fraction == 0` checks) · [`turan-k43/`](proofs/world-records/turan-k43/) | [`04_turan_k43_n8_obstruction.md`](papers/04_turan_k43_n8_obstruction.md) |
| **Coding Theory**<br>Permutation Codes $A_C(6,3)$ & $S_8$ Kendall-$\tau$ | **$A_C(6,3) \le 37$** (`-3` vs `40`); **$P_K(8,14) \le 17$** (`-8` vs `25`); **$P_K(8,13) \le 23$** (`-9` vs `32`) | `40` (`arXiv:2611.14819v1`); `25`, `32` (Parvaresh 2025) | **End-to-End Pure Lean 4 `Init`** for $A_C(6,3) \le 37$ (`102` modules, zero `IsGramPSD`) + zero-float exact $S_8$ SDP certs · [`permutation-codes/`](proofs/world-records/permutation-codes/) | [`permutation-codes/README.md`](proofs/world-records/permutation-codes/README.md) |

### 2. Eleven Kernel-Verified Formal Conjecture Proofs (`proofs/open-conjectures/`)

- **Four Uncontested Open Targets from `google-deepmind/formal-conjectures`:**
  1. **`Green84.green_84.variants.ultraflat_mod`** ([`Green84.green_84.variants.ultraflat_mod.lean`](proofs/open-conjectures/Green84.green_84.variants.ultraflat_mod.lean), [`06_green84_ultraflat_mod_katz_lean4.md`](papers/06_green84_ultraflat_mod_katz_lean4.md)): Complete `3,333`-line first-principles Lean 4.33.1 proof of Ben Green's Open Problem #84 via Katz's degree-3 character-sum bound (characteristic-independent Stepanov–Schmidt Hasse derivatives + finite-modulus `ℂ[X]` Euler product, zero `PowerSeries`), proving $Q = \{p^3 - 1 \mid p \text{ prime}\}$ admits $|A_q| = p \sim q^{1/3}$ with $|\widehat{1_{A_q}}(r)| \le 2\sqrt{p} \le 3 q^{1/6}$ (`0` errors, axioms `[propext, Classical.choice, Quot.sound]`).
  2. **`Green35.green_35.lower`** ([`Green35_green_35_lower.lean`](proofs/open-conjectures/Green35_green_35_lower.lean)): Fourier-free direct `ℝ≥0∞` variational $L^2$ dual certificate (`M = 128`, `h = 1/256`, base-$2^{32}$ Kronecker packing) proving $c(2) \ge \sqrt{1143/2000} > \sqrt{4/7}$ (`11.7 s`, `1092.9 MB` PeakWS). *Honest note: world-first Lean 4 formalization; stronger unformalized bounds exist in informal literature (Martin–O'Bryant 2007, White 2022/2023, Rechnitzer 2026) and `formal-conjectures` has a metadata-only PR `#8254` with zero Lean proof.*
  3. **`Erdos36.erdos_36.variants.upper`** ([`Erdos36.erdos_36.variants.upper.lean`](proofs/open-conjectures/Erdos36.erdos_36.variants.upper.lean)): Elementary finite-sum 4th-moment probabilistic proof (zero `MeasureTheory`, zero `Real.exp`) establishing $\limsup M(N)/N \le 2380756799/6250000000 = 0.380921087840$ (`K = 140`, `D = 50000`), strictly beating Haugland (2022) `0.380926853433087` and AlphaEvolve (2025) `0.380924`. *Honest note: not a new raw numerical world record vs `teorth/optimizationproblems` `main` (`0.3808585504`, Atris 2026) or open PR `#419` (`0.3808556354*`).*
  4. **`Erdos36.erdos_36.variants.lower`** ([`Erdos36.erdos_36.variants.lower.lean`](proofs/open-conjectures/Erdos36.erdos_36.variants.lower.lean) + 12 modular units in [`Erdos36Lower/`](proofs/open-conjectures/Erdos36Lower/)): Elementary finite-$N$ discrete Fourier + $C^2$ chord-trapezoid + 13-box exact integer dual LP proof (zero `MeasureTheory`; all `157` checks by pure-Init `rfl`) establishing $\liminf M(N)/N \ge 19/50 = 0.38$ (raw min-box `0.38008123...`), strictly beating White (2022) `0.379005`. *Honest note: beats every merged lower bound on `optimizationproblems` `main`, matches the formal `0.3800` threshold of same-day open PR `#420` (13 boxes vs 28 boxes), and remains below PR `#420`'s unformalized `0.38059*` claim.*
- **Seven Independent Kernel-Verified OEIS Conjecture Proofs & Disproofs:** `OeisA46969.conjecture1`, `OeisA60841.conjecture1`, `OeisA357513.general_supercongruence`, `OeisA86766.conjecture2` (both Mathlib and zero-`Classical.choice` Pure Init!), `OeisA189409.conjecture_1`, `OeisA208425.conjecture_2`, and `OeisA208425.conjecture_3`. *(Honest priority note: concurrent independent formalizations appeared publicly during the same window; see [`papers/05_formal_open_conjectures_notes.md`](papers/05_formal_open_conjectures_notes.md).)*

### 3. Seven Structural Reductions (`proofs/reductions/`)

`OeisA280864` Cup-of-Coffee theory & reduction, `OeisA4290` repunit formula & reduction, `OeisA215926 ↔ AlmostPerfectNumbers`, `OeisA108866` prime direction, `SierpinskiNumber` membership (`271129` + `78557`), `OeisA217785` structural reduction, and `Erdos686` $k \in \{2, 4\}$ impossibility lemmas.

---

## Quick 1-Command Local Verification

All verification scripts in [`verify/`](verify/) use **pure Python standard library only** (`0` third-party dependencies).

### 1. Static Lean 4 Hygiene Audit (`0` sorry / admit / native_decide / custom axiom)
```bash
python verify/lean_hygiene_audit.py --root .
```

### 2. Pure Lean 4 `Init` Proofs (Zero Mathlib Needed)
Requires only Lean 4 (tested on Lean `v4.33.1`):
```bash
python verify/verify_all_lean.py --mode pure_init --threads 1 --memory 1100
```
Or verify any single standalone pure-Init proof directly:
```bash
lean --threads=1 --memory=1100 proofs/world-records/erdos-c89b-k5-ramsey/Erdos_C89b_Breakthrough.lean
lean --threads=1 --memory=1100 proofs/world-records/turan-k43/TuranK43_Stability_Rodl1986.lean
lean --threads=1 --memory=1100 proofs/open-conjectures/OeisA86766.conjecture2_pure_init.lean
```

### 3. Full Standalone Suite (Pure Init + Modular `Erdos36Lower` + Lean 4.33.1 / Mathlib Proofs)
Point `--mathlib-root` at a prebuilt `formal-conjectures` / Mathlib checkout (accessed strictly read-only):
```bash
python verify/verify_all_lean.py --mathlib-root /path/to/formal-conjectures --threads 1 --memory 1100
```

---

## Explicit Caveats & Open Boundaries

1. **$R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle)$:** Exact rank remains open in $\{20, 21, 22, 23\}$; only the top-level theorem and complete 165-module SHA-256 manifest are stored inline here (full ~75 MB shard archive packaged separately).
2. **$C_{89b}$:** Exact constant remains open in $[0.001524, 0.001648779435]$.
3. **$C_{5a}$:** Converting the verified covering certificate into $C_{5a} \le \sqrt{ab}$ depends on `[HZ26, Lemma 2.1]`; the 98,305 finite inequalities for $n = 4096, L = 12$ are checked in exact 256-bit integer arithmetic while the universal all-$n$ covering theorem and final comparison are Lean-4 verified. $2\sqrt{2}/3$ is a method barrier, not a lower bound on $C_{5a}$.
4. **$C_{4b}$:** Precision micro-gain ($+1.347 \times 10^{-10}$) inside `[Nas2026a/b]`'s CRT framework; the two large odd DAGs (`q215`, `q437`) are verified by `[Nas2026b]`'s unmodified stdlib exact rational verifiers while the `log`/`rpow` evaluator, 31-state binary automaton, Paley chains, and global budget are Lean-4 verified.
5. **Turán $\pi(K_4^{(3)})$:** Conjecture $5/9$ remains open; clearing the linear Fredholm wall at $N = 8$ does not prove conic PSD feasibility; the 75-entry $N = 8$ witness is verified in exact Python integer arithmetic.
6. **$S_8$ Permutation Codes:** $P_K(8, 14) \le 17$ and $P_K(8, 13) \le 23$ are exact zero-float certified (not yet Lean-compiled); $A_C(6, 3) \le 37$ is 100% Lean-4 verified (102-module shard archive packaged separately).
7. **Green #84, Green #35 & Erdős #36:** All four Lean 4.33.1 proofs solve targets marked `@[category research open]` in `google-deepmind/formal-conjectures` with zero prior merged formal proofs. Stronger unformalized bounds exist in the informal/optimization literature for `Green35` (Martin–O'Bryant 2007 / White 2022 / Rechnitzer 2026 + metadata-only FC PR `#8254`) and `Erdos36` (upper vs Atris 2026 / PR `#419`; lower `0.38` vs PR `#420`'s unformalized `0.38059*`).
8. **OEIS Conjectures:** All seven full OEIS proofs were independently derived while marked open, with concurrent external formalizations appearing publicly during the same window.

---

## Citation

See [`CITATION.cff`](CITATION.cff).
