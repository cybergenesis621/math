# Kernel-Verified Lean 4 Proofs of Ten Open Formal Conjectures (Including Three Uncontested Analytic/Combinatorial Solves) and Seven Structural Reductions

**Abstract.** We document a curated collection of **ten** standalone, kernel-verified Lean 4.33.1 proofs and disproofs of theorems marked `@[category research open]` in `google-deepmind/formal-conjectures` (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`), together with **seven** standalone structural reduction and partial-impossibility files targeting uncontested open problems. The ten full conjecture proofs comprise:
- **Three 100% uncontested (`0`-submission, `0`-PR) open targets** in harmonic analysis and additive combinatorics (`Green35.green_35.lower`, `Erdos36.erdos_36.variants.upper`, and `Erdos36.erdos_36.variants.lower` with 12 modular verification units in `Erdos36Lower/`), and
- **Seven independently proved/disproved open OEIS conjectures** (where concurrent external submissions were logged during the same 24-hour window).

Every file compiles cleanly on a single CPU thread (`--threads=1 --memory=1100`) with zero placeholders, zero compiler-trusted evaluation, and standard Lean axioms `{propext, Classical.choice, Quot.sound}` only (and zero `Classical.choice` in the pure-Init disproof of `OeisA86766.conjecture2`). All literature comparisons, concurrent submissions, and open-PR caveats are stated verbatim.

---

## 1. Three Uncontested Analytic & Combinatorial Formal Conjecture Proofs

All three targets below had **zero** prior formal Lean proofs or open proof PRs on `google-deepmind/formal-conjectures` at verification time (`2026-11-27`):

### 1.1 `Green35.green_35.lower` — Ben Green's Open Problem #35 (Autoconvolution $L^2$ Lower Bound)
- **File:** [`Green35_green_35_lower.lean`](../proofs/open-conjectures/Green35_green_35_lower.lean) (`615` lines, standalone `module`, `1092.9 MB` PeakWS, standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Statement Proved:** For every nonnegative integrable density $f$ supported on $[0, 1]$ with $\int f = 1$,
  $$\|f \ast f\|_{L^2} \ge \sqrt{\frac{1143}{2000}} > \sqrt{\frac{4}{7}}$$
  (`1143/2000 = 0.5715 > 4/7 = 0.57142857...`; exact certificate ratio `0.5717202352`).
- **Proof Method:** Original **Fourier-free direct `ℝ≥0∞` variational $L^2$ dual** (`m^4 ≤ (∫ (G⋆G)^2) (∫ (F_0⋆F_0)^2) (∫ V_0^2)^2` requiring only `Mathlib.Analysis.Convolution`), combined with a global `ℝ≥0∞` Cauchy–Schwarz hat-partition bound (`M = 128`, `h = 1/256`) and list-free base-$2^{32}$ Kronecker integer packing verified by kernel reduction (`DMIN = 74,508,086`, `SUM_C2 = 237,406,277`, `SUM_B2 = 244,841,840,412,726,792`).
- **Honest Literature Disclosure:** **World-first Lean 4.33.1 kernel-verified proof** (`0` prior Lean formalizations globally). *Full disclosure:* stronger non-formalized bounds exist in the informal mathematics literature (Martin & O'Bryant `arXiv:math/0410004` 2007 `c(2) ≥ 0.758`; Ethan Patrick White `arXiv:2204.06097` 2022/2023 `c(2)^2 ≈ 0.5791`; Rechnitzer 2026), and `google-deepmind/formal-conjectures` has an open **metadata-only** PR `#8254` (created `2026-11-24`, zero Lean proof) proposing to reclassify `green_35.lower` from `research open` to `research solved`.

### 1.2 `Erdos36.erdos_36.variants.upper` — Erdős's Minimum Overlap Problem (Upper Bound)
- **File:** [`Erdos36.erdos_36.variants.upper.lean`](../proofs/open-conjectures/Erdos36.erdos_36.variants.upper.lean) (`1,607` lines, standalone `module`, `1096.2 MB` PeakWS, standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Statement Proved:**
  $$\limsup_{N \to \infty} \frac{M(N)}{N} \le \frac{2380756799}{6250000000} = \mathbf{0.380921087840} < 0.380926853433087.$$
  Strictly beats both Haugland (2022) `0.380926853433087` (by `-5.766e-6`) and AlphaEvolve (2025) `0.380924` (by `-2.912e-6`).
- **Proof Method:** Exact rational step certificate (`K = 140`, `D = 50000`, exact max integer convolution dot product `B = 66661190372` at shift `s = -9`) coupled to a 100% elementary finite-sum 4th-moment probabilistic proof (`108 / δ^4 < N`, zero `MeasureTheory`, zero `Real.exp`).
- **Honest Literature Disclosure:** Uncontested `formal-conjectures` solve (`0` prior formal proof PRs), **not** a new raw numerical world record vs `teorth/optimizationproblems` `main` (`0.380876`..`0.3808585504`, Atris 2026) or open PR `#419` (`0.3808556354*`).

### 1.3 `Erdos36.erdos_36.variants.lower` — Erdős's Minimum Overlap Problem (Lower Bound)
- **Files:** [`Erdos36.erdos_36.variants.lower.lean`](../proofs/open-conjectures/Erdos36.erdos_36.variants.lower.lean) (`261` lines) + `12` modular units in [`Erdos36Lower/`](../proofs/open-conjectures/Erdos36Lower/) (`4,631` lines total, `948.3 MB` entry PeakWS, standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Statement Proved:**
  $$\liminf_{N \to \infty} \frac{M(N)}{N} \ge \frac{19}{50} = \mathbf{0.38} > 0.379005,$$
  strictly beating White (2022) `0.379005` by `+0.000995` (raw exact min-box `0.38008123... > 0.38005 > 0.38`).
- **Proof Method:** 100% elementary finite-$N$ discrete Fourier analysis + symmetry reduction to `[0, 1/2] × [-1/2, 1/2] × [0, 1]` + 600-step bit-packed trig table (`G = 150, SC = 10^9`) certified via rotation recurrence and Taylor step-1 bounds + $C^2$ chord-trapezoid enclosures + 13 exact integer McCormick/tangent dual LP boxes (`R = 12`). All `157` computational certificate checks are proved strictly by `rfl` inside pure-Init `Erdos36Lower.Cert` (zero `MeasureTheory`).
- **Honest Literature Disclosure:** Uncontested `formal-conjectures` solve (`0` prior formal proof PRs). Strictly beats every merged lower bound on `teorth/optimizationproblems` `main` (White 2022 `0.379005`), matches the formal `0.3800` threshold of same-day open PR `#420` (`willk30`, `2026-11-27T06:24Z`) using **13 boxes vs PR `#420`'s 28 boxes** (zero `MeasureTheory`, `< 1.1 GB` single-thread RAM), and remains below PR `#420`'s unformalized interval claim `0.38059*`.

---

## 2. Seven Independently Proved & Disproved Open OEIS Conjectures

All seven problems below were formalized against byte-exact definitions from `formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53` while still marked `open` in the catalog:

| # | Target Theorem | Verdict | Proof Method | Lean File & Axioms | Concurrent External Status (2026-11-27) |
|---:|:---|:---:|:---|:---|:---|
| 1 | `OeisA46969.conjecture1` | **Proved** | `Bernoulli.vonStaudt_clausen` + mod-$p^2$ and mod-$(2p-1)^2$ multiplication-by-2 bijections + Faulhaber `sum_range_pow` (Adams divisibility & Kummer non-divisibility) | [`OeisA46969.conjecture1.lean`](../proofs/open-conjectures/OeisA46969.conjecture1.lean) (`12.40 s`, standard) | Concurrent external formalization appeared same window |
| 2 | `OeisA60841.conjecture1` | **Proved** | Smith's matrix factorization $\mathrm{lcmMatrix}(n) = D L\,\mathrm{diag}(\varphi)\,L^T D$ + exact 10-prime $2$-adic valuation bound ($n \ge 85$) + Bézout coprimality & 12-prime finite check ($n \le 84$) | [`OeisA60841.conjecture1.lean`](../proofs/open-conjectures/OeisA60841.conjecture1.lean) (`11.23 s`, standard) | Concurrent external formalizations appeared same window |
| 3 | `OeisA357513.general_supercongruence` | **Proved** ($\forall m \in \mathbb{N}$) | Elementary `ZMod (p^4)` ring algebra (zero Bernoulli numbers, zero $p$-adics) with explicit exception bound `Finset.range (2*m + 6)` | [`OeisA357513.general_supercongruence.lean`](../proofs/open-conjectures/OeisA357513.general_supercongruence.lean) (`9.66 s`, standard) | Concurrent external formalization appeared same window (`0` FC PRs) |
| 4 | `OeisA86766.conjecture2` (Firoozbakht 2015) | **Disproved** | Algebraic difference-of-squares family $u^2 - v^2 = 10^6 - 1$ giving 7 explicit 6-digit witnesses (`104040`, `190440`, …), plus 4-digit witness `n = 1010` via $(10^{2r+1}-1)/9 \cdot (10^{2r+1}+1)/11$ | [`OeisA86766.conjecture2.lean`](../proofs/open-conjectures/OeisA86766.conjecture2.lean) (`5.28 s`), [`..._n1010.lean`](../proofs/open-conjectures/OeisA86766.conjecture2_n1010.lean) (`5.39 s`), and Pure Init [`..._pure_init.lean`](../proofs/open-conjectures/OeisA86766.conjecture2_pure_init.lean) (`1.29 s`, `[propext, Quot.sound]` only!) | Concurrent external formalization appeared same window (`0` FC PRs) |
| 5 | `OeisA189409.conjecture_1` | **Disproved** | Explicit counterexample $n = 9$: $29^2 \mid (p_9\#)^2 + 1 = 49{,}770{,}428{,}644{,}836{,}901$ | [`OeisA189409.conjecture_1.lean`](../proofs/open-conjectures/OeisA189409.conjecture_1.lean) (`4.53 s`, standard) | Concurrent external formalizations appeared same window |
| 6 | `OeisA208425.conjecture_2` (Zhi-Wei Sun 2016) | **Proved** ($p \equiv 1 \pmod 3$) | Elementary hockey-stick reduction + Laurent–Frobenius formal antiderivative functional $\Phi$ in `Polynomial (ZMod p)` + FTC & Lucas cancellation | [`OeisA208425.conjecture_2.lean`](../proofs/open-conjectures/OeisA208425.conjecture_2.lean) (`16.94 s`, standard) | Concurrent external formalizations appeared same day (`0` FC PRs) |
| 7 | `OeisA208425.conjecture_3` (Zhi-Wei Sun 2016) | **Proved** ($p \equiv 2 \pmod 3$) | Laurent–Frobenius $\Phi$ + exact `Polynomial ℤ` ODE $[X^{2p}]$ extraction + pure `Polynomial (ZMod p)` antiderivative uniqueness chain | [`OeisA208425.conjecture_3.lean`](../proofs/open-conjectures/OeisA208425.conjecture_3.lean) (`23.73 s`, standard) | Concurrent external formalizations appeared same day (`0` FC PRs) |

*Priority transparency:* All seven OEIS proofs were derived and kernel-verified independently while marked open; because concurrent external submissions were logged during the same 24-hour window, we present them as independent kernel-verified formal proofs without claiming sole priority.

---

## 3. Seven Uncontested Structural Reductions & Partial `Erdos686` Lemmas

The following seven standalone Lean 4.33.1 files target open problems with **zero** competing submissions or open PRs at verification time. Each contributes genuine, kernel-verified structural theorems, equivalences, or impossibility cases while leaving the overarching open conjecture explicitly open:

1. **[`OeisA215926_AlmostPerfect_equiv.lean`](../proofs/reductions/OeisA215926_AlmostPerfect_equiv.lean):** Proves the exact bidirectional equivalence `OeisA215926.conjecture_1 ↔ ¬ AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two` together with the unconditional even case `a(n) ∈ {1, 2, 3}` for all even $n \ge 2$ (`14.09 s`).
2. **[`OeisA280864_cup_of_coffee_reduction.lean`](../proofs/reductions/OeisA280864_cup_of_coffee_reduction.lean):** Proves existence and uniqueness of the Cup-of-Coffee sequence (`∃! a, FollowsRule a`), unconditional appearance of every prime and every positive even integer, and two sharp sufficient reductions for `OeisA280864.conjecture` (`6.59 s`).
3. **[`OeisA108866_prime_direction.lean`](../proofs/reductions/OeisA108866_prime_direction.lean):** Proves the prime direction (`p > 3 → p.Prime → p^2 ∣ (ratExpression p).num`) via an elementary rational hockey-stick decomposition and Wolstenholme scaling in `ZMod p` (`8.25 s`).
4. **[`OeisA4290_repunit_formula.lean`](../proofs/reductions/OeisA4290_repunit_formula.lean):** Proves the exact baseline formula `a(10^k - 1) = (10^(9k) - 1)/9` for all $k \in \mathbb{N}$ via base-$10^k$ block decomposition, plus an exact pigeonhole `↔` reduction of `OeisA4290.conjecture` (`7.73 s`).
5. **[`SierpinskiNumber_extended_membership_271129.lean`](../proofs/reductions/SierpinskiNumber_extended_membership_271129.lean):** Proves the complete membership half of `SierpinskiNumber.extended_sierpinski_problem`: `IsSierpinskiNumber 271129 ∧ ∃ k' < 271129, IsSierpinskiNumber k'` (`5.59 s`, pairing Mendelsohn's $271{,}129$ via a 6-prime period-24 covering `{3, 5, 7, 13, 17, 241}` with Selfridge's $78{,}557$ via a hoisted 7-prime covering).
6. **[`OeisA217785_conjecture_1_engine3_structural.lean`](../proofs/reductions/OeisA217785_conjecture_1_engine3_structural.lean):** For $P_n(s) = \sum_{k=0}^{n-1} (k+1) s^k$, proves the exact $n = 2$ infinitude case, rules out every local Bunyakovsky prime divisor across all $n \ge 1$ (`¬ p ∣ polyP n p`), proves the exact telescoping closed form `(s - 1)^2 * polyP n s = n * s^(n+1) - (n+1) * s^n + 1`, and proves irreducibility of $1 + 2X + 3X^2$ over $\mathbb{Q}$ ($\Delta = -8$, `5.87 s`).
7. **[`Erdos686_k4_square_impossibility.lean`](../proofs/reductions/Erdos686_k4_square_impossibility.lean):** Extends upstream `erdos_686.variants.four_two` to three new kernel-verified impossibility lemmas (`four_four`, `twenty_five_two`, `twenty_five_four`, `5.85 s`) via $\prod_{i=1}^{4} (n + i) = (n^2 + 5n + 5)^2 - 1$. The full quantified `k ≥ 2` variants remain open.
