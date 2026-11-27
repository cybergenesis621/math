# Sharp Covering Identities for Sidon Smoothing ($C_{5a}$) and an Improved Furstenberg–Sárközy Exponent ($C_{4b}$) in Lean 4

**Abstract.** We present two formally verified advances on open additive-combinatorics optimization constants tracked in `teorth/optimizationproblems`:
1. **Sidon Set Constant $C_{5a}$ (Erdős Problem #30):** Within the centered uniform vector-valued smoothing framework of Hou–Zhao (`[HZ26]`), we prove in Lean 4 (`Sidon_C5a_ExactBarrier.lean`) a **universal all-$n$ exact covering theorem** (exact Wiener–Hopf autocorrelation factorization, conserved renewal invariant, and exact covering sum $= 1$ for every $n \ge 1$ and every shift $t \in \mathbb{N}$), establishing the exact asymptotic barrier $a_n(2 - a_n) = \frac{8}{9} + \frac{2}{9n^2} - \frac{1}{9n^4} \to (2\sqrt{2}/3)^2$. Constructing and verifying an exact 256-bit integer boundary-weighted certificate at $n = 4096, m = 8192, L = 12, D = 10^{18}$ (`98,305 / 98,305` inequalities passing) yields $\sqrt{ab} < \mathbf{0.942809048611}$, reducing the residual gap above the barrier $2\sqrt{2}/3$ by **$63.96\times$** compared to `[Var26]` ($0.942809491151629$).
2. **Furstenberg–Sárközy Exponent $C_{4b}$:** Eliminating rounding slack in the 31-state binary automaton and applying zero-loss max-path rescaling to the $215^6$ and $437^6$ composite components inside Naslund's 9-component CRT interval-moment framework (`[Nas2026a/b]`), we improve the certified lower bound to $C_{4b} \ge \mathbf{0.7580758319355759}$ ($+1.347 \times 10^{-10}$ over `[Nas2026b]`, passing `[Nas2026b]`'s unmodified stdlib rational verifiers across all 9 components). We accompany this with a standalone 1,452-line Lean 4 proof (`Sarkozy_C4b_WorldRecord.lean`) built on a first-principles pure-`Nat` $2^{64}$ fixed-point `Real.log`/`Real.rpow` kernel evaluator ($< 10^{-17}$ accuracy).

---

## Part I. Sidon Set Constant $C_{5a}$ (Erdős Problem #30)

### 1.1 Centered Uniform Smoothing & Universal All-$n$ Covering Identity

A subset $\mathcal{A} \subseteq \{1, \dots, N\}$ is a **Sidon set** if all pairwise sums $a + b$ ($a \le b$) are distinct. The constant $C_{5a}$ is the least real number such that $|\mathcal{A}| \le N^{1/2} + (C_{5a} + o(1)) N^{1/4}$.

Following `[HZ26]`, `[Akw26]`, and `[Var26]`, for every integer $n \ge 1$ ($m = 2n$), consider the $n$ centered uniform kernels $p_\ell$ on $\{0, \dots, 2n-1\}$ with exact rational mixing weights:
$$\lambda_n(\ell) = \frac{4 \ell^3}{n^4} \quad (1 \le \ell < n), \qquad \lambda_n(n) = \frac{2n - 1}{n^2}.$$
Define the rational renewal sequence $V_n : \mathbb{N} \to \mathbb{Q}$ by $V_n(0) = \frac{n^2}{2n - 1}$ and, for $k \ge 1$,
$$V_n(k) = \frac{1}{2n - 1}\!\left(2 \sum_{j = \max(0, k + 1 - n)}^{k - 1} V_n(j) + \mathbf{1}_{k \ge n} V_n(k - n)\right).$$

**Theorem 1 (Universal All-$n$ Exact Covering & Sharp Barrier — `Sidon_C5a_ExactBarrier.lean`).** *For every integer $n \ge 1$ and every shift $t \in \mathbb{N}$:*
1. $\sum_{\ell = 1}^{n} \lambda_n(\ell) = 1$, and the kernel energy equals $a_n := 2n \sum_{\ell=1}^{n} \frac{\lambda_n(\ell)}{2\ell} = \frac{4n^2 - 1}{3n^2}$.
2. *(Wiener–Hopf factorization)* The mixed autocorrelation satisfies $K_n(2r) = n^{-4}\sum_{j=0}^{n-1-r} c_j c_{j+r}$ where $c_j = 2n - 1 - 2j$, and $K_n(2r+1) = \frac{1}{2}(K_n(2r) + K_n(2r+2))$.
3. *(Conserved renewal invariant)* For every $m \in \mathbb{N}$, $\sum_{j=0}^{\min(m, n-1)} (2n - 1 - 2j)\,V_n(m - j) = n^2$.
4. *(Exact covering)* Both the even-shift and odd-shift covering sums equal $1$ identically for all $t \in \mathbb{N}$.
5. *(Sharp barrier)* $(2\sqrt{2}/3)^2 < a_n(2 - a_n) = \frac{8}{9} + \frac{2}{9n^2} - \frac{1}{9n^4} \le (2\sqrt{2}/3)^2 + \frac{2}{9n^2}$.

All `10` theorems in [`Sidon_C5a_ExactBarrier.lean`](../proofs/world-records/sidon-c5a-erdos30/Sidon_C5a_ExactBarrier.lean) compile cleanly in Lean 4.33.1 (`9.83 s`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

### 1.2 Exact $n = 4096, L = 12$ Certificate ($63.96\times$ Gap Reduction)

Instantiating at $n = 4096, m = 8192, L = 12, D = 10^{18}$ ([`sidon_c5a_n4096_cert.json`](../proofs/world-records/sidon-c5a-erdos30/sidon_c5a_n4096_cert.json), calibrated bit-exact against `[Var26]` at $n = 512$):
- `a = 22369621 / 16777216`,
- `b = 38430717965894937775638628188182964531508764316625919 / 57646075230342348800000000000000000000000000000000000`,
- All `98,305 / 98,305` finite covering inequalities pass in exact 256-bit integer arithmetic (`min_slack = 0`, `repair = 45413`),
- Lean 4 theorem `sidon_n4096_L12_record_bound` proves
  $$\sqrt{a \cdot b} < \mathbf{0.942809048611} < 0.942809491151629 \quad (\text{[Var26]}),$$
  sitting at gap $7.0287 \times 10^{-9}$ above $2\sqrt{2}/3$ ($63.96\times$ closer than `[Var26]`'s $4.4957 \times 10^{-7}$).

### 1.3 Honest Scope & Caveats for $C_{5a}$

- Converting the finite covering certificate to $C_{5a} \le \sqrt{ab}$ depends on `[HZ26, Lemma 2.1]`, exactly as in `[Mad26]`, `[Akw26]`, and `[Var26]`.
- The $98{,}305$ finite inequalities for $n = 4096, L = 12$ are verified in exact 256-bit integer arithmetic; the universal all-$n$ identities and final bound inequality are verified inside Lean 4.
- $2\sqrt{2}/3$ is a barrier of the vector-valued smoothing method, **not** a lower bound on $C_{5a}$.

---

## Part II. Furstenberg–Sárközy Exponent $C_{4b}$

### 2.1 Interval-Moment CRT Construction & Precision Gains

Let $r(N)$ denote the maximum size of $A \subseteq \{1, \dots, N\}$ with no nonzero square difference $a - b = k^2$, and $C_{4b}$ the least exponent with $r(N) \le N^{C_{4b} + o(1)}$. In `[Nas2026a/b]`, nine pairwise-coprime CRT components — six Paley chains at $p \in \{3, 7, 11, 31, 59, 103\}$, two composite three-digit codes at $215^6$ and $437^6$, and a binary automaton at prime $2$ — achieve exponent $\alpha$ whenever $\sum_{i=1}^9 f_i > \alpha$ and each component satisfies its interval-moment inequality.

We achieve the improved exact rational exponent
$$\alpha_{\mathrm{new}} = \frac{7580758319355759}{10^{16}} = \mathbf{0.7580758319355759} > \frac{473797394875551}{625000000000000} = 0.7580758318008816 \quad (\text{[Nas2026b]})$$
by three exact refinements:
1. **31-state zero-slack binary automaton (`binary_cert.json`):** Eliminating $\approx 10^{-5}$ rounding slop in window boundaries and decoupling all 6 cascades in the 6-step Bellman chain yields `31` states, `122` branches, and `380` exact geometry inequalities with $f_{\mathrm{bin}} = 0.154924791763289060$ ($+2.89 \times 10^{-9}$ moment gain).
2. **Zero-loss denominator rescaling on $215^6$ and $437^6$ (`q215_cert.json`, `q437_cert.json`):** Setting width denominators equal to the exact DAG max-path numerators (`99999974386028` and `9999999218567850`) recovers $+9.81 \times 10^{-10}$ on $q_{215}$ (`4,913` vertices, `6,031,254` edges) and $+8.98 \times 10^{-10}$ on $q_{437}$ (`3,645` vertices, `2,702,580` edges).
3. **Unmodified stdlib exact rational check (`verification.json`):** Passes all of `[Nas2026b]`'s unmodified stdlib rational verifiers (`check_geometry.py`, `certify.py`, `verify_candidate.py`, `verify_unequal.py`, `verify_bound.py`) across `9/9` components and `244` Paley pairs with `total_contribution_surplus_lower = 1.67747e-10 > 0`.

### 2.2 Standalone Lean 4 Verification (`Sarkozy_C4b_WorldRecord.lean`)

[`Sarkozy_C4b_WorldRecord.lean`](../proofs/world-records/sarkozy-c4b/Sarkozy_C4b_WorldRecord.lean) (`1,452` lines, `19.20 s` compile, `13/13` theorems, standard axioms only) introduces a self-contained **pure-`Nat` $2^{64}$ fixed-point `Real.log` / `Real.rpow` kernel evaluator**:
- Using first-principles calculus (`HasDerivAt` and `monotoneOn_of_deriv_nonneg`), it proves that a 17-term hyperbolic-arctangent integer series encloses `Real.log (n / d)` to better than $10^{-17}$ for all $n, d > 0$.
- It formally proves all `380` binary automaton geometry inequalities, all `31` real Perron spectral growth inequalities, `4 ^ alphaRecord < aGrowth`, all `6` Paley prime chains via `122` explicit quadratic-residue square roots, the 9-component real budget $\sum_{i=1}^9 f_i > \alpha_{\mathrm{new}}$, and $\alpha_{\mathrm{new}} > 473797394875551 / 625000000000000$.

### 2.3 Honest Scope & Caveats for $C_{4b}$

- The improvement ($+1.347 \times 10^{-10}$) is a precision micro-gain inside `[Nas2026a/b]`'s CRT framework.
- While the real `log`/`rpow` evaluator, 31-state binary automaton, Perron spectrum, Paley chains, and global 9-component budget are Lean-4 kernel-verified, the two large odd DAGs (`q215`: $6.03 \times 10^6$ edges; `q437`: $2.70 \times 10^6$ edges) are verified in exact rational arithmetic using `[Nas2026b]`'s unmodified stdlib verifiers rather than replayed inside Lean 4.
