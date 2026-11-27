# Sidon Set Constant $C_{5a}$ (Erdős Problem #30): Universal All-$n$ Covering Theorem & $63.96\times$ Gap Reduction

## Headline Result

For the Sidon set constant $C_{5a}$ (the least constant such that Sidon sets in $\{1, \dots, N\}$ have cardinality at most $N^{1/2} + (C_{5a} + o(1)) N^{1/4}$), inside the centered uniform vector-valued smoothing framework of Hou–Zhao (`[HZ26]`):

1. **Exact $n = 4096, m = 8192, L = 12, D = 10^{18}$ Integer Certificate:**
   $$\gamma = \sqrt{a \cdot b} < \mathbf{0.942809048611},$$
   lying at gap $7.0287 \times 10^{-9}$ above the sharp smoothing barrier $2\sqrt{2}/3 = 0.9428090415820634\ldots$ — a **$63.96\times$ gap reduction** relative to `[Var26]` ($0.942809491151629$, gap $4.4957 \times 10^{-7}$).
   All `98,305 / 98,305` covering inequalities pass in exact 256-bit integer arithmetic (`min_slack = 0`, `repair = 45413`).
2. **Universal All-$n$ Lean 4 Proof (`Sidon_C5a_ExactBarrier.lean`):**
   Proves unconditionally for **every** $n \ge 1$ and **every** shift $t \in \mathbb{N}$:
   - Exact Wiener–Hopf autocorrelation factorization at even and odd lags (`kernelAutocorr_even_eq_factor`, `kernelAutocorr_odd_eq_avg`),
   - Exact conserved renewal invariant $\sum_{j=0}^{\min(m, n-1)} (2n - 1 - 2j) V_n(m - j) = n^2$ (`renewal_invariant`),
   - Universal exact covering `coverEven n t = 1` and `coverOdd n t = 1` (`universal_covering_identity_even`, `universal_covering_identity_odd`),
   - Exact barrier limit $(2\sqrt{2}/3)^2 < a_n(2 - a_n) \le (2\sqrt{2}/3)^2 + 2/(9n^2)$ (`sharp_barrier_real_limit`),
   - Exact rational comparison `√(a_4096 * b_4096) < 0.942809048611 < 0.942809491151629` (`sidon_n4096_L12_record_bound`).

## Files

- [`Sidon_C5a_ExactBarrier.lean`](Sidon_C5a_ExactBarrier.lean) — Standalone Lean 4.33.1 + Mathlib proof (`687` lines, `10/10` theorems, standard axioms only).
- [`sidon_c5a_n4096_cert.json`](sidon_c5a_n4096_cert.json) — Exact finite integer certificate (SHA-256: `5bf70f6fe8033ac5804ca70b97f99c0bbebc0975fbde74a9d2835a6598c38aa2`).

## Honest Scope & Caveats

- Translating the finite covering certificate into the asymptotic Sidon upper bound $C_{5a} \le \sqrt{ab}$ relies on the analytic smoothing lemma `[HZ26, Lemma 2.1]`, exactly as in `[Mad26]`, `[Akw26]`, and `[Var26]`.
- The universal all-$n$ algebraic covering identities, barrier limit, and final rational comparison are kernel-verified in Lean 4; the `98,305` finite covering inequalities for the truncated boundary-weighted $n = 4096, L = 12$ witness are verified in exact 256-bit integer arithmetic.
- $2\sqrt{2}/3$ is a barrier of the smoothing framework, **not** a lower bound on $C_{5a}$ (which remains $0$).
- See [`papers/03_sidon_c5a_and_sarkozy_c4b.md`](../../../papers/03_sidon_c5a_and_sarkozy_c4b.md).
