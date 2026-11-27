# Furstenberg–Sárközy Exponent $C_{4b}$: New Exact Rational Record & Standalone Lean 4 Proof

## Headline Result

For the Furstenberg–Sárközy exponent $C_{4b}$ (the least exponent such that square-difference-free subsets $A \subseteq \{1, \dots, N\}$ satisfy $|A| \le N^{C_{4b} + o(1)}$), we establish the new exact rational lower bound:

$$C_{4b} \ge \frac{7580758319355759}{10^{16}} = \mathbf{0.7580758319355759},$$

strictly improving the prior best bound `[Nas2026b]` ($473797394875551 / 625000000000000 = 0.7580758318008816$) by $+1.346943 \times 10^{-10}$, with certified global contribution surplus $> 1.677 \times 10^{-10}$.

## Construction Summary

Within the 9-component pairwise-coprime CRT interval-moment criterion of `[Nas2026a/b]`:
- **Binary 31-State Automaton (`binary_cert.json`):** Eliminated $\approx 10^{-5}$ rounding slack in the binary window geometry and decoupled all 6 cascades in the 6-step Bellman chain (`31` states, `122` branches, `380` exact geometry inequalities, $f_{\mathrm{bin}} = 0.154924791763289060$).
- **Composite Odd DAGs (`q215_cert.json`, `q437_cert.json`):** Exact zero-loss max-path denominator rescaling on $215^6 = (5 \cdot 43)^6$ (`4,913` vertices, `6,031,254` edges) and $437^6 = (19 \cdot 23)^6$ (`3,645` vertices, `2,702,580` edges).
- **6 Paley Prime Chains:** $p \in \{3, 7, 11, 31, 59, 103\}$ (`244` ordered pairs checked).

## Files

- [`Sarkozy_C4b_WorldRecord.lean`](Sarkozy_C4b_WorldRecord.lean) — Standalone 1,452-line Lean 4.33.1 + Mathlib proof (SHA-256: `db193e20bbffd77c3a3352824c539ccefc9a1876b21609f8c30a0c9be0219b94`, `13/13` theorems, standard axioms only), including a first-principles pure-`Nat` $2^{64}$ fixed-point `Real.log`/`Real.rpow` kernel evaluator ($< 10^{-17}$ error), all `380` binary geometry inequalities, all `31` real Perron rows, `4 ^ alphaRecord < aGrowth`, all `6` Paley prime chains (`122` explicit quadratic-residue square roots), and the 9-component real budget.
- [`bound_record.json`](bound_record.json) — Master certificate manifest referencing the exact SHA-256-verified component files:
  - [`binary_cert.json`](binary_cert.json) (`4b783aa8d89b12e2e394e098eb06d125b4fd037d93ed400d5d73408604ad18be`)
  - [`q215_cert.json`](q215_cert.json) (`8783f198a9c6001ec260816a971dd57409f22b805ca2bec7effc99dfc5f2f220`)
  - [`q437_cert.json`](q437_cert.json) (`27a77cd8529eabc23174bc0b22fd4711e52daaa8f043793c566805cef64f1f15`)
- [`verification.json`](verification.json) — Independent stdlib exact-rational verification summary (`9/9` components PASS, `total_contribution_surplus_lower = 1.67747e-10`).

## Honest Scope & Caveats

- This is a precision micro-improvement ($+1.347 \times 10^{-10}$) within `[Nas2026a/b]`'s established interval-moment CRT framework, not a qualitative barrier breakthrough.
- `Sarkozy_C4b_WorldRecord.lean` formally verifies the real `log`/`rpow` evaluator, the entire 31-state binary automaton geometry and Perron spectrum, `4^alpha < a`, all 6 Paley prime chains, the 9-component budget, and the baseline comparison inside Lean 4's kernel. The two large odd DAG components (`q215`: 6.03M edges; `q437`: 2.70M edges) are verified in exact rational arithmetic via `[Nas2026b]`'s unmodified stdlib verifiers (`verify_candidate.py`, `verify_unequal.py`, `verify_bound.py`).
- See [`papers/03_sidon_c5a_and_sarkozy_c4b.md`](../../../papers/03_sidon_c5a_and_sarkozy_c4b.md).
