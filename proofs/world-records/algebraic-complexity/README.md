# Algebraic Complexity: Zero-Hypothesis Pure Lean 4 Proof of $R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20$

## Headline Theorems

File: [`F3_Rank333_GE20_ZeroHyp.lean`](F3_Rank333_GE20_ZeroHyp.lean) (top-level entry point of the 165-module pure Lean 4 `Init` dependency DAG).

- **`f3_matmul3_rank_ge_20_ZERO_HYP`**:
  $$\neg\,\mathrm{HasBilinearRankLe}\;\mathrm{fullM3}\;19 \quad \Longleftrightarrow \quad R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20.$$
- **`f3_matmul3_rank_bracket_ZERO_HYP`**:
  $$(\neg\,\mathrm{HasBilinearRankLe}\;\mathrm{fullM3}\;19) \;\wedge\; \mathrm{HasBilinearRankLe}\;\mathrm{fullM3}\;23 \quad \Longleftrightarrow \quad 20 \le R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \le 23.$$

Both theorems are **100% hypothesis-free**: every intermediate orbit lower bound down to first-principles bilinear rank over $\mathbb{F}_3$ is formally discharged inside Lean 4 `Init` with zero Mathlib, zero placeholders, zero compiler-trusted evaluation, and zero custom axioms.

## Verification Receipts

- [`audit_F3_Rank333_GE20_ZeroHyp.json`](audit_F3_Rank333_GE20_ZeroHyp.json) — Dual-kernel audit receipt for the top-level module.
- [`dag_165_manifest.json`](dag_165_manifest.json) — Complete SHA-256 and dual-kernel audit ledger covering all **165 / 165** pure-Init modules:
  - **Total verified orbits in dependency DAG:** `634` proved across Dimensions 1–7 (`0` failed), closing all 9 residual dim-7 orbits (`g718`, `g720`, `g722`, `g723`, `g724`, `g726`, `g727`, `g730`, `g731`).
  - **Kernel #1 (independent C++ kernel replay):** `39,761` total replayed constants across all 165 modules; union of axioms strictly `["Classical.choice", "Quot.sound", "propext"]`.
  - **Kernel #2 (independent `lean --stdin` `#check` & `#print axioms`):** `165 / 165` PASS, `0` non-standard axioms.
  - **Total single-thread compile time:** `4,896.7 s` (`--threads=1 --memory=1100`).

*(Note: Because the full 165-module generated certificate DAG spans ~75 MB of Lean source shards, this public staging directory carries the top-level entry module, its dual-kernel audit receipt, and the complete 165-module SHA-256 manifest. The full pure-Init proof-shard archive can be packaged as a separate release tarball.)*

## Mathematical Scope & Honest Open Frontier

- Breaking Bläser's (2003) $R(\langle 3, 3, 3 \rangle) \ge 19$ barrier over $\mathbb{F}_3$ improves the known lower bound over $\mathbb{F}_3$ (and consequently over $3$-integral $\mathbb{Q}$) from $19$ to $20$. Recent rank-$23$ or characteristic-$2$/integer results do not transfer to characteristic $3$.
- **Exact rank remains open in $\{20, 21, 22, 23\}$:**
  - Exact LP/Farkas feasibility probes confirm that $r = 20$ (needed to prove $\ge 21$) remains feasible under current dim-8 bounds `(18, 19, 19)`, requiring lifting dim-7 bounds to $\ge 19$ first.
  - Exact $\mathbb{F}_3$ flip-graph search (`39,529,821` flips, `95,430` plus splits, `79,362` reductions across `64` distinct rank-23 schemes) found no exact rank-22 scheme over $\mathbb{F}_3$.
- See [`papers/01_fmm_f3_rank_ge_20_lean4.md`](../../../papers/01_fmm_f3_rank_ge_20_lean4.md) for the complete mathematical exposition.
