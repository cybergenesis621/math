# Algebraic Complexity: Zero-Hypothesis Pure Lean 4 Proof of $R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20$

## Headline Theorems

### 1. Zero-Hypothesis Pure Lean 4 `Init` Proof (Zero Mathlib)
File: [`F3_Rank333_GE20_ZeroHyp.lean`](F3_Rank333_GE20_ZeroHyp.lean) (top-level entry point of the complete **`175`-module** pure Lean 4 `Init` dependency DAG, packaged in [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0) as `F3_Rank333_GE20_ZeroHyp_165modules.tar.gz` and compiled from scratch on GitHub Actions' public `ubuntu-latest` runners).

- **`Nutz.F3_Rank333_GE20_ZeroHyp.f3_matmul3_rank_ge_20_ZERO_HYP`**:
  $$\neg\,\mathrm{HasBilinearRankLe}\;\mathrm{fullM3}\;19 \quad \Longleftrightarrow \quad R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20.$$
- **`Nutz.F3_Rank333_GE20_ZeroHyp.f3_matmul3_rank_bracket_ZERO_HYP`**:
  $$(\neg\,\mathrm{HasBilinearRankLe}\;\mathrm{fullM3}\;19) \;\wedge\; \mathrm{HasBilinearRankLe}\;\mathrm{fullM3}\;23 \quad \Longleftrightarrow \quad 20 \le R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \le 23.$$

Both theorems are **100% hypothesis-free**: every intermediate orbit lower bound down to first-principles bilinear rank over $\mathbb{F}_3$ is formally discharged inside Lean 4 `Init` with zero Mathlib, zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

### 2. Textbook Mathlib Statement Bridge (`Matrix (Fin 3) (Fin 3) (ZMod 3)`)
File: [`F3_Rank333_TextbookBridge.lean`](F3_Rank333_TextbookBridge.lean) — directly bridges `HasBilinearRankLe fullM3 r` to standard Mathlib `Matrix (Fin 3) (Fin 3) (ZMod 3)` (`A * B`, `Finset.sum`, `•`):

- **`hasBilinearRankLe_iff_textbook (r : Nat)`**: exact `↔` equivalence eliminating any possibility of encoding loopholes.
- **`f3_matmul_3x3_bilinear_rank_ge_20_textbook`**:
  ```lean
  theorem f3_matmul_3x3_bilinear_rank_ge_20_textbook :
      ¬ ∃ (U V W : Fin 19 → Matrix (Fin 3) (Fin 3) (ZMod 3)),
        ∀ A B : Matrix (Fin 3) (Fin 3) (ZMod 3),
          (∑ k : Fin 19,
            ((∑ i : Fin 3, ∑ j : Fin 3, U k i j * A i j) *
             (∑ i : Fin 3, ∑ j : Fin 3, V k i j * B i j)) • W k) = A * B
  ```
- **`f3_matmul_3x3_bilinear_rank_bracket_textbook`**: proves both `¬ (rank ≤ 19)` and `∃ (rank ≤ 23)` under the exact same Mathlib statement (certifying non-vacuity).
- Verified with Lean `4.33.1` + Mathlib (`rc = 0`, `0` errors, `0` warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`).

## Verification Receipts & Reproducibility

- **Live GitHub Actions Cloud Verification:** Job `Lean 4.33.1 R_{F_3}(<3,3,3>) >= 20 (175/175 Modules)` in [`.github/workflows/verify.yml`](../../../.github/workflows/verify.yml) downloads `F3_Rank333_GE20_ZeroHyp_165modules.tar.gz` from [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0), compiles all **`175 / 175`** Lean modules from scratch with official `leanprover/lean4:v4.33.1`, and prints `#print axioms` on both flagship theorems.
- [`audit_F3_Rank333_GE20_ZeroHyp.json`](audit_F3_Rank333_GE20_ZeroHyp.json) — Dual-kernel audit receipt for the top-level module.
- [`dag_165_manifest.json`](dag_165_manifest.json) — SHA-256 and dual-kernel audit ledger covering all `634` proved orbits across Dimensions 1–7 (`39,761` C++ replayed constants, `0` non-standard axioms).

## Mathematical Scope & Honest Open Frontier

- Breaking Bläser's (2003) $R(\langle 3, 3, 3 \rangle) \ge 19$ barrier over $\mathbb{F}_3$ improves the known lower bound over $\mathbb{F}_3$ (and consequently over $3$-integral $\mathbb{Q}$) from $19$ to $20$. Recent rank-$23$ or characteristic-$2$/integer results do not transfer to characteristic $3$.
- **Exact rank remains open in $\{20, 21, 22, 23\}$:**
  - Exact LP/Farkas feasibility probes confirm that $r = 20$ (needed to prove $\ge 21$) remains feasible under current dim-8 bounds `(18, 19, 19)`, requiring lifting dim-7 bounds to $\ge 19$ first.
  - Exact $\mathbb{F}_3$ flip-graph search (`39,529,821` flips, `95,430` plus splits, `79,362` reductions across `64` distinct rank-23 schemes) found no exact rank-22 scheme over $\mathbb{F}_3$.
- See [`papers/01_fmm_f3_rank_ge_20_lean4.md`](../../../papers/01_fmm_f3_rank_ge_20_lean4.md) for the complete mathematical exposition.
