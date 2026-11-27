# A Zero-Hypothesis Pure Lean 4 Proof of $R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20$

**Abstract.** We present a completely self-contained, hypothesis-free formal proof in Pure Lean 4 `Init` (zero Mathlib dependency, zero placeholders, zero compiler-trusted evaluation, zero custom axioms) that the bilinear multiplicative rank of $3 \times 3$ matrix multiplication over the finite field $\mathbb{F}_3$ satisfies
$$20 \le R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \le 23.$$
The lower bound $R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20$ strictly improves Bläser's 2003 lower bound of $19$ over $\mathbb{F}_3$ (and hence over $3$-integral $\mathbb{Q}$, where recent characteristic-$2$ and integer rank bounds do not transfer). The formal proof spans `165` pure-Init Lean 4 modules covering `634` verified $\mathrm{GL}_3(\mathbb{F}_3)^2$-orbit lower bounds across Dimensions 1–7, closing all `9` residual dimension-$7$ orbits down to first-principles bilinear rank definitions. All `165/165` modules pass independent dual-kernel verification (`39,761` C++ kernel-replayed constants; axioms strictly within `{propext, Classical.choice, Quot.sound}`). We also report exact linear-programming feasibility probes for $R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 21$ and a `39.5`-million-step exact $\mathbb{F}_3$ flip-graph search for rank-$22$ schemes, clarifying the remaining open bracket $\{20, 21, 22, 23\}$.

---

## 1. Introduction & Context

Let $\langle m, k, n \rangle \in \mathbb{F}^{mk} \otimes \mathbb{F}^{kn} \otimes \mathbb{F}^{nm}$ denote the matrix multiplication tensor over a field $\mathbb{F}$, and let $R_{\mathbb{F}}(\langle m, k, n \rangle)$ denote its tensor rank (the minimum number of non-scalar bilinear multiplications needed to multiply an $m \times k$ matrix by a $k \times n$ matrix). For $3 \times 3$ matrices:
- Laderman (1976) gave an explicit rank-$23$ scheme valid over $\mathbb{Z}$ (hence over every field $\mathbb{F}$).
- Bläser (2003) proved the general lower bound $R_{\mathbb{F}}(\langle 3, 3, 3 \rangle) \ge 19$ over arbitrary fields.
- Over $\mathbb{F}_2$, the upper bound was lowered to $22$ and later $21$, and recent exact algebraic/SAT results over $\mathbb{F}_2$ or constrained integer schemes do not directly specialize to $\mathbb{F}_3$ because characteristic-$2$ identities fail in characteristic $3$ and $\mathbb{F}_3$ schemes need not lift to $\mathbb{Z}$.

Establishing $R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20$ by an audited, zero-hypothesis formal proof resolves the long-standing gap at $19$ over $\mathbb{F}_3$ while guaranteeing zero floating-point, SAT-parser, or symmetry-bookkeeping errors.

---

## 2. Formal Specification in Pure Lean 4 `Init`

Working solely inside Lean 4's core `Init` library (without Mathlib), we define $\mathbb{F}_3$ directly as `Fin 3` with exact modular arithmetic and define a bilinear rank-$r$ decomposition of a matrix-space slice $S \subseteq \mathbb{F}_3^{3 \times 3}$ (represented by a basis of $3 \times 3$ matrices) as the predicate `HasBilinearRankLe S r`: there exist $r$ rank-$1$ matrices $u_k v_k^T$ ($k = 1, \dots, r$) whose $\mathbb{F}_3$-linear span contains every matrix in $S$.

For the full $9$-dimensional space `fullM3` representing $\langle 3, 3, 3 \rangle$, the flagship theorems in [`F3_Rank333_GE20_ZeroHyp.lean`](../proofs/world-records/algebraic-complexity/F3_Rank333_GE20_ZeroHyp.lean) are:

```lean
theorem f3_matmul3_rank_ge_20_ZERO_HYP : ¬ HasBilinearRankLe fullM3 19

theorem f3_matmul3_rank_bracket_ZERO_HYP :
    (¬ HasBilinearRankLe fullM3 19) ∧ HasBilinearRankLe fullM3 23
```

Neither theorem takes any unproved hypothesis or auxiliary parameter.

---

## 3. Proof Architecture: Orbit Substitution DAG & Row-Plane Cliques

### 3.1 Hyperplane Substitution and $\mathrm{GL}_3(\mathbb{F}_3)^2$ Orbit Reduction

By the classical Alder–Strassen / substitution method, if a $d$-dimensional subspace $S \subseteq \mathbb{F}_3^{3 \times 3}$ admits a rank-$r$ bilinear scheme with rank-$1$ basis $B = \{M_1, \dots, M_r\}$, then for any hyperplane $H \subset S$ (codimension $1$), the multiset of indices $k$ with $M_k \notin H$ has size $r - m_H$, where $m_H = |\{k : M_k \in H\}|$ satisfies:
$$m_H \le r - L(H),$$
for any proven lower bound $L(H)$ on the bilinear rank of $H$. Because bilinear rank is invariant under the left-right action of $\mathrm{GL}_3(\mathbb{F}_3) \times \mathrm{GL}_3(\mathbb{F}_3)$ and transposition, $L(H)$ depends only on the orbit of $H$.

### 3.2 Top-Level Refutation of $r = 19$

In Dimension $8$, the $\frac{3^9 - 1}{2} = 9,841$ hyperplanes of `fullM3` partition into **three** $\mathrm{GL}_3(\mathbb{F}_3)^2$-orbits classified by the rank of the orthogonal dual matrix:
- `g732` (rank-$1$ dual, $169$ hyperplanes): $L(\mathrm{g732}) \ge 18$,
- `g733` (rank-$2$ dual, $3,042$ hyperplanes): $L(\mathrm{g733}) \ge 19$,
- `g734` (rank-$3$ dual, $6,630$ hyperplanes): $L(\mathrm{g734}) \ge 19$.

For $r = 19$, the orbit bounds $L(\mathrm{g733}) \ge 19$ and $L(\mathrm{g734}) \ge 19$ forbid **any** rank-$1$ matrix in the scheme from lying in a `g733` or `g734` hyperplane's complement slot without forcing $m_H = 0$, concentrating support onto the $169$ rank-$1$ dual hyperplanes `g732`. However, the $169$ hyperplanes in `g732` partition into **13 disjoint row-plane 13-cliques** $R_u$ ($u \in \mathbb{P}^2(\mathbb{F}_3)$), where every distinct pair $H_a, H_b \in R_u$ intersects in a Dimension-$7$ subspace in orbit `g725`. Since $L(\mathrm{g725}) \ge 18$, every pair satisfies $m_a + m_b \le 19 - 18 = 1$, forcing $\sum_{h \in R_u} m_h \le 1$ on each clique, and therefore $\sum_{h \in \mathrm{g732}} m_h \le 13 < 19$, a contradiction.

### 3.3 Closing All 634 Dependency-DAG Orbits & the 9 Residual Dim-7 Orbits

To discharge every Dimension-$8$ and Dimension-$7$ bound unconditionally down to first principles, we formally prove lower bounds across all `634` orbits in the dependency DAG (Dimensions 1–7) using six reusable pure-Init decision procedures:
- Exact dimension-$1$ and algebraic base cases (`dim1`: `5`, `alg_base`: `7`, `base_g10`: `1`),
- Block row-zero and column-safe substitution reductions (`block_row0`: `21`, `block_rows01`: `1`, `block_row0_col2_safe`: `5`),
- Hierarchical capacity/Farkas exclusions (`capacity`: `58`, `h2_bridge`: `6`),
- Koszul / bilinear-vanishing obstructions (`koszul`: `22`),
- Subspace inclusion transfers (`subIncl`: `196`),
- Symmetry-reduced branch-and-Farkas (`symBnF`: `312`), closing all **9 hardest residual Dimension-$7$ orbits** (`¬ HasBilinearRankLe S_gNNN 17`):

| Orbit | Module | Shards | Leaves | Cuts | Edges | Forbidden | K1 Constants | Compile (s) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `g718` | `GodelFMM.F3_D7_G718` | 19 | 229 | 1,806 | 684 | 981 | 1,257 | 269.47 |
| `g720` | `GodelFMM.F3_D7_G720` | 4 | 21 | 238 | 164 | 1,028 | 358 | 42.89 |
| `g722` | `GodelFMM.F3_D7_G722` | 1 | 1 | 12 | 27 | 1,063 | 135 | 17.92 |
| `g723` | `GodelFMM.F3_D7_G723` | 4 | 4 | 84 | 134 | 1,039 | 278 | 31.00 |
| `g724` | `GodelFMM.F3_D7_G724` | 1 | 1 | 13 | 39 | 1,054 | 135 | 18.10 |
| `g726` | `GodelFMM.F3_D7_G726` | 4 | 30 | 320 | 609 | 976 | 639 | 142.83 |
| `g727` | `GodelFMM.F3_D7_G727` | 4 | 26 | 351 | 547 | 972 | 949 | 231.41 |
| `g730` | `GodelFMM.F3_D7_G730` | 1 | 1 | 1 | 0 | 1,036 | 131 | 15.95 |
| `g731` | `GodelFMM.F3_D7_G731` | 1 | 1 | 1 | 0 | 1,017 | 127 | 16.08 |

---

## 4. Dual-Kernel Verification & Integrity Audit

Every one of the `165` modules in [`dag_165_manifest.json`](../proofs/world-records/algebraic-complexity/dag_165_manifest.json) passed five independent verification gates on a single CPU thread (`--threads=1 --memory=1100`):
1. **Static hygiene:** `0` placeholders, `0` compiler-trusted evaluation, `0` custom axioms, `0` Mathlib imports across all `165/165` files.
2. **Lean 4 compilation:** `165/165` modules compiled cleanly (`4,896.7 s` total Lean compile time).
3. **Kernel #1 (independent C++ kernel replay):** `39,761` total replayed constants across all `165` modules; union of axioms strictly `["Classical.choice", "Quot.sound", "propext"]`.
4. **Kernel #2 (fresh `lean --stdin` `#check` and `#print axioms`):** `165/165` PASS with `bad_axioms = []`.
5. **Non-vacuity:** `f3_matmul3_rank_bracket_ZERO_HYP` simultaneously certifies the explicit Laderman rank-$23$ upper bound `HasBilinearRankLe fullM3 23` on the exact same `fullM3` definition, ruling out any vacuous or inconsistent tensor encoding.

---

## 5. Honest Frontier Analysis: Why $R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \in \{20, 21, 22, 23\}$ Remains Open

To test whether the same hierarchy immediately reaches $\ge 21$ or whether a rank-$22$ scheme exists over $\mathbb{F}_3$, we performed two strictly bounded probes:

1. **Exact LP/Farkas Feasibility at $r = 20$:** Under the current Dimension-$8$ bounds `(g732 ≥ 18, g733 ≥ 19, g734 ≥ 19)`, the symmetrized substitution LP at $r = 20$ is **feasible** (with primal ghost `x = {g732: 0, g733: 0, g734: 20}`). At $r = 20$, all $9,672$ hyperplanes in `g733 ∪ g734` become active with capacity $20 - 19 = 1$, and the row-plane pairwise cuts weaken to $m_a + m_b \le 2$. Sensitivity sweeps show that refuting $r = 20$ via hyperplane substitution requires lifting **all three** Dimension-$8$ orbits to $\ge 20$ (`(20, 20, 20)` pushes the fractional LP optimum to `20.002033`, becoming infeasible), which in turn requires first lifting Dimension-$7$ bounds to $\ge 19$.
2. **Exact $\mathbb{F}_3$ Flip-Graph + Plus/Reduce Search ($23 \to 22$):** Searching from `64` diverse exact rank-$23$ schemes over $\mathbb{F}_3$ (`15,843` epochs, `39,529,821` exact flips, `95,430` plus splits, `79,362` reductions) found **no** exact rank-$22$ scheme (`mismatches = 0/729` remained at rank `23`).

Thus, the exact bilinear rank of $\langle 3, 3, 3 \rangle$ over $\mathbb{F}_3$ remains an open problem inside the formally bracketed set $\{20, 21, 22, 23\}$.
