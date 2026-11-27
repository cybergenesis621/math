# An Improved Upper Bound on the Erdős (1962) $K_5$ Ramsey Multiplicity Constant via Rank-2 Bilinear Non-Cayley Sign-Refinement

**Abstract.** Let $C_{89b} := \lim_{n \to \infty} \min_{c} k_5(c)/\binom{n}{5}$ be the Ramsey multiplicity constant of $K_5$, where the minimum runs over all 2-edge-colorings $c$ of $K_n$ and $k_5(c)$ counts monochromatic copies of $K_5$. We prove
$$C_{89b} \le \frac{62996970773869175491}{38208246329257435856896} = 0.0016487794344445\ldots < 0.001648779435,$$
strictly improving the previous best upper bound `Pin2026r4` ($15058298592194934908767847 / 9131939205947984819238469632 = 0.0016489705256017\ldots$) by $-1.910911572138 \times 10^{-7}$. We first prove that `Pin2026r4` is a strict second-order local minimum at $N = 256$ and that all $2^{15} = 32{,}768$ Cayley sign lifts to $N = 512$ fail. Exploiting a hidden bipartiteness of `Pin2026r4`'s fractional edge set ($\langle 73, z \rangle = 1$ in $\mathbb{F}_2^8$), we show that balanced sign-refinement kills **all** perturbation terms of degrees $2, 3, 5, 6, 8, 10$, isolating a pure quartic $C_4$-frustration term. Breaking translation invariance with a Rank-2 bilinear non-Cayley sign rule $s(x, y) = (-1)^{\langle x, 142\rangle \langle y, 135\rangle \oplus \langle x, 9\rangle \langle y, 9\rangle}$ achieves the exact unrestricted non-Cayley quartic optimum while preserving $128$ exact gauge-translation automorphisms. The entire finite-averaging proof and exact count are formalized in **100% standalone Pure Lean 4 `Init`** (zero Mathlib, zero placeholders, zero compiler-trusted evaluation, dual-kernel audited).

---

## 1. Introduction & Progression of Bounds

Erdős (1962) conjectured that uniform random 2-colorings minimize the density of monochromatic $K_t$, i.e., $c_t = 2^{1 - \binom{t}{2}}$. Thomason (1989) disproved this for all $t \ge 4$. For $t = 5$, tracked as constant $C_{89b}$ in `teorth/optimizationproblems`:

| Upper Bound | Reference | Construction & Verification |
| :--- | :--- | :--- |
| $1/512 \approx 0.001953125$ | Erdős (1962) | Uniform random coloring |
| $0.001769$ | Thomason (1989) | Orthogonal-geometry blow-ups |
| $0.001720$ | Thomason (1997) | XOR graph-product blow-up |
| $2320651 \cdot 2^{-24} \cdot 3^{-4} < 0.001708$ | Parczyk–Pokutta–Spiegel–Szabó (2024) | 192-vertex Cayley blow-up (also proves $C_{89b} \ge 0.001524$) |
| $0.0016870052^*$ | `[SK2026]` | 192-part projected-gradient step graphon (Python CRT check) |
| $2405659597 / 1427496763392 < 0.00168523^*$ | `[Pin2026]` | Symmetry-broken 192-part step graphon (Python check) |
| $10014541091180996983 / 6058287395472553279488 < 0.001653032^*$ | `[Pin2026r3]` | 256-part 4-layer folded-Hamming step graphon (Python check) |
| $15058298592194934908767847 / 9131939205947984819238469632 < 0.001648970526^*$ | `[Pin2026r4]` | 256-part binary Cayley step graphon on $\mathbb{F}_2^8$, entries $\{0, \frac{2648}{4041}, 1\}$ |
| **$62996970773869175491 / 38208246329257435856896 < 0.001648779435$** | **This work** | **512-part Rank-2 bilinear non-Cayley balanced sign-refinement (`{0, 141/457, 1}`), Pure Lean 4 `Init` dual-kernel verified** |

---

## 2. Structural Obstruction at $N = 256$ & Hidden Bipartiteness

### 2.1 Strict Second-Order Local Minimality of `Pin2026r4`

The base graphon $W_0$ of `Pin2026r4` is a symmetric Cayley step graphon on $\mathbb{F}_2^8$ with $120$ hard-red offsets ($W_0(x, y) = 1$), $119$ hard-blue offsets ($W_0(x, y) = 0$), diagonal $0$, and $16$ fractional offsets $F$ with value $p \approx 2648/4041$:
$$F = \{64, 91, 109, 118, 135, 142, 149, 156, 163, 170, 177, 184, 192, 219, 237, 246\} \subset \mathbb{F}_2^8.$$

Exact first- and second-order calculus on $W_0$ establishes:
1. Every hard-red offset has strictly negative gradient in $[-2.136172 \times 10^{-6}, -1.951399 \times 10^{-6}]$; every hard-blue offset has strictly positive gradient in $[+1.892200 \times 10^{-5}, +6.118595 \times 10^{-5}]$; diagonal gradient is $+1.063339 \times 10^{-4} > 0$.
2. All `16` fractional offsets sit at stationarity (gradient $+1.48 \times 10^{-12}$), and all `2,048` eigenvalues of the non-Cayley fractional-edge Hessian (128 FWHT $16 \times 16$ blocks) as well as all `255` feasible vertex-weight Hessian eigenvalues are **strictly positive**.

Therefore no local edge or weight perturbation at $N = 256$ can improve `Pin2026r4`.

### 2.2 Hidden Bipartiteness & the Pure Quartic $C_4$-Frustration Identity

Observe that every offset $z \in F$ satisfies the single $\mathbb{F}_2$-linear parity condition
$$\langle 73, z \rangle = 1 \pmod{2}, \qquad 73 = \texttt{0b01001001}.$$
Consequently, the fractional subgraph on $\mathbb{F}_2^8$ is **strictly bipartite** between $V_0 = \{x \in \mathbb{F}_2^8 : \langle 73, x \rangle = 0\}$ and $V_1 = \{y \in \mathbb{F}_2^8 : \langle 73, y \rangle = 1\}$ (decomposing into four isomorphic $64$-vertex $16$-regular bipartite components).

**Theorem 1 (Pure Quartic $C_4$-Frustration Identity).** *Let $W_0$ be any symmetric $M \times M$ matrix and $A$ any symmetric perturbation supported strictly on a bipartite cut $(V_0, V_1)$. Define the $2M \times 2M$ balanced sign-refinement*
$$W_{\mathrm{lift}} := \begin{pmatrix} W_0 + A & W_0 - A \\ W_0 - A & W_0 + A \end{pmatrix}.$$
*Then every monomial of degree $2, 3, 5, 6, 8, 10$ in $A$ cancels identically in $\mathrm{hom}_{K_5}(W_{\mathrm{lift}})$, and*
$$\mathrm{hom}_{K_5}(2M, W_{\mathrm{lift}}) = 32\,\mathrm{hom}_{K_5}(M, W_0) + 480\,\mathrm{quarticC4}(M, W_0, A),$$
*where $\mathrm{quarticC4}$ sums over all $5$-tuples $(x_0, x_1, x_2, x_3, x_4)$ weighting the $4$-cycle $(x_0, x_1, x_2, x_3)$ by $A$ and the remaining $6$ edges of $K_5$ by $W_0$ (the coefficient $480 = 32 \cdot 15$ reflects the $\binom{5}{4} \cdot 3 = 15$ copies of $C_4$ inside $K_5$).*

*Proof idea.* Summing over the $2^5 = 32$ lift bits $\sigma \in \{\pm 1\}^5$ annihilates every subgraph $H \subseteq K_5$ having an odd-degree vertex (leaving only Eulerian subgraphs). Because $A$ is bipartite, $H$ must also be bipartite (killing $K_3$, $K_5$, and all odd cycles). The **only** nonempty Eulerian bipartite subgraph of $K_5$ is $C_4$ (degree $4$). This identity is proved algebraically in exact `Int` arithmetic as `bipartite_sign_refinement_k5` in `Erdos_C89b_Breakthrough.lean`. $\square$

---

## 3. Rank-2 Bilinear Non-Cayley Sign Rule & Exact Degree-6 Polynomial

Exhaustive evaluation of all $2^{15} = 32{,}768$ Cayley sign assignments on $F$ produces strictly positive quartic coefficient (`+2291.36 / vertex`), proving that **every** Cayley lift of `Pin2026r4` degrades the $K_5$ density.

Breaking translation invariance, for $x \in V_0$, $y \in V_1$ with $x \oplus y \in F$, define the **Rank-2 bilinear sign rule**:
$$s(x, y) := (-1)^{\langle x, 142 \rangle \langle y, 135 \rangle \;\oplus\; \langle x, 9 \rangle \langle y, 9 \rangle},$$
extended symmetrically to $V_1 \times V_0$. This explicit closed-form rule achieves a total quartic coefficient of **`-3852.637037 / vertex`** (`nondeg/v = -7159.108333`, `deg/v = +3306.471296`), matching the unrestricted $512$-edge non-Cayley optimum to machine precision (`max_diff = 0.00e+00`).

### Exact $V_0$ Gauge-Translation Symmetry

For every $t \in V_0$ ($\langle 73, t \rangle = 0$), shifting $(x, y) \mapsto (x \oplus t, y \oplus t)$ changes $s(x, y)$ strictly by a vertex-separable gauge flip $\alpha_t(x) \oplus \beta_t(y) \oplus c(t)$, which acts as an exact automorphism of $W_{512}$ when paired with lift-bit spin flips. All `128` shifts in $V_0$ are exact automorphisms, collapsing all `512` vertices to at most two orbits (`x0 ∈ {0, 1}`).

Setting perturbation amplitude $a = 1 - p$ (so entries of $W_{512}$ lie in $\{0, 2p - 1, 1\}$), the monochromatic $K_5$ density is given by the exact degree-$6$ rational polynomial:
$$f_{512}(p) = \frac{8704 - 5470 p + 4410 p^2 - 770 p^3 + 785 p^4 - 240 p^5 + 40 p^6}{2^{22}}.$$
- Even at $p = 2/3$ (entries $\{0, 1/3, 1\}$), $f_{512}(2/3) = 1260469 / 764411904 = 0.0016489395\ldots$ already beats `Pin2026r4`.
- At $p = 299/457$ ($a = 158/457$, entries $\{0, 141/457, 1\}$), we obtain:
  $$f_{512}\!\left(\frac{299}{457}\right) = \frac{62996970773869175491}{38208246329257435856896} = 0.0016487794344445\ldots < 0.001648779435,$$
  within $1.527 \times 10^{-13}$ of the real minimum $0.0016487794342918\ldots$ at $p^* \approx 0.65425483$.

---

## 4. Standalone Pure Lean 4 `Init` Formal Verification

The file [`Erdos_C89b_Breakthrough.lean`](../proofs/world-records/erdos-c89b-k5-ramsey/Erdos_C89b_Breakthrough.lean) (`4,964` lines, zero imports, SHA-256 `21ecda32282b9c6766e4be6485ba81c1971f3629564c65808444fc886b6f4385`) verifies the entire theorem from first principles:
1. **Finite probabilistic averaging (`exists_coloring_le_graphon`) & `choose5_formula`:** Proves directly over finite integer product spaces that for every $N \ge 5$, there exists a concrete symmetric 2-coloring $c : \mathrm{Fin}\,N \to \mathrm{Fin}\,N \to \mathrm{Bool}$ achieving at most the graphon $K_5$ density.
2. **Bipartite quartic identity (`bipartite_sign_refinement_k5`):** Exact algebraic cancellation in `Int`.
3. **Symmetry-reduced exact base & quartic counts:** Kernel-checked $\mathrm{GL}_8(\mathbb{F}_2)$ BFS orbit trees (`17` automorphisms, only `44` distinct pair-mask reductions) and $V_0$ gauge-translation reduction (`x0 ∈ {0, 1}`), certifying the exact integer sum `23050182450718221229053342864719740928` with `gcd = 365893505156907008`.
4. **Dual-kernel audit (`audit_Erdos_C89b_Breakthrough.json`):** Compiles in `110.66 s` (`--threads=1 --memory=1100`); Kernel #1 C++ replay checks `1,137` constants (`["Classical.choice", "Quot.sound", "propext"]`); Kernel #2 confirms `beats_live_nov2026_world_record_Pin2026r4` uses **zero axioms**.

---

## 5. Caveats & Open Questions

- The exact value of $C_{89b}$ remains open in $[0.001524, 0.001648779435]$ (a gap of $\approx 1.25 \times 10^{-4}$).
- Testing a second balanced sign-refinement pass on the remaining fractional edges of $W_{512}$ at $N = 1024$ found no further negative quartic direction.
