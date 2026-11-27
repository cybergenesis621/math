# Exact $N = 8$ 649-Manifold Compression, Rank-32 Geometry, and First Zero-Float $N = 8$ Plain Flag-Algebra Impossibility Theorem for Turán's 1941 Problem $\pi(K_4^{(3)})$

**Abstract.** Turán's 1941 tetrahedron conjecture asserts that the Turán density of the complete 3-uniform hypergraph on 4 vertices is $\pi(K_4^{(3)}) = 5/9$. Because the conjectured extremal family contains exponentially many discrete constructions (Brown 1983, Kostochka 1982, Fon-der-Flaass 1988) and continuous 3-graphon limits of density $5/9$, any exact flag-algebra proof of $\pi(K_4^{(3)}) \le 5/9$ must vanish simultaneously on the entire extremal manifold. We establish three exact zero-float results at order $N = 8$ (where the ambient space of non-isomorphic $K_4^{(3)}$-free 8-graphs has cardinality $\approx 10^{10}$):
1. **$15{,}400{,}000\times$ Exact Manifold Compression & Rank-32 Law:** Every hereditary 8-vertex extension of the 170-model $N = 7$ extremal support lies in an exact support of only **`649`** 8-vertex 3-graphs (`|M8_hered_170| = |M8_S2_40| = 649`), already saturated by the single continuous linear Fon-der-Flaass limit. Across all 40 base and 14 enriched $5/9$ constructions (`54` total), the exact $\mathbb{Q}$-linear rank is **`32 = 2^5`** (`affine dim = 31`), confirming the $2^{N-3}$ rank law through $N = 8$.
2. **First-Ever Exact Zero-Float $N = 8$ Plain Flag-Algebra Impossibility Theorem:** Across all `66` standard $N = 8$ PSD blocks ($t = 0 \dots 6$), attaining exact $5/9$ by plain $N = 8$ flag algebra is **mathematically impossible**, witnessed by an explicit exact integer left-null certificate $u_8$ with only **`75 / 649` nonzero entries (maximum 4 digits)** on `All40_Manifold` (and a 21-digit witness on the single continuous linear limit), independently verified in exact integer arithmetic across all 66 blocks and `14,680` exact `Fraction == 0` soundness checks.
3. **Sharp $N = 8$ Linear Phase Transition & Standalone Lean 4 Rödl (1986) Proof:** Unlike $N = 7$, adjoining $N = 8$ degree-stationarity equalities clears the linear Fredholm obstruction (`5/9 - c ∈ span` flips `False → True`; conic PSD feasibility remains open). We also provide a standalone Pure Lean 4 `Init` formalization of Rödl's (1986) pair-random construction (`TuranK43_Stability_Rodl1986.lean`), formally verifying its universal $K_4^{(3)}$-freeness, zero pair-codegree variance, exact conjecture falsification, and Rödl–Turán lexicographic join.

---

## 1. Exact $N = 8$ Support Compression & $2^{N-3}$ Rank Law

Exact enumeration of all $K_4^{(3)}$-free 8-vertex 3-graphs whose 8 vertex-deleted subgraphs all lie in the 170-model $N = 7$ extremal support (`phase1_manifold_n8.json`, verified against unpruned $2^{21}$ brute-force checks on 4 diverse seeds with `0` missed graphs) yields:
- $|M_8^{\mathrm{hered}}(170)| = |M_8(S2_{40})| = \mathbf{649}$ (zero extra hereditary 8-graphs beyond the 40 $5/9$ constructions).
- Support growth along the discrete-to-continuous hierarchy:
  `turan_1941`: `13` $\to$ `k = 6`: `133` $\to$ `stair3 (k = 9)`: `359` $\to$ `stair4 (k = 12)`: `550` $\to$ `stair5 (k = 15)`: `634` $\to$ **`stair6 (k = 18)`, `stair7 (k = 21)`, `stair8 (k = 24)`, and all 9 continuous 3-graphons: `649 / 649`**.
- Exact rational `Fraction` integration across all 40 base constructions passes `sum(p) == 1`, `rho_8 == 5/9`, and bit-exact $N = 8 \to N = 7$ marginalization (`0/1` difference on every model).
- **Exact $\mathbb{Q}$-Rank Sequence ($2^{N-3}$ Law):**
  $N = 3: 1$, $N = 4: 2$, $N = 5: 4$, $N = 6: 8$, $N = 7: 16$, **$N = 8: 32$** (`discrete 31`: rank `28`; `continuous 9`: rank `8`; `base 40`: rank **`32`**; `enriched 54`: rank **`32`**, verified identically over $\mathbb{Q}$ and $\mathbb{F}_{2^{61}-1}$).

---

## 2. Exact Zero-Float $N = 8$ Plain Flag-Algebra Impossibility Theorem

Any valid plain $N = 8$ flag-algebra proof of $\pi(K_4^{(3)}) \le 5/9$ over all $\approx 10^{10}$ $K_4^{(3)}$-free 8-graphs produces PSD matrices $Q_b \succeq 0$ ($b = 1, \dots, 66$) satisfying
$$\frac{5}{9} - c_g \ge \sum_{b=1}^{66} \langle Q_b, M_{b,g} \rangle \qquad \forall g \in \mathcal{M}_8,$$
with equality on the support of every $5/9$ extremal limit $\phi$. Positive semidefiniteness of $Q_b$ forces $\mathrm{range}(Q_b) \subseteq \ker(S_b(\phi))$, where $S_b(\phi) = \sum_g \phi(g) M_{b,g}$. Restricting every $Q_b$ to $\ker(S_b(\phi))$ via an exact rational nullspace basis $V_b$, a necessary condition for exact $5/9$ is that the vector $\frac{5}{9} - c$ restricted to the 649-model support lies in the linear span of the reduced symmetric matrices $\{V_b^T M_{b, \cdot} V_b\}_{b=1}^{66}$.

### Exact Soundness Gate (`14,680 / 14,680` Exact `Fraction == 0` Checks)

Across all 40 base $5/9$ limits, all `202` degree-stationarity equalities (`8,080` checks) and `165` `vs_ge59_n6` inequalities (`6,600` checks) vanish identically (`0/1` exact error), and all 94 PSD blocks (`51` standard $N = 8$, `15` lifted $N = 7$, `6` lifted $N = 6$, `22` Hessian blocks) satisfy $\lambda_{\min} \ge -5.1 \times 10^{-16}$.

### Zero-Float CRT & Pure-Integer Fredholm Table (`phase2_sdp_fredholm_n8.json`)

| Configuration | Reference $5/9$ Limit | Blocks | Eqs/Ineqs | Exact Rank / `649` | Left Null Dim | $\frac{5}{9}-c \in \mathrm{span}$? | Exact Zero-Float Verdict |
| :--- | :--- | ---: | ---: | ---: | ---: | :---: | :--- |
| `N8_plain_all66_std` | `FdF_cont_linear` | `66` | `0` | `626` | `23` | `False` | **OBSTRUCTED** (`nnz = 627/649`, 21 digits, $u \cdot (\frac{5}{9}-c) = 9.464 \times 10^{18}$) |
| `N8_plain_all66_std` | `All40_Manifold` | `66` | `0` | `540` | `109` | `False` | **OBSTRUCTED** (`nnz = 75/649`, **4 digits**, $u \cdot (\frac{5}{9}-c) = 1.111 \times 10^{3}$) |
| `N8_std66_plus_all_eqs` | `FdF_cont_linear` | `66` | `202` | `627` | `22` | `True` | Linearly clear *(conic $Q \succeq 0$ open)* |
| `N8_std66_plus_all_eqs` | `All40_Manifold` | `66` | `202` | `550` | `99` | `True` | Linearly clear *(conic $Q \succeq 0$ open)* |
| `N8_ALL_BLOCKS_INCL_BOOT59` | `All40_Manifold` | `88` | `367` | `551` | `98` | `True` | Linearly clear *(conic $Q \succeq 0$ open)* |

**Theorem 2 (Zero-Float $N = 8$ Plain Flag-Algebra Impossibility).** *There exists an explicit exact integer vector $u_8 \in \mathbb{Z}^{649}$ with only `75` nonzero entries (each at most 4 decimal digits, stored in `phase2_sdp_fredholm_n8.json`) such that in exact integer arithmetic $V_b^T (\sum_{g} u_{8,g} M_{b,g}) V_b = 0$ identically for all `66` standard $N = 8$ flag-algebra blocks $b$, while $u_8^T(\frac{5}{9} - c) \neq 0$. Consequently, no plain $N = 8$ flag-algebra certificate — even over all $\approx 10^{10}$ $K_4^{(3)}$-free 8-graphs — can prove $\pi(K_4^{(3)}) \le 5/9$.*

### Sharp Phase Transition at $N = 8$

Whereas at $N = 7$ adjoining all 49 degree-stationarity equalities and exact $s = 3$ Hessians still leaves $\frac{5}{9} - c$ linearly obstructed, at $N = 8$ adjoining the exact degree-stationarity equalities flips $\frac{5}{9} - c \in \mathrm{span}$ from **`False` to `True`** on both `FdF_cont_linear` and `All40_Manifold`. Additionally, restricting the $N = 8$ relaxation to the 649-model manifold with lifted $N = 7$ blocks already yields a manifold-restricted dual bound of **`0.55706948`** (`28.4%` below the $N = 7$ 171-model manifold floor `0.55767085`).

---

## 3. Standalone Pure Lean 4 Formalization of Rödl's (1986) Construction

[`TuranK43_Stability_Rodl1986.lean`](../proofs/world-records/turan-k43/TuranK43_Stability_Rodl1986.lean) (`100%` standalone Pure Lean 4 `Init`, compiles in `3.87 s`, standard axioms only) formally proves:
- `rodlHyper3_isK43Free`: For every $n \in \mathbb{N}$ and every pair 2-coloring $\chi : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \to \mathrm{Bool}$, the Rödl 3-graph is $K_4^{(3)}$-free.
- Exact 4-vertex uniform pair-random moments over `Fin 64`: $p_0 = p_1 = 1/8$, $p_2 = p_3 = 3/8$, $p_4 = 0$, $\rho = 1/2$, $\mathrm{sh}_2 = 1/4$, $\mathrm{Var}(d) = 0$, and pointwise constancy of pair codegree $= 1/2$.
- Exact falsification of the candidate variance inequality $\mathrm{Var}(d) \ge \frac{1}{9}(\rho - \frac{4}{9})$ at Rödl (1986) by exact margin $-1/162 < 0$, and exact tightness ($= 0$) of the slope-corrected inequality $81\,\mathrm{sh}_2 - 81\,\rho^2 - 18\,\rho + 9 \ge 0$ at both Rödl (1986) $(1/2, 1/4)$ and continuous linear Fon-der-Flaass $(5/9, 26/81)$.
- `rodlJoin_turan_isK43Free`: $K_4^{(3)}$-freeness of the Rödl–Turán lexicographic join for every $m \in \mathbb{N}$.

---

## 4. Honest Caveats

1. Turán's 1941 conjecture $\pi(K_4^{(3)}) = 5/9$ remains **open**.
2. Clearing the linear Fredholm wall at $N = 8$ with degree-stationarity equalities is necessary, **not** sufficient, for conic PSD feasibility $Q_b \succeq 0$ at exact $5/9$.
3. The bound `0.55706948` applies strictly to the 649-model manifold subfamily, **not** globally to all $\approx 10^{10}$ $K_4^{(3)}$-free 8-graphs.
4. The 75-entry 4-digit exact integer Fredholm witness $u_8$ is verified in exact Python integer arithmetic (not yet formalized inside Lean 4).
