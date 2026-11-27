# Turán's 1941 Tetrahedron Problem $\pi(K_4^{(3)})$: Exact $N = 8$ 649-Manifold Compression, Rank-32 Law, Zero-Float Fredholm Impossibility & Standalone Lean 4 Rödl (1986) Proof

## Summary of Verified Results

1. **15,400,000$\times$ Exact Compression on the Continuous $5/9$ Extremal Manifold at $N = 8$ (`phase1_manifold_n8.json`):**
   - While there are $\approx 10^{10}$ non-isomorphic $K_4^{(3)}$-free 8-vertex 3-graphs, the entire continuous $5/9$ extremal manifold lives on **exactly `649`** 8-vertex 3-graphs (`|M8_hered_170| = |M8_S2_40| = 649`; zero extra hereditary 8-graphs beyond the 40 known $5/9$ constructions, and even the single continuous linear Fon-der-Flaass limit realizes all `649/649` models).
   - **Exact $\mathbb{Q}$-rank law $2^{N-3}$ confirmed at $N = 8$:** `rank = 32 = 2^5` (`affine dim = 31`), verified identically by exact `Fraction` RREF and $\mathbb{F}_{2^{61}-1}$ arithmetic across all 40 base constructions and 14 additional enriched 5/6/7/8-step staircases and continuous hybrids (`54` constructions total).
2. **First-Ever Exact Zero-Float $N = 8$ Plain Flag-Algebra Impossibility Theorem (`phase2_sdp_fredholm_n8.json`):**
   - Across **all 66 standard $N = 8$ PSD blocks** ($t = 0 \dots 6$), attaining exact $\pi(K_4^{(3)}) \le 5/9$ via plain $N = 8$ flag algebra is provably impossible.
   - Witnessed by an explicit exact integer left-null vector $u_8$ on `All40_Manifold` with only **`nnz = 75 / 649` nonzero entries (max 4 digits)** (and a 21-digit witness on the single continuous linear limit `fdf_cont_linear_p_1over2`), independently verified in exact Python `int` arithmetic ($V_b^T (\sum_g u_g M_{b,g}) V_b = 0$ across all 66 blocks, $14,680 / 14,680$ exact `Fraction == 0` soundness checks on all 40 limits).
   - **Sharp $N = 8$ Linear Phase Transition:** Unlike $N = 7$ (linearly obstructed even with all degree-stationarity equalities), adding $N = 8$ degree-stationarity equalities flips `5/9 - c ∈ span` from **`False → True`** on both `FdF_cont_linear` and `All40_Manifold` (conic PSD feasibility `Q ≥ 0` remains open).
3. **Standalone Pure Lean 4 `Init` Formalization of Rödl's (1986) Construction (`TuranK43_Stability_Rodl1986.lean`):**
   - Proves universal $K_4^{(3)}$-freeness `rodlHyper3_isK43Free`, exact 4-vertex uniform pair-random moments ($\rho = 1/2$, $\mathrm{sh}_2 = 1/4$, $\mathrm{Var}(d) = 0$), exact falsification of the candidate variance bound $\mathrm{Var}(d) \ge \frac{1}{9}(\rho - \frac{4}{9})$ by margin $-1/162$, exact tightness of the refined quadratic bound at both Rödl (1986) and Fon-der-Flaass, and $K_4^{(3)}$-freeness of the Rödl–Turán lexicographic join for all $m \in \mathbb{N}$.

## Files

- [`TuranK43_Stability_Rodl1986.lean`](TuranK43_Stability_Rodl1986.lean) — 100% standalone Pure Lean 4 `Init` proof (zero external imports, zero placeholders, zero compiler-trusted evaluation).
- [`phase1_manifold_n8.json`](phase1_manifold_n8.json) — Exact $N = 8$ 649-manifold support and $\mathbb{Q}$-rank-32 data.
- [`phase2_sdp_fredholm_n8.json`](phase2_sdp_fredholm_n8.json) — Exact soundness gate (`14,680` checks) and zero-float integer Fredholm impossibility witnesses.

## Honest Scope & Caveats

- Turán's 1941 conjecture $\pi(K_4^{(3)}) = 5/9$ remains **open**.
- Clearing the linear Fredholm obstruction at $N = 8$ with degree-stationarity equalities is necessary, **not** sufficient, for conic PSD feasibility at exact $5/9$.
- The banked manifold-restricted SDP bound `0.55706948` bounds the 649-model extremal subfamily, **not** all $\approx 10^{10}$ $K_4^{(3)}$-free 8-graphs.
- The 75-entry 4-digit $N = 8$ integer Fredholm witness is verified in exact Python integer arithmetic (not yet ported into Lean 4).
- See [`papers/04_turan_k43_n8_obstruction.md`](../../../papers/04_turan_k43_n8_obstruction.md).
