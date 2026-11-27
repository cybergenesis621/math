# Turán's 1941 Tetrahedron Problem $\pi(K_4^{(3)})$: Exact $N = 7$ Record ($\le 0.5577721167$), Zero-Table C99 `__int128` Verifier, $N = 8$ Cone Bound & Fredholm Impossibility

## Summary of Verified Results

1. **New Exact $N = 7$ Upper Bound (`turan_k43_n7_0557772_cert.json`):**
   $$\pi(K_4^{(3)}) \;\le\; \frac{124\,940\,954\,130\,203}{224\,000\,000\,000\,000} \;\approx\; 0.5577721166526920 \;<\; 0.5577721167$$
   - Improves Jeong, Kim, Liu, and O (`arXiv:2609.27495v2`, 2026, $\le \frac{14993367693127837}{26880000000000000} \approx 0.5577889767$) by **`1.686 × 10⁻⁵`**, with **zero $N=6$ bootstrap assumption** (`U_boot_rational = null`), **`1,020` explicit exact integer PSD rank-1 factor vectors** ($Q_b = \sum_k v_k v_k^T \succeq 0$ by construction, scale $M = 8{,}000{,}000$), and all `23` link-density inequality multipliers $\ge 0$.
   - **Independently Verified From Scratch in ~13 Seconds (Zero External Tables, Zero Floats, Live in GitHub Actions CI):**
     [`verify/verify_turan_n7_all_models.c`](../../../verify/verify_turan_n7_all_models.c) (`~690` lines of portable zero-dependency C99) exhaustively enumerates all `23` canonical 5-graphs and all `964` canonical 6-graphs from scratch, builds every PSD matrix $Q_b = \sum_k v_k v_k^T$ directly from `turan_k43_n7_0557772_cert.json`, and evaluates $C(G) \cdot L$ in **exact `__int128` arithmetic** across all **`2,896,601`** min-degree $K_4^{(3)}$-free extensions — a mathematically complete superset of all **`1,295,600` non-isomorphic $K_4^{(3)}$-free 7-graphs**:
     - `Violations`: **`0`**
     - `Observed global max C(G) * L`: **`539744921842476960`** (bit-exact match to `max_C7` over `L_denom = 967680000000000000`)
     ```bash
     gcc -O3 -std=c99 -Wall -Wextra verify/verify_turan_n7_all_models.c -o verify_turan_n7
     ./verify_turan_n7 proofs/world-records/turan-k43/turan_k43_n7_0557772_cert.json
     ```
2. **$N = 8$ Cone-Pruned Exact Bound (`exact_ver_n8_cone_0557772104.json`):**
   - Tightens the exact rational bound further to $\frac{1686702843894217}{3024000000000000} \approx 0.5577721044623733$ (`violations_gt_target_T8 = 0`).
3. **15,400,000$\times$ Exact Compression on the Continuous $5/9$ Extremal Manifold at $N = 8$ (`phase1_manifold_n8.json`):**
   - While there are $\approx 10^{10}$ non-isomorphic $K_4^{(3)}$-free 8-vertex 3-graphs, the entire continuous $5/9$ extremal manifold lives on **exactly `649`** 8-vertex 3-graphs with exact $\mathbb{Q}$-rank **`32 = 2^5`** (`affine dim = 31`), verified across `54` constructions.
4. **First-Ever Exact Zero-Float $N = 8$ Plain Flag-Algebra Impossibility Theorem (`phase2_sdp_fredholm_n8.json`):**
   - Across **all 66 standard $N = 8$ PSD blocks** ($t = 0 \dots 6$), attaining exact $\pi(K_4^{(3)}) \le 5/9$ via plain $N = 8$ flag algebra is provably impossible, witnessed by an explicit **`75`-entry 4-digit exact integer Fredholm vector** ($14,680 / 14,680$ exact `Fraction == 0` soundness checks).
   - **Sharp $N = 8$ Linear Phase Transition:** Adding $N = 8$ degree-stationarity equalities clears the linear Fredholm obstruction (`False → True`), whereas $N = 7$ stays linearly obstructed even with all 49 equalities.
5. **Pure Lean 4 `Init` Formalizations (Compiled Green in GitHub Actions CI):**
   - [`lean/`](lean/): `TuranK43Kernel.lean` and `TuranK43_N5_19over32.lean` ($\pi(K_4^{(3)}) \le 19/32$ in Pure Lean 4 `Init`).
   - [`TuranK43_Stability_Rodl1986.lean`](TuranK43_Stability_Rodl1986.lean): Standalone Pure Lean 4 `Init` proof of Rödl's (1986) construction, exact pair-random moments ($\rho = 1/2, \mathrm{Var}(d) = 0$), and exact falsification of a candidate variance bound.
   - [Release `v1.0`](https://github.com/cybergenesis621/math/releases/tag/v1.0) (`TuranK43_N6_Razborov_98modules.tar.gz`): Complete `98+`-module Pure Lean 4 `Init` formalization of Razborov's $N = 6$ bound (`< 0.561666`).

## Honest Scope & Caveats

- Turán's 1941 conjecture $\pi(K_4^{(3)}) = 5/9$ remains **open**.
- The $N = 7$ (`0.5577721167`) bound is independently verified from scratch in exact `__int128` C99 (`verify/verify_turan_n7_all_models.c`, live in GitHub Actions CI) + exact Python `Fraction` (`verify/verify_turan_n7_cert.py`); full Lean 4 kernel formalization currently extends through $N = 6$ Razborov (`< 0.561666`).
- Clearing the linear Fredholm obstruction at $N = 8$ with degree-stationarity equalities is necessary, **not** sufficient, for conic PSD feasibility at exact $5/9$.
- See [`papers/04_turan_k43_n8_obstruction.md`](../../../papers/04_turan_k43_n8_obstruction.md).
