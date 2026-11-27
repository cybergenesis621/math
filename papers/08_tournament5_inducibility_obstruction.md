# Five-Vertex Tournament Inducibility: Exact $N = 8$ Plain Flag-Algebra Obstruction for $T_5[10]$, Primal–Dual Bounds on Non-Strong Classes, and Pure Lean 4 Certification

**Author:** `@cybergenesis621` (`nütz`)  
**Artifacts:** [`proofs/world-records/tournament-inducibility/`](../proofs/world-records/tournament-inducibility/) (inline `N = 6` Pure Lean 4 proofs + $N = 8$ exact Fredholm witness JSON) and GitHub Release `v1.0` (`Tourn5_N7_Uncond_267modules.tar.gz`, containing all `267` dual-kernel Pure Lean 4 `Init` modules + the full `6.98 MB` $N = 8$ exact rational certificate)

---

## 1. Context & Open Problems

Coregliano, Parente & Sato (*EJC* 26(1) #P1.44, 2019; `arXiv:1505.05200`) determined the inducibility of 5 of the 6 strongly connected 5-vertex tournaments, leaving the 6th strongly connected tournament — **`T5[10]`** (score sequence `(1,2,2,2,3)`, $c_3 = 4$, prime/indecomposable, uniquely induced on all 21 5-subsets of the Paley tournament $P_7$) — open, with conjectured extremizer `Paley_7_REC` achieving exact density $3/20 = 0.15$. Furthermore, no prior published work provides tight primal–dual bounds for the three non-strongly-connected 5-vertex reversal classes `T5[1]/T5[7]`, `T5[2]`, and `T5[3]/T5[8]`.

---

## 2. Main Findings

### 2.1 `T5[10]`: $N = 8$ Exact Upper Bound & Plain $N = 8$ Fredholm Impossibility Theorem

1. **Exact Zero-Float $N = 8$ Upper Bound (All 6,880 Tournaments):** Over all `3,528` arc-reversal classes (`6,880` unlabeled 8-vertex tournaments), an exact-rational $LDL^T$ certificate (`t5_10_n8_polish5e7_exact_cert.json` in Release `v1.0`) proves
   $$I(T_5[10]) \le \frac{7560355311826402784662111549}{50400000000000000000000000000} = 0.150007049838\ldots,$$
   reducing the gap to $3/20$ to $7.050 \times 10^{-6}$ ($1.47\times$ tighter than plain $N = 7$).
2. **Exact Zero-Float Plain $N = 8$ Obstruction Theorem ([`t5_10_n8_obstruction_theorem.json`](../proofs/world-records/tournament-inducibility/t5_10_n8_obstruction_theorem.json)):** Across all `56` reversal-quotiented plain $N = 8$ Flag-Algebra Cauchy–Schwarz blocks ($t \in \{0, 2, 4, 6\}$), the active-support linear operator on `Paley_7_REC`'s 186-model support has rank `182 / 186` (left-nullity `4`). An explicit pure-integer Fredholm witness $u$ (`47` nonzeros, $\max |u_i| = 128$, $\sum u_i = 0$) satisfies
   $$V_b^T \left(\sum_g u_g M_{b, g}\right) V_b = 0 \quad \text{identically for all } 56/56 \text{ blocks}, \qquad u^T\!\left(\tfrac{3}{20} - c\right) = \tfrac{57}{14} \neq 0.$$
   By the Fredholm alternative, **no finite plain $N = 8$ Flag-Algebra SDP certificate can attain a zero-epsilon proof $I(T_5[10]) \le 3/20$** (the true plain $N = 8$ SDP floor lies at $3/20 + \approx 3 \times 10^{-8}$, proving stability/blow-up induction or $N \ge 9$ is mathematically necessary).

### 2.2 Complete 5-Vertex Tournament Landscape & Dual-Kernel Pure Lean 4 Certification

| Reversal Class | Strong? | Primal Lower Bound | Unconditional Exact `LDL^T` UB | Gap | Pure Lean 4 `Init` Proof (Zero Mathlib) |
| :--- | :---: | :--- | :--- | :--- | :--- |
| `T5[4]` | Yes | `1/16` | `0.0625046158` ($N=6$) | `4.62e-6` | Inline (`FlagSDP_R2_Tourn5_T4_OneSixteenth_N6.lean`) |
| `T5[5]` | Yes | `5/16` | **`5/16` (exact)** ($N=6$) | **`0`** | Inline (`FlagSDP_R2_Tourn5_T5_FiveSixteenths_N6.lean`) |
| `T5[6]` ($R_5$) | Yes | `1/16` | `0.0625132852` ($N=6$) | `1.33e-5` | Inline (`FlagSDP_R2_Tourn5_R5_OneSixteenth_N6.lean`) |
| `T5[9]` | Yes | `15/128` | **`15/128` (exact)** ($N=6$) | **`0`** | Inline (`FlagSDP_R2_Tourn5_T9_15over128_N6.lean`) |
| `T5[11]` | Yes | `3/8` | `0.3751175010` ($N=6$) | `1.18e-4` | Inline (`FlagSDP_R2_Tourn5_T11_ThreeEighths_N6.lean`) |
| **`T5[10]`** | **Yes** | `3/20 = 0.15` | `0.1500070498` ($N=8$); `0.15001008` ($N=7$ Lean) | `7.05e-6` | Release `v1.0` (`FlagSDP_R2_Tourn5_T10_N7_Uncond`, 32 shards) |
| **`T5[1]`/`T5[7]`** | No | `0.1293770752` | `0.1293772370` ($N=7$) | `1.62e-7` | Release `v1.0` (`FlagSDP_R2_Tourn5_T1_N7_Uncond`, 96 shards) |
| **`T5[2]`** | No | `0.0920401610` | `0.0920836323` ($N=7$) | `4.35e-5` | Release `v1.0` (`FlagSDP_R2_Tourn5_T2_N7_Uncond`, 32 shards) |
| **`T5[3]`/`T5[8]`** | No | `0.2048657681` | `0.2057881058` ($N=7$) | `9.22e-4` | Release `v1.0` (`FlagSDP_R2_Tourn5_T3_N7_Uncond`, 96 shards) |

All `267` Pure Lean 4 `Init` modules (`0` Mathlib, `0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) are archived in Release `v1.0` (`Tourn5_N7_Uncond_267modules.tar.gz`) for complete from-scratch compilation.

**Scope note:** $I(T_5[10]) = 3/20$ remains open; the Lean 4 theorems verify the exact rational $LDL^T$ flag-algebra slack inequalities over `CoreKernel` (bridging raw isomorphism tables remains downstream, identical to `TuranK43_N6_Razborov`).
