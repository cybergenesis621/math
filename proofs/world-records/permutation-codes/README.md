# Permutation & Binary Codes: Pure Lean 4 End-to-End Bound $A_C(6, 3) \le 37$ and Zero-Float $S_8$ Kendall-$\tau$ World Records

## Headline Verified Bounds

| Problem | Bound | Prior Benchmark | Improvement | Verification |
| :--- | :---: | :---: | :---: | :--- |
| **Cayley Permutation Codes $A_C(6, 3)$** | **$\le 37$** (exact `37.831965`) | $40$ (`arXiv:2611.14819v1` Table 2) | **$-3$ codewords** | **100% End-to-End Pure Lean 4 `Init`** (`102` modules, **zero `IsGramPSD` hypothesis**, dual-kernel audited) + verified size-23 witness |
| **Binary Codes $A_2(8, 3)$** | **$\le 21$** | $20$ (exact optimal) | Benchmark control | **100% End-to-End Pure Lean 4 `Init`** (`29` modules, **zero `IsGramPSD` hypothesis**, dual-kernel audited) + verified size-20 witness |
| **$S_8$ Kendall-$\tau$ Codes $P_K(8, 14)$** | **$\le 17$** (exact `17.511833`) | $25$ (Parvaresh et al., IEEE TIT 2025 Table II) | **$-8$ codewords ($-32\%$)** | Exact zero-float integer/rational 14-block SDP (`453.7 MB` RAM) |
| **$S_8$ Kendall-$\tau$ Codes $P_K(8, 13)$** | **$\le 23$** (exact `23.348988`) | $32$ (Parvaresh et al., IEEE TIT 2025) | **$-9$ codewords ($-28\%$)** | Exact zero-float integer/rational 14-block SDP (`592.3 MB` RAM) |
| **$S_8$ Kendall-$\tau$ Codes $P_K(8, 15)$** | **$\le 10$** (exact `10.6088`) | $10$ (Parvaresh et al., IEEE TIT 2025) | Matched | Exact zero-float integer/rational 14-block SDP (`406.6 MB` RAM) |

## Files

- [`audit_Cayley_AC_6_3_EndToEnd.json`](audit_Cayley_AC_6_3_EndToEnd.json) — Dual-kernel audit receipt for `cayley_AC_6_3_end_to_end : ∀ (C : List (Fin 720)), C.Nodup → IsCayleyPerm6Code C 3 → C.length ≤ 37` and non-vacuity witness `cayley_AC_6_3_witness23_valid` (`102` pure-Init modules, exact rational bound `10904321558951461511 / 288230376151711744 = 37.831965`, axioms `[propext, Classical.choice, Quot.sound]`).
- [`audit_BinaryCode_A2_8_3_EndToEnd.json`](audit_BinaryCode_A2_8_3_EndToEnd.json) — Dual-kernel audit receipt for `binary_A2_8_3_end_to_end` and `binary_A2_8_3_witness20_valid` (`29` pure-Init modules).
- [`s8_frontier_results.json`](s8_frontier_results.json) — Complete exact zero-float $S_8$ Cayley 2-point Character LP (`A_C(8, 3..6)`), 3-point positive-block probe (`A_C(8, 6) ≤ 36`), and Kendall-$\tau$ 14-block SDP frontier table (`P_K(8, 15..4)`), including soundness checks on published Parvaresh (2025) codes of sizes 8, 24, and 48 (`min_eig = 0.0`).

## Honest Scope & Caveats

- **$S_8$ Kendall-$\tau$ records ($P_K(8, 14) \le 17$, $P_K(8, 13) \le 23$):** Verified in exact zero-float integer/rational arithmetic (checked `i128` + arbitrary-precision rational checks), **not** yet compiled into Lean 4.
- **Unconverged smaller distances $P_K(8, 11 \dots 4)$:** Under a single-thread wall-time cap (`max_rounds = 8`), outer cutting planes did not exhaust all $\sim 10^4$ orbits; the zero-float verifier faithfully absorbed all residual orbit slack, yielding valid but loose upper bounds (recorded transparently in `s8_frontier_results.json`).
- **$S_8$ Cayley $A_C(8, 6)$:** Adding 6 positive subgroup 3-point blocks yielded exact `36.093731` ($\le 36$), honestly not improving the 2-point exact 22-irrep Character LP bound of `35`.
- The 102-module `Cayley_AC_6_3_EndToEnd` and 29-module `BinaryCode_A2_8_3_EndToEnd` Lean 4 shard trees can be archived as standalone release bundles alongside the audit receipts staged here.
