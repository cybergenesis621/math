# Erdős (1962) $K_5$ Ramsey Multiplicity Constant ($C_{89b}$): New Upper Bound & Pure Lean 4 Proof

## Headline Result

For the Ramsey multiplicity constant of $K_5$,
$$C_{89b} := \lim_{n \to \infty} \min_{c : E(K_n) \to \{0,1\}} \frac{k_5(c)}{\binom{n}{5}},$$
we construct a 512-part **Rank-2 Bilinear Non-Cayley Quartic $C_4$-Frustration Balanced Sign-Refinement** step graphon $W_{512}$ with exact rational entries $\{0, 141/457, 1\}$ and prove in **100% standalone Pure Lean 4 `Init`** (zero Mathlib, zero external imports) that for every $N \ge 5$, there exists a symmetric 2-edge-coloring $c$ of $K_N$ satisfying:

$$C_{89b} \le \frac{62996970773869175491}{38208246329257435856896} = 0.0016487794344445\ldots < 0.001648779435.$$

This strictly improves the prior best upper bound `Pin2026r4` ($15058298592194934908767847 / 9131939205947984819238469632 = 0.0016489705256017\ldots$) by $-1.910911572138 \times 10^{-7}$ (rational comparison proved with **zero axioms**).

## Files

- [`Erdos_C89b_Breakthrough.lean`](Erdos_C89b_Breakthrough.lean) — Standalone 4,964-line Pure Lean 4 `Init` proof (SHA-256: `21ecda32282b9c6766e4be6485ba81c1971f3629564c65808444fc886b6f4385`).
- [`audit_Erdos_C89b_Breakthrough.json`](audit_Erdos_C89b_Breakthrough.json) — Dual-kernel verification receipt (`1,137` replayed constants, `110.661 s` compile under `--threads=1 --memory=1100`).

## Local Verification (Zero Dependencies Beyond Lean 4)

```bash
lean --threads=1 --memory=1100 proofs/world-records/erdos-c89b-k5-ramsey/Erdos_C89b_Breakthrough.lean
```

Main verified theorems:
- `ErdosC89b.erdos_1962_k5_ramsey_multiplicity_new_world_record` — axioms `[propext, Classical.choice, Quot.sound]`
- `ErdosC89b.beats_live_nov2026_world_record_Pin2026r4` — **0 axioms**
- `ErdosC89b.erdos_1962_k5_ramsey_multiplicity_decimal_bound` — axioms `[propext, Classical.choice, Quot.sound]`
- `ErdosC89b.choose5_formula` — axioms `[propext, Quot.sound]`

## Honest Scope & Caveats

- This is a new upper bound and the first kernel-verified formal proof for $C_{89b}$, not a determination of the exact constant (which remains open in $[0.001524, 0.001648779435]$).
- A second balanced sign-refinement pass at $N = 1024$ over the remaining fractional edges of $W_{512}$ found no further negative quartic direction.
- See [`papers/02_erdos_1962_k5_ramsey_c89b.md`](../../../papers/02_erdos_1962_k5_ramsey_c89b.md) for the complete mathematical derivation.
