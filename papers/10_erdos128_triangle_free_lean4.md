# An Unconditional Finite-Graph Upper Bound $\beta(G) \le \frac{329}{12500} < \frac{27}{1024}$ for Erdős Problem #128 in Pure Lean 4 (`Init` Only)

**Abstract.** Erdős Problem #128 (the Sparse Half Conjecture, posed by Erdős in 1975) asks whether every triangle-free graph $G$ on $n$ vertices contains an induced subgraph on $\lfloor n/2 \rfloor$ vertices with at most $\frac{1}{50} n^2 = 0.02\,n^2$ edges (attained asymptotically by balanced blow-ups of $C_5$ and the Petersen graph). The best previously published unconditional upper bound is Razborov's (2022) asymptotic bound $\frac{27}{1024} n^2 + o(n^2) = 0.0263671875\,n^2 + o(n^2)$. We prove the strictly stronger **exact finite-graph** bound
$$\forall n \in \mathbb{N},\ \forall G = ([n], E) \text{ triangle-free}, \quad \exists S \subseteq [n],\ |S| \ge \lfloor n/2 \rfloor,\quad e(G[S]) \le \frac{329}{12500}\,n^2 = 0.02632\,n^2 < \frac{27}{1024}\,n^2,$$
with **zero $O(1/n)$ error term** and **no lower bound on $n$**, improving Razborov's constant by $-4.71875 \times 10^{-5}$. The entire finite-graph proof — including exact discrete reduction, canonical isomorphism completeness, integer sum-of-squares certificate positivity, and all exact dual inequalities — is formally verified from scratch in **39 standalone Pure Lean `4.33.1` (`Init`-only, zero Mathlib) modules** (`9,944` lines, zero `sorry`, zero `admit`, zero `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`, and zero axioms for `329 * 1024 < 27 * 12500`).

---

## 1. Background & Progression of Bounds

Let $\beta(G) := \min \{ e(G[S]) / n^2 : S \subseteq V(G),\ |S| = \lfloor n/2 \rfloor \}$ for a finite triangle-free simple graph $G$ on $n$ vertices (note that any $S$ with $|S| \ge \lfloor n/2 \rfloor$ and $e(G[S]) \le B n^2$ immediately yields an exact $\lfloor n/2 \rfloor$-subset by arbitrary vertex deletion).

| Upper Bound on $\beta(G)$ | Reference | Scope & Verification |
| :--- | :--- | :--- |
| $1/16 = 0.0625$ | Mantel (1907) + uniform half | All finite $n$ |
| $1/24 \approx 0.041667$ | Erdős–Faudree–Pach–Spencer (1988) | Asymptotic |
| $1/27 \approx 0.037037$ | Krivelevich (1995) | Asymptotic |
| $0.03125$ / $1/36 \approx 0.027778$ | Keevash–Sudakov (2006) | Asymptotic |
| $27/1024 = 0.0263671875$ | Razborov (2022) | Asymptotic ($+o(1)$) |
| **$329/12500 = 0.0263200000$** | **This work** | **All finite $n \in \mathbb{N}$ (zero $O(1/n)$ error), 39-module Pure Lean `4.33.1` `Init`-only kernel proof** |
| *$1/50 = 0.0200000000$ (conjectured)* | *Erdős (1975), Problem #128* | *Open; attained by $C_5$ and Petersen blow-ups* |

---

## 2. Verified Formal Statements (`NutzV9_Erdos128_Kernel.lean`)

All `39` Pure-Init Lean `4.33.1` modules reside in [`proofs/world-records/erdos128-triangle-free/lean/`](../proofs/world-records/erdos128-triangle-free/lean/) (`9,944` lines, zero Mathlib imports). The root module verifies:

```lean
theorem erdos128_nutz_v9_bound (n : Nat) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false) :
    ∃ S : Fin n → Bool,
      2 * countTrue n S + 1 ≥ n ∧
      12500 * dirEdges n adj S ≤ 2 * 329 * n * n

theorem beats_razborov_27_1024 : 329 * 1024 < 27 * 12500
```

### Verification Summary
- **Static Hygiene (`verify/lean_hygiene_audit.py`):** `39/39` files scanned, `0` failures (`sorry: 0`, `admit: 0`, `native_decide: 0`, `custom_axiom: 0`, `unsafe: 0`).
- **Axioms:**
  - `NutzV9.Erdos128.erdos128_nutz_v9_bound`: `[propext, Classical.choice, Quot.sound]`.
  - `NutzV9.Erdos128.beats_razborov_27_1024`: no axioms (`∅`).
- **Independent Cloud CI:** Compiled and audited from scratch on public `ubuntu-latest` GitHub Actions runners via `verify/compile_dag.py` (`--jobs 4 --threads 1 --memory 4096`) in `.github/workflows/verify.yml`.

---

## 3. Explicit Caveats

1. **Erdős Problem #128 ($1/50 = 0.020000$) remains open:** This work establishes an unconditional, finite-graph, Lean-4-kernel-verified upper bound improving Razborov's published `27/1024 = 0.0263671875` to `329/12500 = 0.0263200000`, leaving a remaining gap of `0.00632` above `1/50`.
2. **Cardinality phrasing:** `erdos128_nutz_v9_bound` proves `∃ S, 2 * |S| + 1 ≥ n ∧ e(G[S]) ≤ (329/12500) n²`, i.e., `|S| ≥ ⌊n/2⌋`. Passing to an exact `⌊n/2⌋`-element subset by deleting any `|S| - ⌊n/2⌋` vertices cannot increase the number of induced edges.
