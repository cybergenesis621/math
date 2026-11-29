# Erdős Problem #128 (Sparse Half Conjecture): Exact Finite-Graph Bound $\beta(G) \le \frac{329}{12500} < \frac{27}{1024}$ in Pure Lean 4 (`Init` Only)

Standalone **39-module Pure Lean `4.33.1` (`Init` only, zero Mathlib)** formal proof establishing that for every finite triangle-free simple graph $G$ on $n \in \mathbb{N}$ vertices (with zero $O(1/n)$ error and no lower bound on $n$), there exists $S \subseteq V(G)$ with $|S| \ge \lfloor n/2 \rfloor$ such that

$$e(G[S]) \le \frac{329}{12500}\,n^2 = 0.02632\,n^2 < \frac{27}{1024}\,n^2.$$

## Verified Theorems (`lean/NutzV9_Erdos128_Kernel.lean`)

- **`NutzV9.Erdos128.erdos128_nutz_v9_bound`** — exact finite-graph bound (`[propext, Classical.choice, Quot.sound]`).
- **`NutzV9.Erdos128.beats_razborov_27_1024`** — `329 * 1024 < 27 * 12500` (zero axioms).

## One-Command Reproduction (`Lean 4.33.1`, Zero Mathlib)

```bash
python3 verify/lean_hygiene_audit.py --root proofs/world-records/erdos128-triangle-free/lean

python3 verify/compile_dag.py \
  --src-root proofs/world-records/erdos128-triangle-free/lean \
  --root-module NutzV9_Erdos128_Kernel \
  --theorem NutzV9.Erdos128.erdos128_nutz_v9_bound \
  --theorem NutzV9.Erdos128.beats_razborov_27_1024 \
  --jobs 4 --threads 1 --memory 4096
```

See [Paper 10](../../../papers/10_erdos128_triangle_free_lean4.md).
