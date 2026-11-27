# Binary and Ternary Sidon Sets via Rank-Reduced Fibered Vertical-Bundles over Gold APN Complements (Pure Lean 4 Verification)

**Author:** `@cybergenesis621` (`nütz`)  
**Artifacts:** [`proofs/world-records/binary-ternary-sidon/`](../proofs/world-records/binary-ternary-sidon/) (`7` standalone Pure Lean 4 files, zero Mathlib, `#print axioms` strictly `[propext]` only, plus `5` witness JSONs)

---

## 1. Main Results

A subset $S \subset \mathbb{F}_q^t$ is a **Sidon set** (equivalently an affine 2-cap / parity-check columns of a linear code of minimum distance $\ge 5$ or $\ge 6$ after prepending an all-ones coordinate) if all pairwise sums $x + y$ ($x, y \in S$ unordered, $x \neq y$ for $q = 2$) are distinct.

Using a general algebraic construction — **Rank-Reduced Fibered Vertical-Bundles over Gold APN Complements** — we obtain improved lower bounds across all five consecutive odd dimensions $t \in \{17, 19, 21, 23, 25\}$ over $\mathbb{F}_2$ (improving Czerwinski & Pott, *JCTA* 220, 2026 / `arXiv:2411.12911v3` Table 28, and Redman & Thornburgh, `arXiv:2501.11184v1` Section 5), together with a certified size-`92` Sidon set in $\mathbb{F}_3^9$ (beating the `codetables.de` `[122, 112, 5]_3` dual affine section ceiling of `91` and the Huang–Tai–Wang 2019 bound of `82`):

| Ambient Space | Prior Best (2026) | Certified Size | Gain | Implied Linear Codes | Pure Lean 4 Certificate (`[propext]` only) |
| :--- | :---: | :---: | :---: | :--- | :--- |
| $\mathbb{F}_2^{17}$ | `279` (`2501.11184`; *JCTA*: `278`) | **`288`** | `+9` (`+10` vs *JCTA*) | `[288, 270, 6]_2`, `[287, 270, 5]_2` | [`Sidon_F2_17_K288.lean`](../proofs/world-records/binary-ternary-sidon/Sidon_F2_17_K288.lean) & [`..._Direct.lean`](../proofs/world-records/binary-ternary-sidon/Sidon_F2_17_K288_Direct.lean) |
| $\mathbb{F}_2^{19}$ | `552` (*JCTA* 2026) | **`555`** | `+3` | `[555, 535, 6]_2`, `[554, 535, 5]_2` | [`Sidon_F2_19_K555.lean`](../proofs/world-records/binary-ternary-sidon/Sidon_F2_19_K555.lean) |
| $\mathbb{F}_2^{21}$ | `1069` (`2501.11184`; *JCTA*: `1068`) | **`1078`** | `+9` (`+10` vs *JCTA*) | `[1078, 1056, 6]_2`, `[1077, 1056, 5]_2` | [`Sidon_F2_21_K1078.lean`](../proofs/world-records/binary-ternary-sidon/Sidon_F2_21_K1078.lean) |
| $\mathbb{F}_2^{23}$ | `2112` (*JCTA* 2026) | **`2119`** | `+7` | `[2119, 2095, 6]_2`, `[2118, 2095, 5]_2` | [`Sidon_F2_23_K2119.lean`](../proofs/world-records/binary-ternary-sidon/Sidon_F2_23_K2119.lean) |
| $\mathbb{F}_2^{25}$ | `4187` (`2501.11184`; *JCTA*: `4186`) | **`4188`** | `+1` (`+2` vs *JCTA*) | `[4188, 4162, 6]_2`, `[4187, 4162, 5]_2` | [`Sidon_F2_25_K4188.lean`](../proofs/world-records/binary-ternary-sidon/Sidon_F2_25_K4188.lean) |
| $\mathbb{F}_3^9$ | `91` (`codetables.de` dual; HTW: `82`) | **`92`** | `+1` (`+10` vs HTW) | Affine 2-cap in $\mathrm{AG}(9, 3)$ | [`Sidon_F3_9_K92_R2.lean`](../proofs/world-records/binary-ternary-sidon/Sidon_F3_9_K92_R2.lean) |

---

## 2. Algebraic Construction: Rank-Reduced Fibered Vertical-Bundles

In $\mathbb{F}_2^{2m+1}$ ($m \ge 8$), let $F(x) = x^{2^k+1}$ with $\gcd(k, m) = 1$ be a Gold APN monomial on $\mathbb{F}_{2^m}$, and place the graph $A_0 = \{(x, F(x), 0) : x \in \mathbb{F}_{2^m}\}$ on slice $0$ (size $2^m$). Every pairwise XOR $(\Delta a, \Delta b)$ of $A_0$ satisfies $\Delta a \neq 0$ and $\operatorname{Tr}(\Delta b / F(\Delta a)) = m \bmod 2$.

Instead of placing a single vertical fiber ($r = 1$) or imposing full-rank cross-fiber constraints on slice $1$, we select a base set $X = \{x_1, \dots, x_r\} \subset \mathbb{F}_{2^m}$ ($r = 6$) whose inverse-Gold linear functionals $y \mapsto \operatorname{Tr}(y / F(x_i \oplus x_j))$ exhibit $\mathbb{F}_2$-linear dependencies. This expands each fiber's admissible affine subspace $V_i$ from dimension $m - 5$ up to $m - 4$ or $m - 3$, allowing $r = 6$ simultaneous Sidon fibers $Y_i \subset V_i$ with pairwise disjoint internal difference sets $Y_i \oplus Y_i$:

- $\mathbb{F}_2^{17}$ (`288 = 256 + 32`): $F(x) = x^9$, primitive polynomial `285`, $X = [0, 1, 47, 94, 169, 240]$, fiber sizes $[5, 5, 5, 7, 5, 5]$.
- $\mathbb{F}_2^{19}$ (`555 = 512 + 43`): $F(x) = x^3$, primitive polynomial `529`, $X = [0, 1, 3, 102, 388, 393]$, fiber sizes $[5, 7, 7, 9, 8, 7]$.
- $\mathbb{F}_2^{21}$ (`1078 = 1024 + 54`): $F(x) = x^3$, primitive polynomial `1033`, $X = [0, 1, 303, 437, 537, 710]$, fiber sizes $[9, 9, 9, 9, 9, 9]$.
- $\mathbb{F}_2^{23}$ (`2119 = 2048 + 71`): $F(x) = x^3$, primitive polynomial `2053`, $X = [0, 1, 462, 1738, 1827, 1924]$, fiber sizes $[12, 15, 9, 12, 12, 11]$.
- $\mathbb{F}_2^{25}$ (`4188 = 4096 + 92`): $F(x) = x^{33}$, primitive polynomial `4179`, $X = [0, 1, 904, 1661, 2614, 3258]$, fiber sizes $[16, 15, 15, 15, 20, 11]$.

---

## 3. Standalone 1-Command Verification (Zero Mathlib)

Every certificate file compiles directly with Lean 4 alone (`lean --threads=1 --memory=1100 <file>.lean`), uses **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, depends only on `[propext]` (not even `Classical.choice` or `Quot.sound`), and includes an explicit 1-point-corrupted negative control theorem confirming the predicate rejects non-Sidon sets:

```bash
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_17_K288_Direct.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_17_K288.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_19_K555.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_21_K1078.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_23_K2119.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F2_25_K4188.lean
lean --threads=1 --memory=1100 proofs/world-records/binary-ternary-sidon/Sidon_F3_9_K92_R2.lean
```

**Scope note:** On smaller ambient dimensions tested in the same study ($\mathbb{F}_2^{11}=48$, $\mathbb{F}_2^{12}=66$, $\mathbb{F}_2^{13}=82$, $\mathbb{F}_3^7=34$, and $C_6^4/C_6^5$ zero-sum constants), existing 2026 records were matched but not improved.
