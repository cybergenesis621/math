# A First-Principles Lean 4 Proof of Ben Green's Open Problem 84 (`ultraflat_mod`) via Stepanov–Schmidt Hasse Derivatives and Katz's Degree-3 Character-Sum Bound

**Author:** `@cybergenesis621`  
**Artifact:** [`proofs/open-conjectures/Green84.green_84.variants.ultraflat_mod.lean`](../proofs/open-conjectures/Green84.green_84.variants.ultraflat_mod.lean) (`3,333` lines, `171,557` bytes, Lean `v4.33.1`)  
**Verification:** Lean `v4.33.1` kernel checked against pinned `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`[propext, Classical.choice, Quot.sound]`)

---

## 1. Problem Statement

Ben Green's Open Problem 84 (`[Gr24]`) asks whether there exist, for infinitely many moduli $q$, subsets $A_q \subset \mathbb{Z}/q\mathbb{Z}$ of asymptotic size $|A_q| \sim q^{1/3}$ whose nontrivial additive Fourier coefficients are uniformly bounded by $O(q^{1/6})$ (improving on the random construction bound $O(q^{1/6} \log q)$). In `google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/84.lean:150`), this is formalized as:

```lean
theorem green_84.variants.ultraflat_mod :
    ∃ Q : Set ℕ, Q.Infinite ∧ ∃ C : ℝ, ∃ A : (q : ℕ) → Finset (ZMod q),
      Tendsto (fun q ↦ (#(A q) : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3))
        (atTop ⊓ Filter.principal Q) (𝓝 1) ∧
      ∀ q ∈ Q, ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ C * (q : ℝ) ^ ((1 : ℝ) / 6)
```

---

## 2. Mathematical Construction & Proof Architecture

Take the infinite family of moduli $Q = \{ p^3 - 1 \mid p \text{ prime} \}$ and fix a primitive element $g \in \mathbb{F}_{p^3}^\times$ together with an element $\theta \in \mathbb{F}_{p^3}$ generating $\mathbb{F}_{p^3} / \mathbb{F}_p$ (so $\mathbb{F}_{p^3} = \mathbb{F}_p(\theta)$). Define the discrete-logarithm Sidon-type subset

$$A_{p^3 - 1} := \left\{ \log_g(\theta + t) \bmod (p^3 - 1) \;\middle|\; t \in \mathbb{F}_p \right\} \subset \mathbb{Z}/(p^3 - 1)\mathbb{Z}.$$

1. **Cardinality & Asymptotics:** Since $\theta \notin \mathbb{F}_p$, the map $t \mapsto \theta + t$ is injective into $\mathbb{F}_{p^3}^\times$, giving $|A_{p^3 - 1}| = p$. For $q = p^3 - 1$,
   $$\left(\frac{p}{q^{1/3}}\right)^3 = \frac{p^3}{p^3 - 1} = 1 + \frac{1}{q} \longrightarrow 1 \quad (q \to \infty).$$
2. **Reduction to Multiplicative Character Sums over $\mathbb{F}_{p^3}$:** For every $r \in \mathbb{Z}/q\mathbb{Z} \setminus \{0\}$, the additive Fourier coefficient $\sum_{a \in A_q} e(ra/q)$ equals the nontrivial multiplicative character sum
   $$S(\chi) = \sum_{t \in \mathbb{F}_p} \chi(\theta + t),$$
   where $\chi : \mathbb{F}_{p^3}^\times \to \mathbb{C}^\times$ is the nontrivial multiplicative character induced by $g \mapsto e(r / (p^3 - 1))$.
3. **Self-Contained Proof of Katz's Degree-3 Bound ($|S(\chi)| \le 2\sqrt{p}$):** Rather than invoking étale cohomology or Mathlib formal power series (`PowerSeries`), the Lean 4 proof establishes Katz's theorem (1989) completely from elementary algebra and finite fields:
   - **Polynomial Euler product in $\mathbb{C}[X]$ (zero `PowerSeries`):** Defines the $L$-function directly as a degree-2 complex polynomial $L(\chi, T) = (1 - \alpha T)(1 - \beta T) \in \mathbb{C}[X]$ via the finite-modulus Euler product over monic polynomials in $\mathbb{F}_p[x]$, establishing the Newton power-sum identity $S_k(\chi) = -(\alpha^k + \beta^k)$ for every extension degree $k \ge 1$.
   - **Characteristic-independent Stepanov–Schmidt method (`Polynomial.hasseDeriv`):** Constructs an auxiliary polynomial in $\mathbb{F}_{p^k}[x]$ vanishing to high order at the points of the Kummer curve $y^d = \theta + x$ using Hasse derivatives (working uniformly in every prime characteristic $p \ge 2$, including $p = 2, 3$ where ordinary derivatives vanish).
   - **Elementary root-radius extraction (`norm_le_of_pow_add_pow_le`):** From the Stepanov–Schmidt upper bound $|S_k(\chi)| \le C_0 p^{k/2}$ for all sufficiently large $k$, deduces $|\alpha| \le \sqrt{p}$ and $|\beta| \le \sqrt{p}$, hence $|S(\chi)| = |\alpha + \beta| \le 2\sqrt{p} \le 3 (p^3 - 1)^{1/6}$ for every prime $p \ge 2$.

---

## 3. Kernel Verification

- **File:** [`proofs/open-conjectures/Green84.green_84.variants.ultraflat_mod.lean`](../proofs/open-conjectures/Green84.green_84.variants.ultraflat_mod.lean) (`3,333` lines, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- **Axiom audit (`#print axioms Green84.green_84_ultraflat_mod_solution`):** `[propext, Classical.choice, Quot.sound]`.
- **Kernel verification:** Compiles cleanly with zero errors and zero warnings against pinned `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53` on Lean `v4.33.1`.
- **Context note:** The underlying mathematical idea (discrete-log subsets via Katz's character sum bound for $q = p^3 - 1$) originates with Katz (1989) and Ruzsa / Ben Green's discussion of Problem 84; this artifact provides the first complete, self-contained, zero-`sorry` Lean 4 formalization of both Katz's degree-3 bound (via Stepanov–Schmidt Hasse derivatives) and `Green84.green_84.variants.ultraflat_mod`.
