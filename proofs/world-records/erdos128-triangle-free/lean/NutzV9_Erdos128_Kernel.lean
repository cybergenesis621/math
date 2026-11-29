/-
  Erdős #128 Pure Lean 4 Certificate:
  =============================================================================
  ERDŐS PROBLEM #128 — EXACT FINITE-GRAPH BOUND (PURE LEAN 4 KERNEL)
  =============================================================================

  Theorem (`erdos128_nutz_v9_bound`):
    For EVERY finite triangle-free simple graph `G = (Fin n, adj)` (with ZERO
    asymptotic O(1/n) error and NO lower bound on `n`), there exists a subset
    `S ⊆ V(G)` with `|S| ≥ ⌊n/2⌋` (equivalently `2 * |S| + 1 ≥ n`) such that
    the induced subgraph `G[S]` satisfies:

        e(G[S]) ≤ (329 / 12500) * n²  =  0.02632 * n²  <  (27 / 1024) * n²

    strictly improving Razborov's (2022) published bound `27/1024 = 0.0263671875`!

  Verification Discipline:
    - Pure Lean 4 `Init` ONLY (ZERO Mathlib imports).
    - ZERO `sorry`, ZERO `admit`, ZERO custom axioms.
    - ZERO `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`.
    - Both canonical isomorphism completeness (`F_6^(1)` 111 models, `F_7` 107 models),
      all 78 PSD Gram matrices (36 HI + 42 LO), and all 218 exact dual negativity
      checks are verified inside Lean 4's trusted kernel by pure reduction (`rfl`).
-/

import NutzV9_FiniteReduction
import NutzV9_HiProof
import NutzV9_LoProof

namespace NutzV9.Erdos128

open NutzV9.Finite NutzV9.HiProof NutzV9.LoProof

private def extendBool {k : Nat} (f : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then f ⟨i.val, h⟩ else b

private theorem extendBool_eta {k : Nat} (g : Fin (k + 1) → Bool) :
    extendBool (fun i : Fin k => g i.castSucc) (g (Fin.last k)) = g := by
  funext i
  unfold extendBool
  by_cases h : i.val < k
  · simp [h, Fin.castSucc]
  · have heq : i = Fin.last k := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
    subst heq
    simp [Fin.last]

private theorem exists_or_forall_bool :
    ∀ (k : Nat) (P : (Fin k → Bool) → Prop) [∀ f, Decidable (P f)],
      (∃ f : Fin k → Bool, P f) ∨ (∀ f : Fin k → Bool, ¬ P f)
  | 0, P, _ =>
    if h : P Fin.elim0 then Or.inl ⟨Fin.elim0, h⟩
    else Or.inr fun f => by
      have heq : f = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [heq]; exact h
  | k + 1, P, _ =>
    match exists_or_forall_bool k (fun f => P (extendBool f false)) with
    | Or.inl ⟨f, hf⟩ => Or.inl ⟨extendBool f false, hf⟩
    | Or.inr hfalse =>
      match exists_or_forall_bool k (fun f => P (extendBool f true)) with
      | Or.inl ⟨f, hf⟩ => Or.inl ⟨extendBool f true, hf⟩
      | Or.inr htrue =>
        Or.inr fun g => by
          rw [← extendBool_eta g]
          cases hg : g (Fin.last k)
          · exact hfalse (fun i => g i.castSucc)
          · exact htrue (fun i => g i.castSucc)

/-- **Erdős Problem #128 — Complete Finite-Graph Kernel Theorem (`B = 329/12500 < 27/1024`).** -/
theorem erdos128_nutz_v9_bound (n : Nat) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (hirr : ∀ u, adj u u = false)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false) :
    ∃ S : Fin n → Bool,
      2 * countTrue n S + 1 ≥ n ∧
      12500 * dirEdges n adj S ≤ 2 * 329 * n * n := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun i => Fin.elim0 i, by simp [countTrue], by simp [dirEdges, dirEdges.allSum]⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rcases exists_or_forall_bool n (fun S =>
        2 * countTrue n S + 1 ≥ n ∧ 12500 * dirEdges n adj S ≤ 2 * 329 * n * n) with hex | hall
    · exact hex
    · exfalso
      have hcontra : ∀ S : Fin n → Bool, 2 * countTrue n S + 1 ≥ n →
          2 * 329 * (n : Int) * (n : Int) < 12500 * (dirEdges n adj S : Int) := by
        intro S hS
        have hgt : ¬ (12500 * dirEdges n adj S ≤ 2 * 329 * n * n) :=
          fun hle => hall S ⟨hS, hle⟩
        have hlt : 2 * 329 * n * n < 12500 * dirEdges n adj S := Nat.lt_of_not_le hgt
        have hltI : ((2 * 329 * n * n : Nat) : Int) < ((12500 * dirEdges n adj S : Nat) : Int) :=
          Int.ofNat_lt.mpr hlt
        simpa [Int.natCast_mul] using hltI
      obtain ⟨r, hmax⟩ := exists_max_deg hpos adj
      by_cases hhi : 91 * n ≤ 250 * deg n adj r
      · exact hi_branch_impossible hpos hsym hirr htf hcontra r hmax hhi
      · have hlo : ∀ u : Fin n, 250 * deg n adj u ≤ 91 * n := fun u => by
          have hm := hmax u; omega
        exact lo_branch_impossible hpos hsym hirr htf hcontra hlo

/-- Exact rational comparison: `329/12500 = 0.02632 < 27/1024 = 0.0263671875` (Razborov 2022). -/
theorem beats_razborov_27_1024 : 329 * 1024 < 27 * 12500 := by decide

#print axioms erdos128_nutz_v9_bound
#print axioms beats_razborov_27_1024

end NutzV9.Erdos128
