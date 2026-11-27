/-
TxGraffitiConjecture3Disproof.lean

A 100% pure Lean 4 kernel-verified disproof (zero `sorry`, zero `native_decide`,
standard Lean axioms only) of TxGraffiti Conjecture 3 (Davila, Brimkov, Pepper,
arXiv:2507.17780, open since 2020; formalized in
`FormalConjectures/Arxiv/2507.17780/3.lean`):

  Conjecture: For every r-regular graph G (r >= 1),
      i(G) <= mu*(G),
  where i(G) = `SimpleGraph.indepDominationNumber G` and
  mu*(G) = `SimpleGraph.saturationNumber G`.

Counterexample:
  A connected simple 3-regular graph `tx3Graph` on 90 vertices (135 edges)
  constructed from 4 identical 21-vertex (3,2,2)-enforcer blocks attached to
  3 outer variable pairs (6 outer vertices):
    * `tx3Graph.Connected`
    * `∀ v, tx3Graph.degree v = 3`
    * `tx3Graph.saturationNumber ≤ 27` (explicit maximal matching of 27 edges)
    * `tx3Graph.indepDominationNumber = 28` (729-state pure-kernel block
      certificate + linear arithmetic over the 6 outer vertices + explicit
      28-vertex independent dominating set witness)
-/
module

public import FormalConjecturesUtil

@[expose] public section

open SimpleGraph Finset

namespace Godelnütz.TxGraffitiConjecture3

/-! ### 1. Explicit 90-vertex connected 3-regular counterexample -/

/-- Exact 3-neighbor table `(a, b, c)` for every vertex of the 90-vertex cubic graph. -/
def tx3Nbs (u : Fin 90) : Fin 90 × Fin 90 × Fin 90 :=
  match u.1 with
  | 0  => (⟨1,  by decide⟩, ⟨54, by decide⟩, ⟨63, by decide⟩)
  | 1  => (⟨0,  by decide⟩, ⟨72, by decide⟩, ⟨81, by decide⟩)
  | 2  => (⟨3,  by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩)
  | 3  => (⟨2,  by decide⟩, ⟨64, by decide⟩, ⟨65, by decide⟩)
  | 4  => (⟨5,  by decide⟩, ⟨73, by decide⟩, ⟨74, by decide⟩)
  | 5  => (⟨4,  by decide⟩, ⟨82, by decide⟩, ⟨83, by decide⟩)
  | 6  => (⟨7,  by decide⟩, ⟨57, by decide⟩, ⟨60, by decide⟩)
  | 7  => (⟨6,  by decide⟩, ⟨56, by decide⟩, ⟨58, by decide⟩)
  | 8  => (⟨9,  by decide⟩, ⟨54, by decide⟩, ⟨58, by decide⟩)
  | 9  => (⟨8,  by decide⟩, ⟨59, by decide⟩, ⟨61, by decide⟩)
  | 10 => (⟨11, by decide⟩, ⟨59, by decide⟩, ⟨62, by decide⟩)
  | 11 => (⟨10, by decide⟩, ⟨57, by decide⟩, ⟨61, by decide⟩)
  | 12 => (⟨13, by decide⟩, ⟨57, by decide⟩, ⟨62, by decide⟩)
  | 13 => (⟨12, by decide⟩, ⟨58, by decide⟩, ⟨60, by decide⟩)
  | 14 => (⟨15, by decide⟩, ⟨54, by decide⟩, ⟨59, by decide⟩)
  | 15 => (⟨14, by decide⟩, ⟨55, by decide⟩, ⟨62, by decide⟩)
  | 16 => (⟨17, by decide⟩, ⟨55, by decide⟩, ⟨61, by decide⟩)
  | 17 => (⟨16, by decide⟩, ⟨56, by decide⟩, ⟨60, by decide⟩)
  | 18 => (⟨19, by decide⟩, ⟨66, by decide⟩, ⟨69, by decide⟩)
  | 19 => (⟨18, by decide⟩, ⟨65, by decide⟩, ⟨67, by decide⟩)
  | 20 => (⟨21, by decide⟩, ⟨63, by decide⟩, ⟨67, by decide⟩)
  | 21 => (⟨20, by decide⟩, ⟨68, by decide⟩, ⟨70, by decide⟩)
  | 22 => (⟨23, by decide⟩, ⟨68, by decide⟩, ⟨71, by decide⟩)
  | 23 => (⟨22, by decide⟩, ⟨66, by decide⟩, ⟨70, by decide⟩)
  | 24 => (⟨25, by decide⟩, ⟨66, by decide⟩, ⟨71, by decide⟩)
  | 25 => (⟨24, by decide⟩, ⟨67, by decide⟩, ⟨69, by decide⟩)
  | 26 => (⟨27, by decide⟩, ⟨63, by decide⟩, ⟨68, by decide⟩)
  | 27 => (⟨26, by decide⟩, ⟨64, by decide⟩, ⟨71, by decide⟩)
  | 28 => (⟨29, by decide⟩, ⟨64, by decide⟩, ⟨70, by decide⟩)
  | 29 => (⟨28, by decide⟩, ⟨65, by decide⟩, ⟨69, by decide⟩)
  | 30 => (⟨31, by decide⟩, ⟨75, by decide⟩, ⟨78, by decide⟩)
  | 31 => (⟨30, by decide⟩, ⟨74, by decide⟩, ⟨76, by decide⟩)
  | 32 => (⟨33, by decide⟩, ⟨72, by decide⟩, ⟨76, by decide⟩)
  | 33 => (⟨32, by decide⟩, ⟨77, by decide⟩, ⟨79, by decide⟩)
  | 34 => (⟨35, by decide⟩, ⟨77, by decide⟩, ⟨80, by decide⟩)
  | 35 => (⟨34, by decide⟩, ⟨75, by decide⟩, ⟨79, by decide⟩)
  | 36 => (⟨37, by decide⟩, ⟨75, by decide⟩, ⟨80, by decide⟩)
  | 37 => (⟨36, by decide⟩, ⟨76, by decide⟩, ⟨78, by decide⟩)
  | 38 => (⟨39, by decide⟩, ⟨72, by decide⟩, ⟨77, by decide⟩)
  | 39 => (⟨38, by decide⟩, ⟨73, by decide⟩, ⟨80, by decide⟩)
  | 40 => (⟨41, by decide⟩, ⟨73, by decide⟩, ⟨79, by decide⟩)
  | 41 => (⟨40, by decide⟩, ⟨74, by decide⟩, ⟨78, by decide⟩)
  | 42 => (⟨43, by decide⟩, ⟨84, by decide⟩, ⟨87, by decide⟩)
  | 43 => (⟨42, by decide⟩, ⟨83, by decide⟩, ⟨85, by decide⟩)
  | 44 => (⟨45, by decide⟩, ⟨81, by decide⟩, ⟨85, by decide⟩)
  | 45 => (⟨44, by decide⟩, ⟨86, by decide⟩, ⟨88, by decide⟩)
  | 46 => (⟨47, by decide⟩, ⟨86, by decide⟩, ⟨89, by decide⟩)
  | 47 => (⟨46, by decide⟩, ⟨84, by decide⟩, ⟨88, by decide⟩)
  | 48 => (⟨49, by decide⟩, ⟨84, by decide⟩, ⟨89, by decide⟩)
  | 49 => (⟨48, by decide⟩, ⟨85, by decide⟩, ⟨87, by decide⟩)
  | 50 => (⟨51, by decide⟩, ⟨81, by decide⟩, ⟨86, by decide⟩)
  | 51 => (⟨50, by decide⟩, ⟨82, by decide⟩, ⟨89, by decide⟩)
  | 52 => (⟨53, by decide⟩, ⟨82, by decide⟩, ⟨88, by decide⟩)
  | 53 => (⟨52, by decide⟩, ⟨83, by decide⟩, ⟨87, by decide⟩)
  | 54 => (⟨0,  by decide⟩, ⟨8,  by decide⟩, ⟨14, by decide⟩)
  | 55 => (⟨2,  by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩)
  | 56 => (⟨2,  by decide⟩, ⟨7,  by decide⟩, ⟨17, by decide⟩)
  | 57 => (⟨6,  by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩)
  | 58 => (⟨7,  by decide⟩, ⟨8,  by decide⟩, ⟨13, by decide⟩)
  | 59 => (⟨9,  by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩)
  | 60 => (⟨6,  by decide⟩, ⟨13, by decide⟩, ⟨17, by decide⟩)
  | 61 => (⟨9,  by decide⟩, ⟨11, by decide⟩, ⟨16, by decide⟩)
  | 62 => (⟨10, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩)
  | 63 => (⟨0,  by decide⟩, ⟨20, by decide⟩, ⟨26, by decide⟩)
  | 64 => (⟨3,  by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩)
  | 65 => (⟨3,  by decide⟩, ⟨19, by decide⟩, ⟨29, by decide⟩)
  | 66 => (⟨18, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩)
  | 67 => (⟨19, by decide⟩, ⟨20, by decide⟩, ⟨25, by decide⟩)
  | 68 => (⟨21, by decide⟩, ⟨22, by decide⟩, ⟨26, by decide⟩)
  | 69 => (⟨18, by decide⟩, ⟨25, by decide⟩, ⟨29, by decide⟩)
  | 70 => (⟨21, by decide⟩, ⟨23, by decide⟩, ⟨28, by decide⟩)
  | 71 => (⟨22, by decide⟩, ⟨24, by decide⟩, ⟨27, by decide⟩)
  | 72 => (⟨1,  by decide⟩, ⟨32, by decide⟩, ⟨38, by decide⟩)
  | 73 => (⟨4,  by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩)
  | 74 => (⟨4,  by decide⟩, ⟨31, by decide⟩, ⟨41, by decide⟩)
  | 75 => (⟨30, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩)
  | 76 => (⟨31, by decide⟩, ⟨32, by decide⟩, ⟨37, by decide⟩)
  | 77 => (⟨33, by decide⟩, ⟨34, by decide⟩, ⟨38, by decide⟩)
  | 78 => (⟨30, by decide⟩, ⟨37, by decide⟩, ⟨41, by decide⟩)
  | 79 => (⟨33, by decide⟩, ⟨35, by decide⟩, ⟨40, by decide⟩)
  | 80 => (⟨34, by decide⟩, ⟨36, by decide⟩, ⟨39, by decide⟩)
  | 81 => (⟨1,  by decide⟩, ⟨44, by decide⟩, ⟨50, by decide⟩)
  | 82 => (⟨5,  by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩)
  | 83 => (⟨5,  by decide⟩, ⟨43, by decide⟩, ⟨53, by decide⟩)
  | 84 => (⟨42, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩)
  | 85 => (⟨43, by decide⟩, ⟨44, by decide⟩, ⟨49, by decide⟩)
  | 86 => (⟨45, by decide⟩, ⟨46, by decide⟩, ⟨50, by decide⟩)
  | 87 => (⟨42, by decide⟩, ⟨49, by decide⟩, ⟨53, by decide⟩)
  | 88 => (⟨45, by decide⟩, ⟨47, by decide⟩, ⟨52, by decide⟩)
  | _  => (⟨46, by decide⟩, ⟨48, by decide⟩, ⟨51, by decide⟩)

def tx3Adj (u v : Fin 90) : Bool :=
  let nbs := tx3Nbs u
  v == nbs.1 || v == nbs.2.1 || v == nbs.2.2

theorem tx3Adj_symm_aux :
    ∀ u : Fin 90,
      tx3Adj (tx3Nbs u).1 u = true ∧
      tx3Adj (tx3Nbs u).2.1 u = true ∧
      tx3Adj (tx3Nbs u).2.2 u = true := by
  decide

theorem tx3Adj_symm : ∀ u v : Fin 90, tx3Adj u v = true → tx3Adj v u = true := by
  intro u v huv
  have h := tx3Adj_symm_aux u
  simp only [tx3Adj, Bool.or_eq_true, beq_iff_eq] at huv
  rcases huv with (rfl | rfl) | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem tx3Adj_loopless : ∀ u : Fin 90, tx3Adj u u = false := by
  decide

theorem tx3Nbs_distinct :
    ∀ u : Fin 90,
      (tx3Nbs u).1 ≠ (tx3Nbs u).2.1 ∧
      (tx3Nbs u).1 ≠ (tx3Nbs u).2.2 ∧
      (tx3Nbs u).2.1 ≠ (tx3Nbs u).2.2 := by
  decide

/-- The 90-vertex connected 3-regular counterexample graph. -/
def tx3Graph : SimpleGraph (Fin 90) where
  Adj u v := tx3Adj u v = true
  symm := ⟨fun u v h => tx3Adj_symm u v h⟩
  loopless := ⟨fun u h => by rw [tx3Adj_loopless u] at h; cases h⟩

instance : DecidableRel tx3Graph.Adj := fun u v =>
  show Decidable (tx3Adj u v = true) from inferInstance

theorem tx3Graph_neighborFinset (v : Fin 90) :
    tx3Graph.neighborFinset v = {(tx3Nbs v).1, (tx3Nbs v).2.1, (tx3Nbs v).2.2} := by
  ext u
  rw [SimpleGraph.mem_neighborFinset]
  change tx3Adj v u = true ↔ _
  simp only [tx3Adj, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem tx3Graph_regular : ∀ v : Fin 90, tx3Graph.degree v = 3 := by
  intro v
  rw [SimpleGraph.degree, tx3Graph_neighborFinset]
  have hd := tx3Nbs_distinct v
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hd.2.2]
  · simp [hd.1, hd.2.1]

/-! ### 2. Connectedness via explicit BFS parent tree -/

/-- `(parent, depth)` from root `0` in `tx3Graph` (max depth 7). -/
def bfsTree (u : Fin 90) : Fin 90 × ℕ :=
  match u.1 with
  | 0  => (⟨0,  by decide⟩, 0) | 1  => (⟨0,  by decide⟩, 1) | 2  => (⟨55, by decide⟩, 5)
  | 3  => (⟨64, by decide⟩, 5) | 4  => (⟨73, by decide⟩, 6) | 5  => (⟨82, by decide⟩, 6)
  | 6  => (⟨7,  by decide⟩, 5) | 7  => (⟨58, by decide⟩, 4) | 8  => (⟨54, by decide⟩, 2)
  | 9  => (⟨8,  by decide⟩, 3) | 10 => (⟨59, by decide⟩, 4) | 11 => (⟨61, by decide⟩, 5)
  | 12 => (⟨13, by decide⟩, 5) | 13 => (⟨58, by decide⟩, 4) | 14 => (⟨54, by decide⟩, 2)
  | 15 => (⟨14, by decide⟩, 3) | 16 => (⟨61, by decide⟩, 5) | 17 => (⟨16, by decide⟩, 6)
  | 18 => (⟨19, by decide⟩, 5) | 19 => (⟨67, by decide⟩, 4) | 20 => (⟨63, by decide⟩, 2)
  | 21 => (⟨20, by decide⟩, 3) | 22 => (⟨68, by decide⟩, 4) | 23 => (⟨70, by decide⟩, 5)
  | 24 => (⟨25, by decide⟩, 5) | 25 => (⟨67, by decide⟩, 4) | 26 => (⟨63, by decide⟩, 2)
  | 27 => (⟨26, by decide⟩, 3) | 28 => (⟨70, by decide⟩, 5) | 29 => (⟨28, by decide⟩, 6)
  | 30 => (⟨31, by decide⟩, 6) | 31 => (⟨76, by decide⟩, 5) | 32 => (⟨72, by decide⟩, 3)
  | 33 => (⟨32, by decide⟩, 4) | 34 => (⟨77, by decide⟩, 5) | 35 => (⟨79, by decide⟩, 6)
  | 36 => (⟨37, by decide⟩, 6) | 37 => (⟨76, by decide⟩, 5) | 38 => (⟨72, by decide⟩, 3)
  | 39 => (⟨38, by decide⟩, 4) | 40 => (⟨79, by decide⟩, 6) | 41 => (⟨40, by decide⟩, 7)
  | 42 => (⟨43, by decide⟩, 6) | 43 => (⟨85, by decide⟩, 5) | 44 => (⟨81, by decide⟩, 3)
  | 45 => (⟨44, by decide⟩, 4) | 46 => (⟨86, by decide⟩, 5) | 47 => (⟨88, by decide⟩, 6)
  | 48 => (⟨49, by decide⟩, 6) | 49 => (⟨85, by decide⟩, 5) | 50 => (⟨81, by decide⟩, 3)
  | 51 => (⟨50, by decide⟩, 4) | 52 => (⟨88, by decide⟩, 6) | 53 => (⟨52, by decide⟩, 7)
  | 54 => (⟨0,  by decide⟩, 1) | 55 => (⟨15, by decide⟩, 4) | 56 => (⟨7,  by decide⟩, 5)
  | 57 => (⟨11, by decide⟩, 6) | 58 => (⟨8,  by decide⟩, 3) | 59 => (⟨14, by decide⟩, 3)
  | 60 => (⟨13, by decide⟩, 5) | 61 => (⟨9,  by decide⟩, 4) | 62 => (⟨15, by decide⟩, 4)
  | 63 => (⟨0,  by decide⟩, 1) | 64 => (⟨27, by decide⟩, 4) | 65 => (⟨19, by decide⟩, 5)
  | 66 => (⟨23, by decide⟩, 6) | 67 => (⟨20, by decide⟩, 3) | 68 => (⟨26, by decide⟩, 3)
  | 69 => (⟨25, by decide⟩, 5) | 70 => (⟨21, by decide⟩, 4) | 71 => (⟨27, by decide⟩, 4)
  | 72 => (⟨1,  by decide⟩, 2) | 73 => (⟨39, by decide⟩, 5) | 74 => (⟨31, by decide⟩, 6)
  | 75 => (⟨35, by decide⟩, 7) | 76 => (⟨32, by decide⟩, 4) | 77 => (⟨38, by decide⟩, 4)
  | 78 => (⟨37, by decide⟩, 6) | 79 => (⟨33, by decide⟩, 5) | 80 => (⟨39, by decide⟩, 5)
  | 81 => (⟨1,  by decide⟩, 2) | 82 => (⟨51, by decide⟩, 5) | 83 => (⟨43, by decide⟩, 6)
  | 84 => (⟨47, by decide⟩, 7) | 85 => (⟨44, by decide⟩, 4) | 86 => (⟨50, by decide⟩, 4)
  | 87 => (⟨49, by decide⟩, 6) | 88 => (⟨45, by decide⟩, 5) | _  => (⟨51, by decide⟩, 5)

private theorem bfsTree_valid :
    ∀ u : Fin 90, u ≠ ⟨0, by decide⟩ →
      tx3Adj u (bfsTree u).1 = true ∧ (bfsTree (bfsTree u).1).2 < (bfsTree u).2 := by
  decide

private theorem tx3Graph_reachable_zero :
    ∀ d : ℕ, ∀ u : Fin 90, (bfsTree u).2 ≤ d → tx3Graph.Reachable u ⟨0, by decide⟩ := by
  intro d
  induction d with
  | zero =>
    intro u hu
    by_cases h0 : u = ⟨0, by decide⟩
    · subst h0; exact SimpleGraph.Reachable.refl _
    · have hlt := (bfsTree_valid u h0).2
      omega
  | succ d ih =>
    intro u hu
    by_cases h0 : u = ⟨0, by decide⟩
    · subst h0; exact SimpleGraph.Reachable.refl _
    · have ⟨hadj, hlt⟩ := bfsTree_valid u h0
      exact (SimpleGraph.Adj.reachable hadj).trans (ih (bfsTree u).1 (by omega))

theorem tx3Graph_connected : tx3Graph.Connected := by
  refine ⟨fun u v => ?_⟩
  have hu := tx3Graph_reachable_zero (bfsTree u).2 u (le_refl _)
  have hv := tx3Graph_reachable_zero (bfsTree v).2 v (le_refl _)
  exact hu.trans hv.symm

/-! ### 3. Upper bound: `tx3Graph.saturationNumber ≤ 27` -/

def matchEdge (j : Fin 27) : Sym2 (Fin 90) :=
  s(⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩)

def tx3Matching : Finset (Sym2 (Fin 90)) :=
  (Finset.univ : Finset (Fin 27)).image matchEdge

private theorem matchEdge_adj : ∀ j : Fin 27,
    tx3Adj ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ = true := by
  decide

private theorem clause_nbs_lt_54 : ∀ u : Fin 90,
    54 ≤ u.1 → (tx3Nbs u).1.1 < 54 ∧ (tx3Nbs u).2.1.1 < 54 ∧ (tx3Nbs u).2.2.1 < 54 := by
  decide

private theorem matchEdge_inj : Function.Injective matchEdge := by
  intro j k h
  have h1 : (⟨2 * j.1, by omega⟩ : Fin 90) ∈ matchEdge k := by
    rw [← h]; simp [matchEdge]
  simp only [matchEdge, Sym2.mem_iff, Fin.mk.injEq] at h1
  ext; omega

private theorem tx3Matching_card : tx3Matching.card = 27 := by
  rw [tx3Matching, Finset.card_image_of_injective _ matchEdge_inj, Finset.card_univ, Fintype.card_fin]

private theorem tx3Matching_isMatching : tx3Graph.IsEdgeMatching tx3Matching := by
  constructor
  · intro e he
    rw [tx3Matching, Finset.mem_image] at he
    rcases he with ⟨j, -, rfl⟩
    exact matchEdge_adj j
  · intro e₁ he₁ e₂ he₂
    rw [tx3Matching, Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨j, -, rfl⟩
    rcases he₂ with ⟨k, -, rfl⟩
    by_cases hjk : j = k
    · left; subst hjk; rfl
    · right
      intro v ⟨hv1, hv2⟩
      simp only [matchEdge, Sym2.mem_iff] at hv1 hv2
      have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2 <;>
        (have := congrArg Fin.val h2; dsimp at this; omega)

private theorem tx3Matching_isMaximal : tx3Graph.IsMaximalEdgeMatching tx3Matching := by
  refine ⟨tx3Matching_isMatching, ?_⟩
  intro e he hnotM hIns
  induction e using Sym2.ind with
  | _ u v =>
    have huv : tx3Adj u v = true := he
    have hlt54 : u.1 < 54 ∨ v.1 < 54 := by
      by_cases hu : u.1 < 54
      · exact Or.inl hu
      · right
        have hnb := clause_nbs_lt_54 u (by omega)
        simp only [tx3Adj, Bool.or_eq_true, beq_iff_eq] at huv
        rcases huv with (rfl | rfl) | rfl
        · exact hnb.1
        · exact hnb.2.1
        · exact hnb.2.2
    have hcov : ∀ x : Fin 90, x.1 < 54 → x ∈ s(u, v) → False := by
      intro x hx hxm
      let j : Fin 27 := ⟨x.1 / 2, by omega⟩
      have hjM : matchEdge j ∈ insert s(u, v) tx3Matching :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      have heM : s(u, v) ∈ insert s(u, v) tx3Matching := Finset.mem_insert_self _ _
      rcases hIns.2 _ heM _ hjM with heq | hdisj
      · exact hnotM (heq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      · refine hdisj x ⟨hxm, ?_⟩
        simp only [matchEdge, Sym2.mem_iff, Fin.ext_iff]
        change x.1 = 2 * (x.1 / 2) ∨ x.1 = 2 * (x.1 / 2) + 1
        omega
    rcases hlt54 with hu | hv
    · exact hcov u hu (Sym2.mem_mk_left u v)
    · exact hcov v hv (Sym2.mem_mk_right u v)

theorem tx3Graph_saturationNumber_le : tx3Graph.saturationNumber ≤ 27 := by
  unfold SimpleGraph.saturationNumber
  exact Nat.sInf_le ⟨tx3Matching, tx3Matching_isMaximal, tx3Matching_card⟩

/-! ### 4. Lower bound: `28 ≤ tx3Graph.indepDominationNumber` (6 × Fin 3 pure-kernel certificate) -/

def litV (b : Fin 4) (i : Fin 12) : Fin 90 := ⟨6 + 12 * b.1 + i.1, by omega⟩
def clV (b : Fin 4) (c : Fin 9) : Fin 90 := ⟨54 + 9 * b.1 + c.1, by omega⟩
def port1V (b : Fin 4) : Fin 90 := if b.1 < 2 then ⟨0, by decide⟩ else ⟨1, by decide⟩
def port2V (b : Fin 4) : Fin 90 := ⟨2 + b.1, by omega⟩

/-- Clause membership `c ∈ 0..8` as a deterministic Boolean function of the 6 pair states
    `d0..d5 : Fin 3` (`0` = none, `1` = positive literal, `2` = negative literal) and ports `p1, p2`. -/
def clIn (p1 p2 : Bool) (d0 d1 d2 d3 d4 d5 : Fin 3) (c : Fin 9) : Bool :=
  let l0  := d0 == ⟨1, by decide⟩; let l1  := d0 == ⟨2, by decide⟩
  let l2  := d1 == ⟨1, by decide⟩; let l3  := d1 == ⟨2, by decide⟩
  let l4  := d2 == ⟨1, by decide⟩; let l5  := d2 == ⟨2, by decide⟩
  let l6  := d3 == ⟨1, by decide⟩; let l7  := d3 == ⟨2, by decide⟩
  let l8  := d4 == ⟨1, by decide⟩; let l9  := d4 == ⟨2, by decide⟩
  let l10 := d5 == ⟨1, by decide⟩; let l11 := d5 == ⟨2, by decide⟩
  match c.1 with
  | 0 => !(p1 || l2 || l8)
  | 1 => !(p2 || l9 || l10)
  | 2 => !(p2 || l1 || l11)
  | 3 => !(l0 || l5 || l6)
  | 4 => !(l1 || l2 || l7)
  | 5 => !(l3 || l4 || l8)
  | 6 => !(l0 || l7 || l11)
  | 7 => !(l3 || l5 || l10)
  | _ => !(l4 || l6 || l9)

/-- Whether all 12 internal literal vertices of a block are dominated. -/
def blockValid (p1 p2 : Bool) (d0 d1 d2 d3 d4 d5 : Fin 3) : Bool :=
  let c0 := clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨0, by decide⟩
  let c1 := clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨1, by decide⟩
  let c2 := clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨2, by decide⟩
  let c3 := clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨3, by decide⟩
  let c4 := clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨4, by decide⟩
  let c5 := clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨5, by decide⟩
  let c6 := clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨6, by decide⟩
  let c7 := clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨7, by decide⟩
  let c8 := clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨8, by decide⟩
  (d0 != ⟨0, by decide⟩ || ((c3 || c6) && (c2 || c4))) &&
  (d1 != ⟨0, by decide⟩ || ((c0 || c4) && (c5 || c7))) &&
  (d2 != ⟨0, by decide⟩ || ((c5 || c8) && (c3 || c7))) &&
  (d3 != ⟨0, by decide⟩ || ((c3 || c8) && (c4 || c6))) &&
  (d4 != ⟨0, by decide⟩ || ((c0 || c5) && (c1 || c8))) &&
  (d5 != ⟨0, by decide⟩ || ((c1 || c7) && (c2 || c6)))

/-- Total selected vertices inside one 21-vertex block. -/
def blockSize (p1 p2 : Bool) (d0 d1 d2 d3 d4 d5 : Fin 3) : Nat :=
  let z : Fin 3 := ⟨0, by decide⟩
  let litCnt :=
    (if d0 != z then 1 else 0) + (if d1 != z then 1 else 0) +
    (if d2 != z then 1 else 0) + (if d3 != z then 1 else 0) +
    (if d4 != z then 1 else 0) + (if d5 != z then 1 else 0)
  let clCnt :=
    (if clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨0, by decide⟩ then 1 else 0) +
    (if clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨1, by decide⟩ then 1 else 0) +
    (if clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨2, by decide⟩ then 1 else 0) +
    (if clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨3, by decide⟩ then 1 else 0) +
    (if clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨4, by decide⟩ then 1 else 0) +
    (if clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨5, by decide⟩ then 1 else 0) +
    (if clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨6, by decide⟩ then 1 else 0) +
    (if clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨7, by decide⟩ then 1 else 0) +
    (if clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨8, by decide⟩ then 1 else 0)
  litCnt + clCnt

/-- Core pure-kernel 2×2×3⁶ = 2,916-case block certificate (recursion depth 8, zero `native_decide`)! -/
private theorem block_certificate :
    ∀ (p1 p2 : Bool) (d0 d1 d2 d3 d4 d5 : Fin 3),
      blockValid p1 p2 d0 d1 d2 d3 d4 d5 = true →
        6 ≤ blockSize p1 p2 d0 d1 d2 d3 d4 d5 ∧
        (p1 = false → p2 = false → 7 ≤ blockSize p1 p2 d0 d1 d2 d3 d4 d5) ∧
        (p2 = false →
          (clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨1, by decide⟩ = true ∨
           clIn p1 p2 d0 d1 d2 d3 d4 d5 ⟨2, by decide⟩ = true) →
          7 ≤ blockSize p1 p2 d0 d1 d2 d3 d4 d5) := by
  decide

/-! ### 5. Exact incidence bridge between `tx3Graph` and the 4 identical blocks -/

private theorem block_pair_adj :
    ∀ (b : Fin 4) (j : Fin 6),
      tx3Adj (litV b ⟨2 * j.1, by omega⟩) (litV b ⟨2 * j.1 + 1, by omega⟩) = true := by
  decide

private theorem block_cl_nbs :
    ∀ b : Fin 4,
      tx3Nbs (clV b ⟨0, by decide⟩) = (port1V b, litV b ⟨2, by decide⟩, litV b ⟨8, by decide⟩) ∧
      tx3Nbs (clV b ⟨1, by decide⟩) = (port2V b, litV b ⟨9, by decide⟩, litV b ⟨10, by decide⟩) ∧
      tx3Nbs (clV b ⟨2, by decide⟩) = (port2V b, litV b ⟨1, by decide⟩, litV b ⟨11, by decide⟩) ∧
      tx3Nbs (clV b ⟨3, by decide⟩) = (litV b ⟨0, by decide⟩, litV b ⟨5, by decide⟩, litV b ⟨6, by decide⟩) ∧
      tx3Nbs (clV b ⟨4, by decide⟩) = (litV b ⟨1, by decide⟩, litV b ⟨2, by decide⟩, litV b ⟨7, by decide⟩) ∧
      tx3Nbs (clV b ⟨5, by decide⟩) = (litV b ⟨3, by decide⟩, litV b ⟨4, by decide⟩, litV b ⟨8, by decide⟩) ∧
      tx3Nbs (clV b ⟨6, by decide⟩) = (litV b ⟨0, by decide⟩, litV b ⟨7, by decide⟩, litV b ⟨11, by decide⟩) ∧
      tx3Nbs (clV b ⟨7, by decide⟩) = (litV b ⟨3, by decide⟩, litV b ⟨5, by decide⟩, litV b ⟨10, by decide⟩) ∧
      tx3Nbs (clV b ⟨8, by decide⟩) = (litV b ⟨4, by decide⟩, litV b ⟨6, by decide⟩, litV b ⟨9, by decide⟩) := by
  decide

private theorem block_lit_nbs :
    ∀ b : Fin 4,
      tx3Nbs (litV b ⟨0, by decide⟩)  = (litV b ⟨1, by decide⟩,  clV b ⟨3, by decide⟩, clV b ⟨6, by decide⟩) ∧
      tx3Nbs (litV b ⟨1, by decide⟩)  = (litV b ⟨0, by decide⟩,  clV b ⟨2, by decide⟩, clV b ⟨4, by decide⟩) ∧
      tx3Nbs (litV b ⟨2, by decide⟩)  = (litV b ⟨3, by decide⟩,  clV b ⟨0, by decide⟩, clV b ⟨4, by decide⟩) ∧
      tx3Nbs (litV b ⟨3, by decide⟩)  = (litV b ⟨2, by decide⟩,  clV b ⟨5, by decide⟩, clV b ⟨7, by decide⟩) ∧
      tx3Nbs (litV b ⟨4, by decide⟩)  = (litV b ⟨5, by decide⟩,  clV b ⟨5, by decide⟩, clV b ⟨8, by decide⟩) ∧
      tx3Nbs (litV b ⟨5, by decide⟩)  = (litV b ⟨4, by decide⟩,  clV b ⟨3, by decide⟩, clV b ⟨7, by decide⟩) ∧
      tx3Nbs (litV b ⟨6, by decide⟩)  = (litV b ⟨7, by decide⟩,  clV b ⟨3, by decide⟩, clV b ⟨8, by decide⟩) ∧
      tx3Nbs (litV b ⟨7, by decide⟩)  = (litV b ⟨6, by decide⟩,  clV b ⟨4, by decide⟩, clV b ⟨6, by decide⟩) ∧
      tx3Nbs (litV b ⟨8, by decide⟩)  = (litV b ⟨9, by decide⟩,  clV b ⟨0, by decide⟩, clV b ⟨5, by decide⟩) ∧
      tx3Nbs (litV b ⟨9, by decide⟩)  = (litV b ⟨8, by decide⟩,  clV b ⟨1, by decide⟩, clV b ⟨8, by decide⟩) ∧
      tx3Nbs (litV b ⟨10, by decide⟩) = (litV b ⟨11, by decide⟩, clV b ⟨1, by decide⟩, clV b ⟨7, by decide⟩) ∧
      tx3Nbs (litV b ⟨11, by decide⟩) = (litV b ⟨10, by decide⟩, clV b ⟨2, by decide⟩, clV b ⟨6, by decide⟩) := by
  decide

private theorem outer_nbs :
    tx3Nbs ⟨0, by decide⟩ = (⟨1, by decide⟩, clV ⟨0, by decide⟩ ⟨0, by decide⟩, clV ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
    tx3Nbs ⟨1, by decide⟩ = (⟨0, by decide⟩, clV ⟨2, by decide⟩ ⟨0, by decide⟩, clV ⟨3, by decide⟩ ⟨0, by decide⟩) ∧
    tx3Nbs ⟨2, by decide⟩ = (⟨3, by decide⟩, clV ⟨0, by decide⟩ ⟨1, by decide⟩, clV ⟨0, by decide⟩ ⟨2, by decide⟩) ∧
    tx3Nbs ⟨3, by decide⟩ = (⟨2, by decide⟩, clV ⟨1, by decide⟩ ⟨1, by decide⟩, clV ⟨1, by decide⟩ ⟨2, by decide⟩) ∧
    tx3Nbs ⟨4, by decide⟩ = (⟨5, by decide⟩, clV ⟨2, by decide⟩ ⟨1, by decide⟩, clV ⟨2, by decide⟩ ⟨2, by decide⟩) ∧
    tx3Nbs ⟨5, by decide⟩ = (⟨4, by decide⟩, clV ⟨3, by decide⟩ ⟨1, by decide⟩, clV ⟨3, by decide⟩ ⟨2, by decide⟩) := by
  decide

private theorem mem_iff_nbs_not_mem (D : Finset (Fin 90))
    (hIndep : tx3Graph.IsIndepSet (D : Set (Fin 90)))
    (hDom : tx3Graph.IsDominating (D : Set (Fin 90))) (v : Fin 90) :
    v ∈ D ↔ (tx3Nbs v).1 ∉ D ∧ (tx3Nbs v).2.1 ∉ D ∧ (tx3Nbs v).2.2 ∉ D := by
  constructor
  · intro hv
    have hnot : ∀ w, tx3Adj v w = true → w ∉ D := by
      intro w hvw hw
      have hne : v ≠ w := fun h => by subst h; rw [tx3Adj_loopless] at hvw; cases hvw
      exact hIndep hv hw hne hvw
    refine ⟨hnot _ ?_, hnot _ ?_, hnot _ ?_⟩ <;> simp [tx3Adj]
  · rintro ⟨h1, h2, h3⟩
    rcases hDom v with hv | ⟨w, hw, hvw⟩
    · exact hv
    · exfalso
      simp only [tx3Graph, tx3Adj, Bool.or_eq_true, beq_iff_eq] at hvw
      rcases hvw with (rfl | rfl) | rfl
      · exact h1 hw
      · exact h2 hw
      · exact h3 hw

private theorem dom_by_nbs (D : Finset (Fin 90))
    (hDom : tx3Graph.IsDominating (D : Set (Fin 90))) (v : Fin 90) :
    v ∈ D ∨ (tx3Nbs v).1 ∈ D ∨ (tx3Nbs v).2.1 ∈ D ∨ (tx3Nbs v).2.2 ∈ D := by
  rcases hDom v with hv | ⟨w, hw, hvw⟩
  · exact Or.inl hv
  · simp only [tx3Graph, tx3Adj, Bool.or_eq_true, beq_iff_eq] at hvw
    rcases hvw with (rfl | rfl) | rfl
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (Or.inl hw))
    · exact Or.inr (Or.inr (Or.inr hw))

/-- Number of elements of `D` in block `b`. -/
def blockCard (D : Finset (Fin 90)) (b : Fin 4) : ℕ :=
  (Finset.univ.filter fun i : Fin 12 => litV b i ∈ D).card +
  (Finset.univ.filter fun c : Fin 9 => clV b c ∈ D).card

/-- Pair state `d ∈ Fin 3` for internal literal pair `j : Fin 6` in block `b`. -/
def pairState (D : Finset (Fin 90)) (b : Fin 4) (j : Fin 6) : Fin 3 :=
  if litV b ⟨2 * j.1, by omega⟩ ∈ D then ⟨1, by decide⟩
  else if litV b ⟨2 * j.1 + 1, by omega⟩ ∈ D then ⟨2, by decide⟩
  else ⟨0, by decide⟩

private theorem pair_not_both (D : Finset (Fin 90))
    (hIndep : tx3Graph.IsIndepSet (D : Set (Fin 90))) (b : Fin 4) (j : Fin 6) :
    ¬(litV b ⟨2 * j.1, by omega⟩ ∈ D ∧ litV b ⟨2 * j.1 + 1, by omega⟩ ∈ D) := by
  rintro ⟨h1, h2⟩
  have hadj : tx3Graph.Adj (litV b ⟨2 * j.1, by omega⟩) (litV b ⟨2 * j.1 + 1, by omega⟩) :=
    block_pair_adj b j
  have hne : litV b ⟨2 * j.1, by omega⟩ ≠ litV b ⟨2 * j.1 + 1, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; simp [litV] at this
  exact hIndep h1 h2 hne hadj

private theorem pairState_eq_one (D : Finset (Fin 90)) (b : Fin 4) (j : Fin 6) :
    (pairState D b j == ⟨1, by decide⟩) = decide (litV b ⟨2 * j.1, by omega⟩ ∈ D) := by
  unfold pairState
  by_cases h1 : litV b ⟨2 * j.1, by omega⟩ ∈ D
  · simp [h1]
  · by_cases h2 : litV b ⟨2 * j.1 + 1, by omega⟩ ∈ D <;> simp [h1, h2]

private theorem pairState_eq_two (D : Finset (Fin 90))
    (hIndep : tx3Graph.IsIndepSet (D : Set (Fin 90))) (b : Fin 4) (j : Fin 6) :
    (pairState D b j == ⟨2, by decide⟩) = decide (litV b ⟨2 * j.1 + 1, by omega⟩ ∈ D) := by
  have hnb := pair_not_both D hIndep b j
  unfold pairState
  by_cases h1 : litV b ⟨2 * j.1, by omega⟩ ∈ D
  · have h2 : litV b ⟨2 * j.1 + 1, by omega⟩ ∉ D := fun h => hnb ⟨h1, h⟩
    simp [h1, h2]
  · by_cases h2 : litV b ⟨2 * j.1 + 1, by omega⟩ ∈ D <;> simp [h1, h2]

private theorem clIn_pairState (D : Finset (Fin 90))
    (hIndep : tx3Graph.IsIndepSet (D : Set (Fin 90)))
    (hDom : tx3Graph.IsDominating (D : Set (Fin 90)))
    (b : Fin 4) (c : Fin 9) :
    clIn (decide (port1V b ∈ D)) (decide (port2V b ∈ D))
      (pairState D b ⟨0, by decide⟩) (pairState D b ⟨1, by decide⟩)
      (pairState D b ⟨2, by decide⟩) (pairState D b ⟨3, by decide⟩)
      (pairState D b ⟨4, by decide⟩) (pairState D b ⟨5, by decide⟩) c =
      decide (clV b c ∈ D) := by
  have hnbs := block_cl_nbs b
  have h1 := pairState_eq_one D b
  have h2 := pairState_eq_two D hIndep b
  have hiff := mem_iff_nbs_not_mem D hIndep hDom (clV b c)
  fin_cases c <;>
    (unfold clIn
     dsimp only
     rw [h1, h1, h1, h1, h1, h1, h2, h2, h2, h2, h2, h2]
     apply Bool.eq_iff_iff.mpr
     simp only [Bool.not_eq_true', Bool.or_eq_false_iff,
       decide_eq_false_iff_not, decide_eq_true_eq]
     rw [hiff]
     simp only [hnbs]
     tauto)

private theorem pairState_ne_zero (D : Finset (Fin 90)) (b : Fin 4) (j : Fin 6) :
    (pairState D b j != ⟨0, by decide⟩) = true ↔
      litV b ⟨2 * j.1, by omega⟩ ∈ D ∨ litV b ⟨2 * j.1 + 1, by omega⟩ ∈ D := by
  unfold pairState
  by_cases h1 : litV b ⟨2 * j.1, by omega⟩ ∈ D
  · simp [h1]
  · by_cases h2 : litV b ⟨2 * j.1 + 1, by omega⟩ ∈ D <;> simp [h1, h2]

private theorem pair_dom_imp {A B C1 C2 D1 D2 : Prop}
    (ha : A ∨ B ∨ C1 ∨ C2) (hb : B ∨ A ∨ D1 ∨ D2) :
    (A ∨ B) ∨ ((C1 ∨ C2) ∧ (D1 ∨ D2)) := by
  rcases ha with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · rcases hb with h' | h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inl (Or.inl h')
    · exact Or.inr ⟨h, h'⟩

private theorem blockValid_pairState (D : Finset (Fin 90))
    (hIndep : tx3Graph.IsIndepSet (D : Set (Fin 90)))
    (hDom : tx3Graph.IsDominating (D : Set (Fin 90))) (b : Fin 4) :
    blockValid (decide (port1V b ∈ D)) (decide (port2V b ∈ D))
      (pairState D b ⟨0, by decide⟩) (pairState D b ⟨1, by decide⟩)
      (pairState D b ⟨2, by decide⟩) (pairState D b ⟨3, by decide⟩)
      (pairState D b ⟨4, by decide⟩) (pairState D b ⟨5, by decide⟩) = true := by
  have hcl := clIn_pairState D hIndep hDom b
  have hln := block_lit_nbs b
  have hdom_lit : ∀ i : Fin 12,
      litV b i ∈ D ∨ (tx3Nbs (litV b i)).1 ∈ D ∨
      (tx3Nbs (litV b i)).2.1 ∈ D ∨ (tx3Nbs (litV b i)).2.2 ∈ D :=
    fun i => dom_by_nbs D hDom (litV b i)
  have h0 := hdom_lit ⟨0, by decide⟩;  have h1 := hdom_lit ⟨1, by decide⟩
  have h2 := hdom_lit ⟨2, by decide⟩;  have h3 := hdom_lit ⟨3, by decide⟩
  have h4 := hdom_lit ⟨4, by decide⟩;  have h5 := hdom_lit ⟨5, by decide⟩
  have h6 := hdom_lit ⟨6, by decide⟩;  have h7 := hdom_lit ⟨7, by decide⟩
  have h8 := hdom_lit ⟨8, by decide⟩;  have h9 := hdom_lit ⟨9, by decide⟩
  have h10 := hdom_lit ⟨10, by decide⟩; have h11 := hdom_lit ⟨11, by decide⟩
  simp only [hln] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have p0 : (pairState D b ⟨0, by decide⟩ != ⟨0, by decide⟩) = true ↔
      litV b ⟨0, by decide⟩ ∈ D ∨ litV b ⟨1, by decide⟩ ∈ D := pairState_ne_zero D b ⟨0, by decide⟩
  have p1 : (pairState D b ⟨1, by decide⟩ != ⟨0, by decide⟩) = true ↔
      litV b ⟨2, by decide⟩ ∈ D ∨ litV b ⟨3, by decide⟩ ∈ D := pairState_ne_zero D b ⟨1, by decide⟩
  have p2 : (pairState D b ⟨2, by decide⟩ != ⟨0, by decide⟩) = true ↔
      litV b ⟨4, by decide⟩ ∈ D ∨ litV b ⟨5, by decide⟩ ∈ D := pairState_ne_zero D b ⟨2, by decide⟩
  have p3 : (pairState D b ⟨3, by decide⟩ != ⟨0, by decide⟩) = true ↔
      litV b ⟨6, by decide⟩ ∈ D ∨ litV b ⟨7, by decide⟩ ∈ D := pairState_ne_zero D b ⟨3, by decide⟩
  have p4 : (pairState D b ⟨4, by decide⟩ != ⟨0, by decide⟩) = true ↔
      litV b ⟨8, by decide⟩ ∈ D ∨ litV b ⟨9, by decide⟩ ∈ D := pairState_ne_zero D b ⟨4, by decide⟩
  have p5 : (pairState D b ⟨5, by decide⟩ != ⟨0, by decide⟩) = true ↔
      litV b ⟨10, by decide⟩ ∈ D ∨ litV b ⟨11, by decide⟩ ∈ D := pairState_ne_zero D b ⟨5, by decide⟩
  unfold blockValid
  dsimp only
  simp only [hcl, Bool.and_eq_true, Bool.or_eq_true, p0, p1, p2, p3, p4, p5, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨pair_dom_imp h0 h1, pair_dom_imp h2 h3⟩, pair_dom_imp h4 h5⟩,
    pair_dom_imp h6 h7⟩, pair_dom_imp h8 h9⟩, pair_dom_imp h10 h11⟩

private theorem card_filter_fin12 (p : Fin 12 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p ⟨0, by decide⟩ then 1 else 0) + (if p ⟨1, by decide⟩ then 1 else 0) +
      (if p ⟨2, by decide⟩ then 1 else 0) + (if p ⟨3, by decide⟩ then 1 else 0) +
      (if p ⟨4, by decide⟩ then 1 else 0) + (if p ⟨5, by decide⟩ then 1 else 0) +
      (if p ⟨6, by decide⟩ then 1 else 0) + (if p ⟨7, by decide⟩ then 1 else 0) +
      (if p ⟨8, by decide⟩ then 1 else 0) + (if p ⟨9, by decide⟩ then 1 else 0) +
      (if p ⟨10, by decide⟩ then 1 else 0) + (if p ⟨11, by decide⟩ then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 12)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩} := by decide
  rw [Finset.card_filter, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  omega

private theorem card_filter_fin9 (p : Fin 9 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p ⟨0, by decide⟩ then 1 else 0) + (if p ⟨1, by decide⟩ then 1 else 0) +
      (if p ⟨2, by decide⟩ then 1 else 0) + (if p ⟨3, by decide⟩ then 1 else 0) +
      (if p ⟨4, by decide⟩ then 1 else 0) + (if p ⟨5, by decide⟩ then 1 else 0) +
      (if p ⟨6, by decide⟩ then 1 else 0) + (if p ⟨7, by decide⟩ then 1 else 0) +
      (if p ⟨8, by decide⟩ then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 9)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩} := by decide
  rw [Finset.card_filter, huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  omega

private theorem blockCard_eq_blockSize (D : Finset (Fin 90))
    (hIndep : tx3Graph.IsIndepSet (D : Set (Fin 90)))
    (hDom : tx3Graph.IsDominating (D : Set (Fin 90))) (b : Fin 4) :
    blockCard D b =
      blockSize (decide (port1V b ∈ D)) (decide (port2V b ∈ D))
        (pairState D b ⟨0, by decide⟩) (pairState D b ⟨1, by decide⟩)
        (pairState D b ⟨2, by decide⟩) (pairState D b ⟨3, by decide⟩)
        (pairState D b ⟨4, by decide⟩) (pairState D b ⟨5, by decide⟩) := by
  have hcl := clIn_pairState D hIndep hDom b
  unfold blockCard blockSize
  rw [card_filter_fin12, card_filter_fin9]
  simp only [hcl, decide_eq_true_eq]
  have pair_sum : ∀ j : Fin 6,
      (if litV b ⟨2 * j.1, by omega⟩ ∈ D then 1 else 0) +
      (if litV b ⟨2 * j.1 + 1, by omega⟩ ∈ D then 1 else 0) =
      if (pairState D b j != ⟨0, by decide⟩) = true then 1 else 0 := by
    intro j
    have hnb := pair_not_both D hIndep b j
    unfold pairState
    by_cases h1 : litV b ⟨2 * j.1, by omega⟩ ∈ D
    · have h2 : litV b ⟨2 * j.1 + 1, by omega⟩ ∉ D := fun h => hnb ⟨h1, h⟩
      simp [h1, h2]
    · by_cases h2 : litV b ⟨2 * j.1 + 1, by omega⟩ ∈ D <;> simp [h1, h2]
  have s0 : (if litV b ⟨0, by decide⟩ ∈ D then 1 else 0) +
      (if litV b ⟨1, by decide⟩ ∈ D then 1 else 0) =
      if (pairState D b ⟨0, by decide⟩ != ⟨0, by decide⟩) = true then 1 else 0 :=
    pair_sum ⟨0, by decide⟩
  have s1 : (if litV b ⟨2, by decide⟩ ∈ D then 1 else 0) +
      (if litV b ⟨3, by decide⟩ ∈ D then 1 else 0) =
      if (pairState D b ⟨1, by decide⟩ != ⟨0, by decide⟩) = true then 1 else 0 :=
    pair_sum ⟨1, by decide⟩
  have s2 : (if litV b ⟨4, by decide⟩ ∈ D then 1 else 0) +
      (if litV b ⟨5, by decide⟩ ∈ D then 1 else 0) =
      if (pairState D b ⟨2, by decide⟩ != ⟨0, by decide⟩) = true then 1 else 0 :=
    pair_sum ⟨2, by decide⟩
  have s3 : (if litV b ⟨6, by decide⟩ ∈ D then 1 else 0) +
      (if litV b ⟨7, by decide⟩ ∈ D then 1 else 0) =
      if (pairState D b ⟨3, by decide⟩ != ⟨0, by decide⟩) = true then 1 else 0 :=
    pair_sum ⟨3, by decide⟩
  have s4 : (if litV b ⟨8, by decide⟩ ∈ D then 1 else 0) +
      (if litV b ⟨9, by decide⟩ ∈ D then 1 else 0) =
      if (pairState D b ⟨4, by decide⟩ != ⟨0, by decide⟩) = true then 1 else 0 :=
    pair_sum ⟨4, by decide⟩
  have s5 : (if litV b ⟨10, by decide⟩ ∈ D then 1 else 0) +
      (if litV b ⟨11, by decide⟩ ∈ D then 1 else 0) =
      if (pairState D b ⟨5, by decide⟩ != ⟨0, by decide⟩) = true then 1 else 0 :=
    pair_sum ⟨5, by decide⟩
  omega

private theorem block_bounds (D : Finset (Fin 90))
    (hIndep : tx3Graph.IsIndepSet (D : Set (Fin 90)))
    (hDom : tx3Graph.IsDominating (D : Set (Fin 90))) (b : Fin 4) :
    6 ≤ blockCard D b ∧
    (port1V b ∉ D → port2V b ∉ D → 7 ≤ blockCard D b) ∧
    (port2V b ∉ D →
      (clV b ⟨1, by decide⟩ ∈ D ∨ clV b ⟨2, by decide⟩ ∈ D) →
      7 ≤ blockCard D b) := by
  have hval := blockValid_pairState D hIndep hDom b
  have hcert := block_certificate (decide (port1V b ∈ D)) (decide (port2V b ∈ D))
    (pairState D b ⟨0, by decide⟩) (pairState D b ⟨1, by decide⟩)
    (pairState D b ⟨2, by decide⟩) (pairState D b ⟨3, by decide⟩)
    (pairState D b ⟨4, by decide⟩) (pairState D b ⟨5, by decide⟩) hval
  have hsz := blockCard_eq_blockSize D hIndep hDom b
  have hcl1 := clIn_pairState D hIndep hDom b ⟨1, by decide⟩
  have hcl2 := clIn_pairState D hIndep hDom b ⟨2, by decide⟩
  rw [hsz]
  refine ⟨hcert.1, ?_, ?_⟩
  · intro hp1 hp2
    exact hcert.2.1 (by simp [hp1]) (by simp [hp2])
  · intro hp2 hcl
    refine hcert.2.2 (by simp [hp2]) ?_
    rw [hcl1, hcl2]
    simpa [decide_eq_true_eq] using hcl

/-! ### 6. Partition of `D.card` into outer 6 vertices + 4 blocks, and final `omega` -/

private theorem card_partition (D : Finset (Fin 90)) :
    (if (⟨0, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
    (if (⟨1, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
    (if (⟨2, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
    (if (⟨3, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
    (if (⟨4, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
    (if (⟨5, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
    blockCard D ⟨0, by decide⟩ + blockCard D ⟨1, by decide⟩ +
    blockCard D ⟨2, by decide⟩ + blockCard D ⟨3, by decide⟩ = D.card := by
  let sOuter : Finset (Fin 90) := D.filter (fun v => v.1 < 6)
  let sLit (b : Fin 4) : Finset (Fin 90) :=
    D.filter (fun v => 6 + 12 * b.1 ≤ v.1 ∧ v.1 < 6 + 12 * (b.1 + 1))
  let sCl (b : Fin 4) : Finset (Fin 90) :=
    D.filter (fun v => 54 + 9 * b.1 ≤ v.1 ∧ v.1 < 54 + 9 * (b.1 + 1))
  have hLit_eq : ∀ b : Fin 4, (Finset.univ.filter fun i : Fin 12 => litV b i ∈ D).card = (sLit b).card := by
    intro b
    apply Finset.card_bij (fun i _ => litV b i)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [sLit, Finset.mem_filter, litV]
      exact ⟨hi, by omega, by omega⟩
    · intro i₁ _ i₂ _ h
      have := congrArg Fin.val h; simp [litV] at this; ext; omega
    · intro v hv
      simp only [sLit, Finset.mem_filter] at hv
      have hveq : litV b ⟨v.1 - (6 + 12 * b.1), by omega⟩ = v := by
        ext; simp [litV]; omega
      exact ⟨⟨v.1 - (6 + 12 * b.1), by omega⟩, by simp [hveq, hv.1], hveq⟩
  have hCl_eq : ∀ b : Fin 4, (Finset.univ.filter fun c : Fin 9 => clV b c ∈ D).card = (sCl b).card := by
    intro b
    apply Finset.card_bij (fun c _ => clV b c)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [sCl, Finset.mem_filter, clV]
      exact ⟨hc, by omega, by omega⟩
    · intro c₁ _ c₂ _ h
      have := congrArg Fin.val h; simp [clV] at this; ext; omega
    · intro v hv
      simp only [sCl, Finset.mem_filter] at hv
      have hveq : clV b ⟨v.1 - (54 + 9 * b.1), by omega⟩ = v := by
        ext; simp [clV]; omega
      exact ⟨⟨v.1 - (54 + 9 * b.1), by omega⟩, by simp [hveq, hv.1], hveq⟩
  have hOuter_eq :
      (if (⟨0, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
      (if (⟨1, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
      (if (⟨2, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
      (if (⟨3, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
      (if (⟨4, by decide⟩ : Fin 90) ∈ D then 1 else 0) +
      (if (⟨5, by decide⟩ : Fin 90) ∈ D then 1 else 0) = sOuter.card := by
    have h6 : (Finset.univ.filter fun i : Fin 6 => (⟨i.1, by omega⟩ : Fin 90) ∈ D).card = sOuter.card := by
      apply Finset.card_bij (fun i _ => (⟨i.1, by omega⟩ : Fin 90))
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨hi, i.2⟩
      · intro i₁ _ i₂ _ h
        have := congrArg (Fin.val : Fin 90 → ℕ) h
        exact Fin.ext this
      · intro v hv
        rw [Finset.mem_filter] at hv
        exact ⟨⟨v.1, hv.2⟩, by simp [hv.1], by ext; rfl⟩
    have huniv6 : (Finset.univ : Finset (Fin 6)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
         ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩} := by decide
    rw [← h6, Finset.card_filter, huniv6]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.mk.injEq, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    omega
  have split_lt : ∀ (k : ℕ) (S : Finset (Fin 90)),
      (S.filter fun v => v.1 < k).card + (S.filter fun v => k ≤ v.1).card = S.card := by
    intro k S
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ v : Fin 90, (if v.1 < k then 1 else 0) + (if k ≤ v.1 then 1 else 0) = 1 := by
      intro v; split_ifs <;> omega
    simp [h1]
  have split_rng : ∀ (a b : ℕ), a ≤ b →
      (D.filter fun v => v.1 < a).card + (D.filter fun v => a ≤ v.1 ∧ v.1 < b).card =
      (D.filter fun v => v.1 < b).card := by
    intro a b hab
    have h := split_lt a (D.filter fun v => v.1 < b)
    have h1 : ((D.filter fun v => v.1 < b).filter fun v => v.1 < a) = D.filter fun v => v.1 < a := by
      ext v; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hv, _⟩, ha⟩; exact ⟨hv, ha⟩
      · rintro ⟨hv, ha⟩; exact ⟨⟨hv, by omega⟩, ha⟩
    have h2 : ((D.filter fun v => v.1 < b).filter fun v => a ≤ v.1) = D.filter fun v => a ≤ v.1 ∧ v.1 < b := by
      ext v; simp only [Finset.mem_filter]; tauto
    rw [h1, h2] at h; exact h
  have hall : (D.filter fun v => v.1 < 90) = D := by
    ext v; simp
  have r1 := split_rng 6 18 (by decide)
  have r2 := split_rng 18 30 (by decide)
  have r3 := split_rng 30 42 (by decide)
  have r4 := split_rng 42 54 (by decide)
  have r5 := split_rng 54 63 (by decide)
  have r6 := split_rng 63 72 (by decide)
  have r7 := split_rng 72 81 (by decide)
  have r8 := split_rng 81 90 (by decide)
  rw [hall] at r8
  have e0 := hLit_eq ⟨0, by decide⟩; have e1 := hLit_eq ⟨1, by decide⟩
  have e2 := hLit_eq ⟨2, by decide⟩; have e3 := hLit_eq ⟨3, by decide⟩
  have c0 := hCl_eq ⟨0, by decide⟩; have c1 := hCl_eq ⟨1, by decide⟩
  have c2 := hCl_eq ⟨2, by decide⟩; have c3 := hCl_eq ⟨3, by decide⟩
  unfold blockCard
  rw [hOuter_eq, e0, e1, e2, e3, c0, c1, c2, c3]
  dsimp [sOuter, sLit, sCl] at *
  omega

private theorem ite_add_le_one {P Q : Prop} [Decidable P] [Decidable Q]
    (h : ¬(P ∧ Q)) :
    (if P then 1 else 0) + (if Q then 1 else 0) ≤ 1 := by
  by_cases hp : P <;> by_cases hq : Q
  · exact absurd ⟨hp, hq⟩ h
  all_goals simp [hp, hq]

private theorem ite_or_imp {P Q R : Prop} [Decidable P] [Decidable Q]
    (h : ¬P → ¬Q → R) :
    (if P then 1 else 0) = 1 ∨ (if Q then 1 else 0) = 1 ∨ R := by
  by_cases hp : P
  · left; simp [hp]
  · by_cases hq : Q
    · right; left; simp [hq]
    · right; right; exact h hp hq

private theorem outer_arith (o0 o1 o2 o3 o4 o5 c0 c1 c2 c3 : ℕ)
    (h01 : o0 + o1 ≤ 1) (h23 : o2 + o3 ≤ 1) (h45 : o4 + o5 ≤ 1)
    (hc0 : 6 ≤ c0) (hc1 : 6 ≤ c1) (hc2 : 6 ≤ c2) (hc3 : 6 ≤ c3)
    (h0 : o0 = 1 ∨ o2 = 1 ∨ 7 ≤ c0)
    (h1 : o0 = 1 ∨ o3 = 1 ∨ 7 ≤ c1)
    (h2 : o1 = 1 ∨ o4 = 1 ∨ 7 ≤ c2)
    (h3 : o1 = 1 ∨ o5 = 1 ∨ 7 ≤ c3)
    (h23e : o2 = 1 ∨ o3 = 1 ∨ (7 ≤ c0 ∧ 7 ≤ c1))
    (h45e : o4 = 1 ∨ o5 = 1 ∨ (7 ≤ c2 ∧ 7 ≤ c3)) :
    28 ≤ o0 + o1 + o2 + o3 + o4 + o5 + c0 + c1 + c2 + c3 := by
  omega

theorem tx3Graph_indepDom_card_ge (D : Finset (Fin 90))
    (hIndep : tx3Graph.IsIndepSet (D : Set (Fin 90)))
    (hDom : tx3Graph.IsDominating (D : Set (Fin 90))) :
    28 ≤ D.card := by
  have hb0 := block_bounds D hIndep hDom ⟨0, by decide⟩
  have hb1 := block_bounds D hIndep hDom ⟨1, by decide⟩
  have hb2 := block_bounds D hIndep hDom ⟨2, by decide⟩
  have hb3 := block_bounds D hIndep hDom ⟨3, by decide⟩
  have hp0 : port1V ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
  have hp1 : port1V ⟨1, by decide⟩ = ⟨0, by decide⟩ := rfl
  have hp2 : port1V ⟨2, by decide⟩ = ⟨1, by decide⟩ := rfl
  have hp3 : port1V ⟨3, by decide⟩ = ⟨1, by decide⟩ := rfl
  have hq0 : port2V ⟨0, by decide⟩ = ⟨2, by decide⟩ := rfl
  have hq1 : port2V ⟨1, by decide⟩ = ⟨3, by decide⟩ := rfl
  have hq2 : port2V ⟨2, by decide⟩ = ⟨4, by decide⟩ := rfl
  have hq3 : port2V ⟨3, by decide⟩ = ⟨5, by decide⟩ := rfl
  rw [hp0, hq0] at hb0
  rw [hp1, hq1] at hb1
  rw [hp2, hq2] at hb2
  rw [hp3, hq3] at hb3
  have h01 : ¬((⟨0, by decide⟩ : Fin 90) ∈ D ∧ (⟨1, by decide⟩ : Fin 90) ∈ D) := by
    rintro ⟨h0, h1⟩; exact hIndep h0 h1 (by decide) (by decide)
  have h23 : ¬((⟨2, by decide⟩ : Fin 90) ∈ D ∧ (⟨3, by decide⟩ : Fin 90) ∈ D) := by
    rintro ⟨h2, h3⟩; exact hIndep h2 h3 (by decide) (by decide)
  have h45 : ¬((⟨4, by decide⟩ : Fin 90) ∈ D ∧ (⟨5, by decide⟩ : Fin 90) ∈ D) := by
    rintro ⟨h4, h5⟩; exact hIndep h4 h5 (by decide) (by decide)
  have hon := outer_nbs
  have hd2 := dom_by_nbs D hDom ⟨2, by decide⟩; rw [hon.2.2.1] at hd2
  have hd3 := dom_by_nbs D hDom ⟨3, by decide⟩; rw [hon.2.2.2.1] at hd3
  have hd4 := dom_by_nbs D hDom ⟨4, by decide⟩; rw [hon.2.2.2.2.1] at hd4
  have hd5 := dom_by_nbs D hDom ⟨5, by decide⟩; rw [hon.2.2.2.2.2] at hd5
  have h23_empty : (⟨2, by decide⟩ : Fin 90) ∉ D → (⟨3, by decide⟩ : Fin 90) ∉ D →
      7 ≤ blockCard D ⟨0, by decide⟩ ∧ 7 ≤ blockCard D ⟨1, by decide⟩ := by
    intro h2 h3
    refine ⟨hb0.2.2 h2 ?_, hb1.2.2 h3 ?_⟩
    · rcases hd2 with h | h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · exact Or.inl h
      · exact Or.inr h
    · rcases hd3 with h | h | h | h
      · exact absurd h h3
      · exact absurd h h2
      · exact Or.inl h
      · exact Or.inr h
  have h45_empty : (⟨4, by decide⟩ : Fin 90) ∉ D → (⟨5, by decide⟩ : Fin 90) ∉ D →
      7 ≤ blockCard D ⟨2, by decide⟩ ∧ 7 ≤ blockCard D ⟨3, by decide⟩ := by
    intro h4 h5
    refine ⟨hb2.2.2 h4 ?_, hb3.2.2 h5 ?_⟩
    · rcases hd4 with h | h | h | h
      · exact absurd h h4
      · exact absurd h h5
      · exact Or.inl h
      · exact Or.inr h
    · rcases hd5 with h | h | h | h
      · exact absurd h h5
      · exact absurd h h4
      · exact Or.inl h
      · exact Or.inr h
  rw [← card_partition D]
  exact outer_arith
    (if (⟨0, by decide⟩ : Fin 90) ∈ D then 1 else 0)
    (if (⟨1, by decide⟩ : Fin 90) ∈ D then 1 else 0)
    (if (⟨2, by decide⟩ : Fin 90) ∈ D then 1 else 0)
    (if (⟨3, by decide⟩ : Fin 90) ∈ D then 1 else 0)
    (if (⟨4, by decide⟩ : Fin 90) ∈ D then 1 else 0)
    (if (⟨5, by decide⟩ : Fin 90) ∈ D then 1 else 0)
    (blockCard D ⟨0, by decide⟩)
    (blockCard D ⟨1, by decide⟩)
    (blockCard D ⟨2, by decide⟩)
    (blockCard D ⟨3, by decide⟩)
    (ite_add_le_one h01) (ite_add_le_one h23) (ite_add_le_one h45)
    hb0.1 hb1.1 hb2.1 hb3.1
    (ite_or_imp hb0.2.1) (ite_or_imp hb1.2.1)
    (ite_or_imp hb2.2.1) (ite_or_imp hb3.2.1)
    (ite_or_imp h23_empty) (ite_or_imp h45_empty)

/-- Explicit 28-vertex independent dominating set witness (proves nonemptiness & exact `i = 28`). -/
def wit28Bool (u : Fin 90) : Bool :=
  u.1 ∈ ([0, 2, 7, 9, 11, 12, 14, 17, 19, 21, 23, 24, 27, 29,
          32, 34, 36, 38, 40, 43, 44, 47, 48, 53, 74, 78, 82, 86] : List Nat)

def wit28 : Finset (Fin 90) := Finset.univ.filter (fun u => wit28Bool u = true)

private theorem wit28_card : wit28.card = 28 := by decide

private theorem wit28_indep_aux :
    ∀ u : Fin 90, wit28Bool u = true →
      wit28Bool (tx3Nbs u).1 = false ∧
      wit28Bool (tx3Nbs u).2.1 = false ∧
      wit28Bool (tx3Nbs u).2.2 = false := by
  decide

private theorem wit28_dom_aux :
    ∀ u : Fin 90,
      wit28Bool u = true ∨
      wit28Bool (tx3Nbs u).1 = true ∨
      wit28Bool (tx3Nbs u).2.1 = true ∨
      wit28Bool (tx3Nbs u).2.2 = true := by
  decide

private theorem wit28_isIndepDom : tx3Graph.IsNIndepDominatingSet 28 wit28 := by
  refine ⟨?_, ?_, wit28_card⟩
  · intro x hx y hy _ hxy
    simp only [Finset.mem_coe, wit28, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hnb := wit28_indep_aux x hx
    simp only [tx3Graph, tx3Adj, Bool.or_eq_true, beq_iff_eq] at hxy
    rcases hxy with (rfl | rfl) | rfl
    · rw [hy] at hnb; cases hnb.1
    · rw [hy] at hnb; cases hnb.2.1
    · rw [hy] at hnb; cases hnb.2.2
  · intro u
    rcases wit28_dom_aux u with h | h | h | h
    · exact Or.inl (by simp [wit28, h])
    · exact Or.inr ⟨(tx3Nbs u).1, by simp [wit28, h], by simp [tx3Graph, tx3Adj]⟩
    · exact Or.inr ⟨(tx3Nbs u).2.1, by simp [wit28, h], by simp [tx3Graph, tx3Adj]⟩
    · exact Or.inr ⟨(tx3Nbs u).2.2, by simp [wit28, h], by simp [tx3Graph, tx3Adj]⟩

theorem tx3Graph_indepDominationNumber_eq : tx3Graph.indepDominationNumber = 28 := by
  apply le_antisymm
  · unfold SimpleGraph.indepDominationNumber
    exact Nat.sInf_le ⟨wit28, wit28_isIndepDom⟩
  · unfold SimpleGraph.indepDominationNumber
    apply le_csInf
    · exact ⟨28, wit28, wit28_isIndepDom⟩
    · rintro k ⟨D, hD⟩
      rw [← hD.card_eq]
      exact tx3Graph_indepDom_card_ge D hD.isIndep hD.isDominating

/-! ### 7. Main Theorems: Verbatim Disproof of TxGraffiti Conjecture 3 -/

/-- Strong constructive witness theorem: there exists a connected 3-regular graph
    on 90 vertices with `μ*(G) ≤ 27 < 28 = i(G)`. -/
theorem counterexample_tx_graffiti_conjecture_3 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 90 ∧
      G.Connected ∧
      (∀ v, G.degree v = 3) ∧
      G.saturationNumber ≤ 27 ∧
      G.indepDominationNumber = 28 :=
  ⟨Fin 90, inferInstance, inferInstance, tx3Graph, inferInstance,
    Fintype.card_fin 90, tx3Graph_connected, tx3Graph_regular,
    tx3Graph_saturationNumber_le, tx3Graph_indepDominationNumber_eq⟩

/-- Exact verbatim negation of `Arxiv.«2507.17780».tx_graffiti_conjecture_3`
    from `FormalConjectures/Arxiv/2507.17780/3.lean`. -/
theorem tx_graffiti_conjecture_3_disproved :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (r : ℕ) (_hReg : ∀ v, G.degree v = r) (_hr : 1 ≤ r),
      G.indepDominationNumber ≤ G.saturationNumber := by
  intro h
  have hle := h (Fin 90) tx3Graph 3 tx3Graph_regular (by decide)
  have hsat := tx3Graph_saturationNumber_le
  have hind := tx3Graph_indepDominationNumber_eq
  omega

end Godelnütz.TxGraffitiConjecture3
