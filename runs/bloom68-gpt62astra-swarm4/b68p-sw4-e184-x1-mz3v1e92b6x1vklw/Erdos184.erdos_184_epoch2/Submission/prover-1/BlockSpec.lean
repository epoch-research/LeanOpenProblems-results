import FormalConjecturesUtil

/-! Interfaces for the finite cut-dense blocks and their short path reservoirs. -/

open SimpleGraph Finset

namespace Erdos184.Blocks
open scoped Classical
variable {V : Type*} [Fintype V]

/-- The cut-density bound with reciprocal `L^50`. -/
def CutDense (G : SimpleGraph V) (L : ℕ) (D : Finset V) : Prop :=
  ∀ S ⊆ D, S.card * (D \ S).card ≤ L^50 * (G.interedges S (D \ S)).card

/-- At root `x` in `D`, depths bound a system of descending, well-populated layers. -/
structure Layers (G : SimpleGraph V) (L : ℕ) (D : Finset V) (x : V) where
  dep : V → ℕ
  root : dep x = 0
  pos : ∀ y ∈ D, y ≠ x → 0 < dep y
  bound : ∀ y ∈ D, dep y ≤ L^90
  first : ∀ y ∈ D, dep y = 1 → G.Adj y x
  descent : ∀ y ∈ D, 1 < dep y →
    L^9890 ≤ (D.filter (fun z ↦ dep z < dep y ∧ G.Adj y z)).card

/-- Finite uncolored family of neighbor requirements from one layer system. -/
noncomputable def layerSet (G : SimpleGraph V) (D : Finset V) (dep : V → ℕ) (y : V) : Finset V :=
  D.filter fun z ↦ dep z < dep y ∧ G.Adj y z

/-- Connector between any allowed pair. Only internal vertices are in the reservoir, and
forbidden internal vertices and used edges are avoided. -/
def Router (G : SimpleGraph V) (L : ℕ) (D R : Finset V) : Prop :=
  ∀ {x y : V}, x ∈ D → y ∈ D → x ∉ R → y ∉ R → x ≠ y →
    ∀ (used : SimpleGraph V) (Q : Finset V),
    used.edgeFinset.card ≤ L^13600 → used.degree x ≤ L^8200 → used.degree y ≤ L^8200 →
    Q.card ≤ L^4000 → ∃ p : G.Walk x y,
    p.IsPath ∧ 2 ≤ p.length ∧ p.length ≤ L^100 ∧
    (∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ D ∧ z ∈ R ∧ z ∉ Q) ∧
    Disjoint p.edgeSet used.edgeSet

/-- Data for assembling all outer cycles at integer scale `L`. -/
structure RobustData (G : SimpleGraph V) (L : ℕ) where
  parts : Finset (Finset V)
  disj : (parts : Set (Finset V)).PairwiseDisjoint id
  count : parts.card ≤ L^4
  missing : (Finset.univ \ parts.biUnion id).card ≤ L^9960
  R : Finset V
  W : Finset V
  disjRW : Disjoint R W
  cardR : R.card ≤ L^9850
  cardW : W.card ≤ L^9720
  router : ∀ D ∈ parts, Router G L D R
  ports : ∀ D ∈ parts, ∀ D' ∈ parts, D ≠ D' → L^13300 ≤ (G.interedges D D').card →
    L^12700 ≤ (G.interedges (D ∩ W) (D' ∩ W)).card

end Erdos184.Blocks
