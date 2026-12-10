import FormalConjecturesUtil

/-! Small robust reservoirs and their connectors. -/

open SimpleGraph
namespace Erdos184.Highmin

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- A small set supporting short robust auxiliary-graph paths and lifts of the hops. -/
structure RouterPool (G J : SimpleGraph V) (Cs : Finset (Finset V)) (U : Finset V)
    (k : ℕ) : Prop where
  small : U.card ≤ k ^ 991
  hop : ∀ x y : V, J.Adj x y → k ^ 85 ≤
    (((G.neighborFinset x ∩ G.neighborFinset y) ∩ U).card)
  aux : ∀ C ∈ Cs, ∀ x ∈ C, ∀ y ∈ C, x ∉ U → y ∉ U →
    ∀ W : Finset V, W.card < k ^ 930 →
      ∃ p : J.Walk x y, p.IsPath ∧ p.length ≤ k ^ 9 ∧
        ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ U \ W

/-- A realized connector. Its support except for marked endpoints is in the reserve. -/
structure Link (G : SimpleGraph V) (U : Finset V) (x y : V) where
  walk : G.Walk x y
  path : walk.IsPath
  body : ∀ z ∈ walk.support, z = x ∨ z = y ∨ z ∈ U
  touch : ∀ e ∈ walk.edges, ∃ z ∈ U, z ∈ e

open scoped Classical in
noncomputable def Link.edges {G : SimpleGraph V} {U : Finset V} {x y : V}
    (p : Link G U x y) : Finset (Sym2 V) := p.walk.edges.toFinset
open scoped Classical in
noncomputable def Link.inner {G : SimpleGraph V} {U : Finset V} {x y : V}
    (p : Link G U x y) : Finset V := p.walk.support.toFinset \ {x, y}
open scoped Classical in
noncomputable def edgeLoad (E : Finset (Sym2 V)) (v : V) := (E.filter (v ∈ ·)).card

open scoped Classical in
/-- Greedy connectors can avoid a finite edge load and one short list of internal vertices. -/
def FreshOracle (G : SimpleGraph V) (Cs : Finset (Finset V)) (U : Finset V) (k : ℕ) : Prop :=
  ∀ (C : Finset V), C ∈ Cs → ∀ (x y : V), x ∈ C → y ∈ C → x ∉ U → y ∉ U →
  ∀ (E : Finset (Sym2 V)) (B : Finset V), E.card ≤ 128 * Fintype.card V * k ^ 9 →
    B.card ≤ 2 * k ^ 9 + 2 → edgeLoad E x < k ^ 80 → edgeLoad E y < k ^ 80 →
    ∃ p : Link G U x y, p.walk.length ≤ 2 * k ^ 9 ∧ Disjoint p.edges E ∧ Disjoint p.inner B

end Erdos184.Highmin
