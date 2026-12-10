import Submission.CfsModel

/-! Interfaces for the simple path partition and routing stages. -/

namespace EGApprox
open SimpleGraph Finset
universe u
variable {V : Type u}

/-- A simple path indexed together with its ends. -/
structure ClientPath (G : SimpleGraph V) where
  x : V
  y : V
  walk : G.Walk x y
  simple : walk.IsPath
  ne : x ≠ y

open scoped Classical in
/-- Bounded-endpoint-load path decomposition of the induced graph on any finite client set. -/
def FewPaths : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (S : Finset V),
  ∃ (m : ℕ) (p : Fin m → ClientPath G), m ≤ S.card ∧
    (∀ i, (p i).walk.support.toFinset ⊆ S) ∧
    (Set.univ : Set (Fin m)).PairwiseDisjoint (fun i ↦ (p i).walk.edges.toFinset) ∧
    (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ i, s(x,y) ∈ (p i).walk.edges) ∧
    (∀ v, (Finset.univ.filter (fun i ↦ (p i).x = v ∨ (p i).y = v)).card ≤ 2)

open scoped Classical in
/-- The reusable property of a routing pool. -/
def CfsRoutable [Fintype V] (G : SimpleGraph V) (W U : Finset V) (k : ℕ) : Prop :=
  ∀ x ∈ W \ U, ∀ y ∈ W \ U, x ≠ y → ∀ A : Finset (Sym2 V),
    A.card ≤ 8*k^110 → (A.filter (fun e ↦ x ∈ e)).card ≤ 2 →
    (A.filter (fun e ↦ y ∈ e)).card ≤ 2 →
    ∃ q : G.Walk x y, q.IsPath ∧ 2 ≤ q.length ∧ q.length ≤ 2 + k^10 ∧
      (∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ U) ∧ Disjoint q.edges.toFinset A
end EGApprox
