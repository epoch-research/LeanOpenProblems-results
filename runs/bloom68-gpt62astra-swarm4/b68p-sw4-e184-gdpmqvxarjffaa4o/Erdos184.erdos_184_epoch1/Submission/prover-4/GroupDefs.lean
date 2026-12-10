import FormalConjecturesUtil

/-! # Partial routings of grouped terminal pairs -/
namespace EG184
namespace GroupRoute
open SimpleGraph
open scoped Classical

universe u v w

variable {V : Type u} [Fintype V] [DecidableEq V] {I : Type v} [Fintype I]
variable {J : Type w} (G : SimpleGraph V) (a b : I → V) (g : I → J)

/-- Edges reserved by the already processed requests. -/
noncomputable def used (s : Finset I) (p : ∀ i, G.Walk (a i) (b i)) : Finset (Sym2 V) :=
  s.biUnion (fun i => (p i).edges.toFinset)

/-- Count only internal uses; fixed endpoints are budgeted separately. -/
noncomputable def inside (s : Finset I) (p : ∀ i, G.Walk (a i) (b i)) (v : V) : ℕ :=
  (s.filter fun i => v ∈ (p i).support ∧ v ≠ a i ∧ v ≠ b i).card

/-- `Packed` includes future avoidance of the terminals of every distinct request of
one cohort, so that later paths may start at their own terminals safely. -/
structure Packed (s : Finset I) (p : ∀ i, G.Walk (a i) (b i)) (L h : ℕ) : Prop where
  path : ∀ i ∈ s, (p i).IsPath
  len : ∀ i ∈ s, (p i).length ≤ L
  disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (p i).edgeSet (p j).edgeSet
  apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i = g j → List.Disjoint (p i).support (p j).support
  safe : ∀ i ∈ s, ∀ j, i ≠ j → g i = g j → a j ∉ (p i).support ∧ b j ∉ (p i).support
  cap : ∀ v, inside G a b s p v ≤ h

/-- The forbidden vertices for a new request: saturated nonterminals, supports of all
previous paths of its cohort, and terminals of all other requests of its cohort. -/
noncomputable def forbidden (s : Finset I) (p : ∀ i, G.Walk (a i) (b i)) (h : ℕ) (i : I) : Finset V :=
  ((Finset.univ.filter (fun z => h ≤ inside G a b s p z)) \ {a i,b i}) ∪
    ((s.filter (fun j => g j = g i)).biUnion (fun j => (p j).support.toFinset)) ∪
      ((Finset.univ.filter (fun j => j ≠ i ∧ g j = g i)).biUnion (fun j => {a j,b j}))

end GroupRoute
end EG184
