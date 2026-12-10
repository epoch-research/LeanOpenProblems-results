import Submission.CoreSingleRoute

/-! # Capacity control for the high-phase routers -/

namespace EG.High
open Finset Erdos184.Core

/-- Only local witness edges (and any deliberately kept small reservations)
are counted in this state, not the bulk primary paths being closed. -/
structure RouterState {V : Type*} [Fintype V] (r t : ℕ) (U : Finset (Sym2 V)) : Prop where
  card_le : U.card ≤ t * r^1084
  load_le : ∀ v : V, (usedNeighbors univ U v).card ≤ t * r^710

/-- Properties of a simultaneous routing through specified transits `R j`,
restricted separately for each job by `W j`. -/
structure BatchRoutes {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (r t : ℕ) (R W : I → Finset V) (U : Finset (Sym2 V))
    {x y : I → V} (p : (j : I) → G.Walk (x j) (y j)) : Prop where
  isPath : ∀ j, (p j).IsPath
  length_le : ∀ j, (p j).length ≤ 3 * r^44
  interior : ∀ j v, v ∈ (p j).support.tail.dropLast → v ∈ R j \ W j
  avoid : ∀ j, Disjoint (p j).edges.toFinset (insert s(x j,y j) U)
  pairwise_disjoint : ∀ i j, i ≠ j → Disjoint (p i).edges.toFinset (p j).edges.toFinset
  state : RouterState r (t+1) (U ∪ univ.biUnion fun j ↦ (p j).edges.toFinset)

/-- A local routing primitive for the greedy batch builder.  The last field
bounds the *old* used degree of every new interior vertex; this permits
pointwise load control over an entire batch, without asking routing endpoints
to be unsaturated. -/
def StepAvailable {I V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (x y : I → V) (R W : I → Finset V) : Prop :=
  ∀ j (U : Finset (Sym2 V)), U.card ≤ r^1090 →
    (usedNeighbors univ U (x j)).card ≤ r^800 →
    (usedNeighbors univ U (y j)).card ≤ r^800 →
    ∃ p : G.Walk (x j) (y j), p.IsPath ∧ p.length ≤ 3*r^44 ∧
      Disjoint p.edges.toFinset (insert s(x j,y j) U) ∧
      ∀ v ∈ p.support.tail.dropLast, v ∈ R j \ W j ∧ (usedNeighbors univ U v).card ≤ r^700

end EG.High
