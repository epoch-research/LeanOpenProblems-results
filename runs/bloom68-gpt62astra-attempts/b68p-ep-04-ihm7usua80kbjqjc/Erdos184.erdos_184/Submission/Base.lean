import FormalConjecturesUtil

namespace EG
open SimpleGraph
open scoped Classical

variable {V : Type*}

/-- Edge sets that admit a partition within a given budget. -/
inductive Pack {V : Type*} : Finset (Sym2 V) → ℕ → Prop
  | empty : Pack ∅ 0
  | single {e : Sym2 V} : ¬ e.IsDiag → Pack {e} 1
  | cycle {G : SimpleGraph V} {v : V} {p : G.Walk v v} :
      p.IsCycle → Pack p.edges.toFinset 1
  | union {E F : Finset (Sym2 V)} {a b : ℕ} :
      Pack E a → Pack F b → Disjoint E F → Pack (E ∪ F) (a + b)
  | mono {E : Finset (Sym2 V)} {a b : ℕ} : Pack E a → a ≤ b → Pack E b

structure Journey (G : SimpleGraph V) where
  src : V
  dst : V
  walk : G.Walk src dst

noncomputable def Journey.edges {G : SimpleGraph V} (p : Journey G) : Finset (Sym2 V) :=
  p.walk.edges.toFinset

section
variable [Fintype V]

/-- Edges with both ends in U. -/
noncomputable def inside (G : SimpleGraph V) (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ U
/-- Number of neighbors in U. -/
noncomputable def degIn (G : SimpleGraph V) (U : Finset V) (v : V) : ℕ :=
  (U.filter (G.Adj v)).card
/-- Number of ordered adjacent pairs in X × Y. -/
noncomputable def cutSize (G : SimpleGraph V) (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, degIn G Y x
/-- Edge expansion for a cluster, including small vertex sets. -/
def Expands (G : SimpleGraph V) (R : Finset V) (h : ℕ) : Prop :=
  ∀ Y ⊆ R, 2 * Y.card ≤ R.card → h * Y.card ≤ cutSize G Y (R \ Y)

/-- A path preparation with bounded end demand. -/
structure Prepared (G : SimpleGraph V) (U : Finset V) (K : ℕ) where
  singles : Finset (Sym2 V)
  paths : Finset (Journey G)
  isPath : ∀ p ∈ paths, p.walk.IsPath
  distinctEnds : ∀ p ∈ paths, p.src ≠ p.dst
  stays : ∀ p ∈ paths, ∀ v ∈ p.walk.support, v ∈ U
  partition : singles ∪ paths.biUnion Journey.edges = inside G U
  singleDisj : Disjoint singles (paths.biUnion Journey.edges)
  pathDisj : Set.PairwiseDisjoint (paths : Set (Journey G)) Journey.edges
  singlesBound : singles.card ≤ K * U.card
  pathsBound : paths.card ≤ K * U.card
  endBound : ∀ v, (paths.filter fun p => p.src = v ∨ p.dst = v).card ≤ K

/-- A system of router clusters with terminals labeled by clusters. -/
structure Routers (G : SimpleGraph V) (W S : Finset V) (k : ℕ) where
  clusters : Finset (Finset V)
  T : Finset V
  label : V → Finset V
  terminals : T ⊆ S
  sizeT : S.card ≤ 8 * T.card
  label_mem : ∀ v ∈ T, label v ∈ clusters
  inW : ∀ R ∈ clusters, R ⊆ W
  isolated : ∀ R ∈ clusters, Disjoint R T
  separate : Set.PairwiseDisjoint (clusters : Set (Finset V)) id
  count : clusters.card ≤ k^45
  exp : ∀ R ∈ clusters, Expands G R (k^960)
  fans : ∀ v ∈ T, k^930 ≤ degIn G (label v) v

end
end EG
