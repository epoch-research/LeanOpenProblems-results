import Submission.E184.Cost

/-! # Interface to one routing core -/

namespace Erdos184.EG
variable {V : Type*} [DecidableEq V]

/-- A collection of requests at a single core: each of the right vertices is used
at most once among all endpoints. Directions are only for specifying the two ends. -/
structure Requests (rows : Finset V) (S : Finset (V × V)) : Prop where
  mem : ∀ p ∈ S, p.1 ∈ rows ∧ p.2 ∈ rows ∧ p.1 ≠ p.2
  disj : (S : Set (V × V)).PairwiseDisjoint (fun p => ({p.1,p.2} : Finset V))

/-- A simple route inside `zone`, with edges from `free`. Endpoints may coincide;
the length zero path `[x]` is then permitted. -/
structure Routes (zone : Finset V) (free : ESet V) (gate : V → V) (S : Finset (V × V))
    (path : V × V → List V) : Prop where
  head : ∀ p ∈ S, (path p).head? = some (gate p.1)
  last : ∀ p ∈ S, (path p).getLast? = some (gate p.2)
  simple : ∀ p ∈ S, (path p).Nodup
  inside : ∀ p ∈ S, ∀ v ∈ path p, v ∈ zone
  edges : ∀ p ∈ S, pathEdges (path p) ⊆ free
  disj : (S : Set (V × V)).PairwiseDisjoint (fun p => pathEdges (path p))

/-- One previously retired core and its later pending incidences. -/
structure Bank (V : Type*) [DecidableEq V] where
  zone : Finset V
  rows : Finset V
  gate : V → V
  reserve : ESet V
  level : ℕ
  enter : ∀ r ∈ rows, gate r ∈ zone
  sep : Disjoint rows zone
  router : ∀ S, Requests rows S → ∃ path, Routes zone reserve gate S path

/-- The still pending original edges; one row (younger vertex) per bank. -/
def Bank.spoke (b : Bank V) (r : V) : Sym2 V := s(b.gate r, r)
def Bank.spokes (b : Bank V) : ESet V := b.rows.image b.spoke

end Erdos184.EG
