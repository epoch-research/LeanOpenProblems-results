import Submission.PathPartition

/-! # Terms for closing primary paths through a labeled reservoir -/

namespace EG.High

open SimpleGraph
open scoped Classical

universe u v w
variable {V : Type u} {K : Type v} {I : Type w}

/-- The vertices used by an edge family. -/
noncomputable def feet (E : Finset (Sym2 V)) : Finset V := E.biUnion Sym2.toFinset

/-- Edges and interior vertices of a primary path, relative to its complete-graph ambient. -/
noncomputable def pe (p : OpPath V) : Finset (Sym2 V) := p.walk.edges.toFinset
noncomputable def interior (p : OpPath V) : Finset V := p.walk.support.toFinset \ {p.start, p.stop}

/-- The unordered nonconstant label transitions of a path. -/
noncomputable def crossTypes (lab : V → K) (p : OpPath V) : Finset (Sym2 K) :=
  ((pe p).image (Sym2.map lab)).filter (fun t => ¬ t.IsDiag)

/-- Edges for moving the endpoints into a reservoir, ignoring stationary moves. -/
noncomputable def portEdges (p : OpPath V) (a b : V) : Finset (Sym2 V) :=
  (if p.start = a then ∅ else {s(p.start,a)}) ∪ (if p.stop = b then ∅ else {s(p.stop,b)})

/-- Terminals of the local routing problem at a primary path. -/
noncomputable def terms (X : Finset (Sym2 V)) (a b : V) : Finset V := insert a (insert b (feet X))

/-- All ordered routes requested inside a label, counted once per primary path. -/
noncomputable def jobs [Fintype I] (lab : V → K) (T : I → Finset V) : Finset (I × V × V) :=
  Finset.univ.biUnion fun i => (((T i) ×ˢ (T i)).filter fun xy =>
    lab xy.1 = lab xy.2 ∧ xy.1 ≠ xy.2).image (Prod.mk i)

/-- One cross edge per demanded label pair per path. Supports need not be disjoint,
but cross edges cannot be reused between paths. -/
structure LinkPlan {I : Type w} (lab : V → K) (p : I → OpPath V) where
  link : I → Finset (Sym2 V)
  labels : ∀ i, (link i).image (Sym2.map lab) = crossTypes lab (p i)
  card_le : ∀ i, (link i).card ≤ (crossTypes lab (p i)).card
  disj : ∀ {i j}, i ≠ j → Disjoint (link i) (link j)

end EG.High
