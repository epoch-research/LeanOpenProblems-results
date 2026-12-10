import FormalConjecturesUtil

/-! # Edge realizations for a reduced graph with one contracted vertex -/

namespace Erdos184.Portal
open SimpleGraph

variable {V R : Type*} {G : SimpleGraph V} {H : SimpleGraph R}

/-- Each edge of the reduced graph `H` is represented by an edge of `G` whose endpoints
project back to the prescribed ends. Away from the one portal, incidences are rigid. -/
structure Realization (H : SimpleGraph R) (G : SimpleGraph V) where
  hub : R
  proj : V → R
  tip : H.Dart → V
  proj_tip : ∀ d, proj (tip d) = d.fst
  adj : ∀ d, G.Adj (tip d) (tip d.symm)
  rigid : ∀ d e, d.fst = e.fst → d.fst ≠ hub → tip d = tip e

namespace Realization
variable (f : Realization H G)

def edge (d : H.Dart) : Sym2 V := s(f.tip d,f.tip d.symm)
@[simp] lemma edge_symm (d : H.Dart) : f.edge d.symm = f.edge d := by simp [edge, Sym2.eq_swap]
@[simp] lemma project_edge (d : H.Dart) : Sym2.map f.proj (f.edge d) = d.edge := by
  simp [edge, f.proj_tip, Dart.edge]

lemma edge_mem (d : H.Dart) : f.edge d ∈ G.edgeSet := f.adj _

def linkSet : Set (Sym2 V) := Set.range f.edge

lemma edge_eq_of_original {d e : H.Dart} (h : d.edge = e.edge) : f.edge d = f.edge e := by
  rcases (dart_edge_eq_iff _ _).mp h with rfl | rfl <;> simp

end Realization
end Erdos184.Portal
