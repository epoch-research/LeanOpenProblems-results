import FormalConjecturesUtil

/-! Permutation model of an edge partition into directed closed trails. -/
namespace EG184
open SimpleGraph
open scoped Classical

variable {V E : Type*}

/-- Oriented representatives of the (undirected) edges, and the succeeding edge of
    each edge in its closed trail. -/
structure Tours (G : SimpleGraph V) where
  tail : G.edgeSet → V
  head : G.edgeSet → V
  edge_eq : ∀ e, s(tail e, head e) = (e : Sym2 V)
  next : Equiv.Perm G.edgeSet
  continuous : ∀ e, head e = tail (next e)

noncomputable def orbitSet [Fintype E] (p : Equiv.Perm E) (i : E) : Finset E :=
  Finset.univ.filter (p.SameCycle i)

noncomputable def orbitFamily [Fintype E] (p : Equiv.Perm E) : Finset (Finset E) :=
  Finset.univ.image (orbitSet p)

/-- Vertex simplicity of each orbit. -/
def SimpleTours (t : E → V) (p : Equiv.Perm E) : Prop :=
  ∀ i j, p.SameCycle i j → t i = t j → i = j

end EG184
