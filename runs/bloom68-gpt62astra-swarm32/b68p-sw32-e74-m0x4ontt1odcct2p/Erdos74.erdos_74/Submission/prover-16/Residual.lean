import FormalConjecturesUtil
/-! # Restricting away from deleted edges -/
open SimpleGraph
namespace Erdos74.Disproof
variable {V : Type*}

theorem induce_after_deleting_elsewhere (G : SimpleGraph V) (S : Set V)
    (E : Set (Sym2 V)) (away : ∀ x ∈ S, ∀ y ∈ S, s(x, y) ∉ E) :
    (G.deleteEdges E).induce S = G.induce S := by
  ext x y
  change (G.deleteEdges E).Adj x.val y.val ↔ G.Adj x.val y.val
  simpa only [deleteEdges_adj, and_iff_left_iff_imp] using
    (fun (_ : G.Adj x.val y.val) => away _ x.prop _ y.prop)

end Erdos74.Disproof
