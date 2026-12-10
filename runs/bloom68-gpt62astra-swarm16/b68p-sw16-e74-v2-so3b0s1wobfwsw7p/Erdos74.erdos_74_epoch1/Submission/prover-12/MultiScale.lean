import Submission.Layers
import Submission.Outside
import Submission.VertexRegion
import Submission.UnionBalls
import Submission.Centers

/-! # From small deletion budgets for short odd walks to a coloring -/

open SimpleGraph

namespace Erdos74

variable {V : Type*}

/-- If at each scale `i` all short odd walks can be hit with `i` edges, then
four colors suffice for the entire graph. -/
theorem shortBudget_colorable (G : SimpleGraph V)
    (h : ∀ i, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ x (p : (G.deleteEdges E).Walk x x), p.length ≤ protectionLength i → Even p.length) :
    G.Colorable 4 := by
  classical
  choose E hE hwalk using h
  obtain ⟨S, h₀, hsucc, hend, hcard⟩ := exists_edgeCenters E hE
  let U (i : ℕ) := vertexRegion G (S i) i
  apply layerColorable G U
  · simp only [U, h₀, vertexRegion_empty]
  · intro i x y hx hxy
    exact vertexRegion_adj G (hsucc i) hx hxy
  · intro i
    apply vertexRegion_layer_bipartite G (S i) (S (i+1)) i (E i) (hend i) (hsucc i)
    apply color_union_balls
    intro x p hp
    exact hwalk i x p (hp.trans (protectionLength_covers (hcard (i+1))))
  · refine outsideColorable G U E protectionLength ?_ (fun m => ⟨m, protectionLength_unbounded m⟩) hwalk
    intro i x y he
    exact vertexRegion_mem G (hend i he) i

end Erdos74
