import Submission.Centers
import Submission.VertexRegion
import Submission.UnionBalls
import Submission.Layers
import Submission.Outside

/-! # Four-colorability from a hierarchy of short-walk transversals -/
open SimpleGraph
namespace Erdos74

/-- Each scale supplies few edges that meet the short odd walks. Taking growing
neighborhoods of their endpoints gives a layering with bipartite layers. -/
theorem shortBudget_colorable {V : Type*} (G : SimpleGraph V)
    (h : ∀ i, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ (x : V) (p : (G.deleteEdges E).Walk x x), p.length ≤ protectionLength i → Even p.length) :
    G.Colorable 4 := by
  choose E hE hwalk using h
  obtain ⟨S, hzero, hinc, hend, hsize⟩ := exists_edgeCenters E hE
  let U (i : ℕ) := vertexRegion G (S i) i
  apply layerColorable G U
  · simp [U, hzero]
  · intro i x y hx hxy
    exact vertexRegion_adj G (hinc i) hx hxy
  · intro i
    apply vertexRegion_layer_bipartite G (S i) (S (i+1)) i (E i) (hend i) (hinc i)
    apply color_union_balls
    intro x p hp
    exact hwalk i x p (hp.trans (protectionLength_covers (hsize (i+1))))
  · apply outsideColorable G U E protectionLength
    · intro i x y he
      exact vertexRegion_mem G (hend i he) i
    · exact fun n => ⟨n, protectionLength_unbounded n⟩
    · exact hwalk
end Erdos74
