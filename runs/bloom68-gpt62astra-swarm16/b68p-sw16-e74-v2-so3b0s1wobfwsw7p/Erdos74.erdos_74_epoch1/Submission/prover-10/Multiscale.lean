import Submission.Centers
import Submission.Layers
import Submission.Outside
import Submission.VertexRegion
import Submission.UnionBalls

/-! # A multiscale bipartition criterion for 4-colorability -/
namespace Erdos74
open SimpleGraph

/-- A finite budget of deletions protecting increasingly large odd-walk lengths
forces a global four-coloring. -/
theorem protection_implies_colorable {V : Type*} (G : SimpleGraph V)
    (h : ∀ i, ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ x (p : (G.deleteEdges E).Walk x x),
      p.length ≤ protectionLength i → Even p.length) : G.Colorable 4 := by
  classical
  choose E hE hwalk using h
  obtain ⟨S, hzero, hstep, hend, hcard⟩ := exists_edgeCenters E hE
  let U (i : ℕ) : Set V := vertexRegion G (S i) i
  apply layerColorable G U
  · simp [U, hzero]
  · exact fun i _ _ hx hxy ↦ vertexRegion_adj G (hstep i) hx hxy
  · intro i
    apply vertexRegion_layer_bipartite G _ _ _ (E i) (hend i) (hstep i)
    apply color_union_balls
    exact fun x p hp ↦ hwalk i x p (hp.trans (protectionLength_covers (hcard (i+1))))
  · apply outsideColorable G U E protectionLength _ _ hwalk
    · exact fun i _ _ he ↦ vertexRegion_mem G (hend i he) i
    · exact fun m ↦ ⟨m, protectionLength_unbounded m⟩
end Erdos74
