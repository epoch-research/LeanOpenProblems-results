import Submission.Centers
import Submission.Layers
import Submission.VertexRegion
import Submission.Outside
import Submission.UnionBalls

/-! # Four colors from global bounds on short odd walks

At scale `i` take all exceptional edge endpoints seen so far as centers, and expand
out to radius `i`.  The successive differences are bipartite: within a difference
we have no exceptional edges at that scale, and there are too few centers for the
next region to admit an odd cycle in the graph after deletion. Neighborhoods of one
region lie in the next, so two alternating pairs of colors suffice.
-/

namespace Erdos74

open SimpleGraph

/-- If for every `i` one can hit all odd closed walks up to the `i`th length cutoff
using at most `i` edges, then the graph is four-colorable. -/
theorem shortBudget_colorable {V : Type*} (G : SimpleGraph V)
    (h : ∀ i, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ (x : V) (p : (G.deleteEdges E).Walk x x), p.length ≤ protectionLength i → Even p.length) :
    G.Colorable 4 := by
  classical
  choose E hE hwalk using h
  obtain ⟨S, hzero, hstep, hend, hcard⟩ := exists_edgeCenters E hE
  let U i := vertexRegion G (S i) i
  apply layerColorable G U
  · simp [U, hzero]
  · intro i x y hx hxy
    exact vertexRegion_adj G (hstep i) hx hxy
  · intro i
    apply vertexRegion_layer_bipartite G (S i) (S (i+1)) i (E i) (hend i) (hstep i)
    apply color_union_balls
    intro x p hp
    apply hwalk i x p
    exact hp.trans (protectionLength_covers (hcard (i+1)))
  · apply outsideColorable G U E protectionLength
    · intro i x y he
      exact vertexRegion_mem G (hend i he) i
    · exact fun m => ⟨m, protectionLength_unbounded m⟩
    · exact hwalk

end Erdos74
