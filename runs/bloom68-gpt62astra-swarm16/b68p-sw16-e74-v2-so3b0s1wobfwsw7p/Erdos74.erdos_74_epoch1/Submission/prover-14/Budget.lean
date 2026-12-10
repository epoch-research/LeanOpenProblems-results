import Submission.Centers14
import Submission.Regions
import Submission.UnionBalls
import Submission.Layers

/-! # Four-coloring from a slowly growing global short-cycle transversal -/

open SimpleGraph

namespace Erdos74

variable {V : Type*}

def cutoff (i : ℕ) := (2*(i+1)+1)*3^(2*(i+2)^2)

/-- In a graph where all odd closed walks through the `i`-th length cutoff can be
hit by only `i` edges, successive neighborhoods of these endpoints have bipartite
layers. Their parities can therefore be combined into a coloring with four colors. -/
theorem budget_colorable (G : SimpleGraph V) (h : ∀ i, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ (v : V) (p : (G.deleteEdges E).Walk v v), p.length ≤ cutoff i → Even p.length) :
    G.Colorable 4 := by
  classical
  choose E hcard hwalk using h
  obtain ⟨S, hzero, hnext, hend, hbound⟩ := exists_centers E hcard
  let U (i : ℕ) := vertexRegion G (S i) i
  apply layerColorable G U
  · simp [U,hzero]
  · intro i x y hx hxy
    exact vertexRegion_adj G (hnext i) hx hxy
  · intro i
    apply vertexRegion_layer_bipartite G (S i) (S (i+1)) i (E i) (hend i) (hnext i)
    apply color_union_balls
    intro x p hlen
    apply hwalk i x p
    refine hlen.trans ?_
    unfold cutoff
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hbound (i+1)))
  · apply outsideColorable G U E cutoff ?_ ?_ hwalk
    · intro i x y he
      exact vertexRegion_mem G (hend i he) i
    · intro m
      refine ⟨m, ?_⟩
      exact (show m ≤ 2*(m+1)+1 by omega).trans <| Nat.le_mul_of_pos_right _ (by positivity)

end Erdos74
