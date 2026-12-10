import Submission.Paths.PathCover
import Submission.ParityCorrection
import Submission.WindingInit
import Submission.DenseIface

/-! ## Path partitions with bounded endpoint multiplicity -/

namespace Erdos184
open SimpleGraph
open scoped Classical

/-- Apply the winding initialization to the ordered bipartite lift and cut at its descents. -/
theorem packedPaths_nonempty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Nonempty (PackedPaths G) := by
  classical
  refine exists_pathCover_of_transitions G Erdos184.exists_parity_correction ?_
  intro E A B _ _ _ _ _ a b hij hea heb
  obtain ⟨R,ha,hb⟩ := Erdos184.exists_balanced_bipcolor a b hea heb
  obtain ⟨p,hf,hs,_,hA,hB⟩ := Erdos184.Winding.exists_transition_loc a b hij R ha hb
  exact ⟨R,p,hf,hs,hA,hB⟩

end Erdos184
namespace EG184
open SimpleGraph Finset
open scoped Classical in
theorem pathPack_of_packedPaths {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : Erdos184.PackedPaths G) : ∃ n ≤ 12 * Fintype.card V, Nonempty (EG184.PathPack G n) := by
  classical
  refine ⟨P.k, P.size_le.trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 12)), ⟨?p⟩⟩
  refine { src := P.src, dst := P.dst, walk := P.path, simple := P.simple, nondeg := ?_,
           missing := P.missing_le, disj := P.disjoint, load := ?_ }
  · intro i h
    exact (Walk.not_nil_iff_lt_length.mpr (P.positive i)) ((P.simple i).nil_iff_eq.mpr h)
  · intro v
    rw [filter_or]
    exact (card_union_le _ _).trans ((P.endpoints v).trans (by decide : 8 ≤ 12))
end EG184
namespace EG184
open SimpleGraph
open scoped Classical

/-- In any graph, pack paths with at most twelve terminals per vertex, leaving at most `2n` edges. -/
theorem pathPack_all {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ n ≤ 12 * Fintype.card V, Nonempty (PathPack G n) :=
  (Erdos184.packedPaths_nonempty G).elim pathPack_of_packedPaths

end EG184
