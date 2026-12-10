import Submission.Geometry.NormalizeArc
import Submission.Geometry.NormalizeScores
import Submission.Geometry.Shadow

/-! # Normalization of a five-cover

Enlarge each open to a maximal independent mask and then take open
factor-two clearance winners. At a triple of the scored cover, the maximal
masks give a rim witness of each color. Hence a single closed color cannot
account for the small two-sided arcs left by a regular antipodal pair.
-/

namespace Erdos508.Geometry

/-- Scoring a small cover of maximal open masks enforces the opposite rule. -/
theorem Cover.scoreCover_opposite (M : Cover) (hm : M.MaximalOpens) (hs : M.Small) :
    M.scoreCover.Opposite :=
  M.scoreCover.opposite_of_rim_neighbors M M.scoreCover_F_subset (fun _ => hm.scoreTriple_rim hs)

/-- Normalize under the regular-trace size bound for arbitrary covers. -/
theorem Cover.exists_opposite_of_small (C : Cover) (small : ∀ M : Cover, M.Small) :
    ∃ D : Cover, D.Opposite := by
  obtain ⟨M, _, hm⟩ := C.exists_maximal_enlargement
  exact ⟨M.scoreCover, M.scoreCover_opposite hm (small M)⟩

/-- Pair-rim local finiteness implies the size bound, so also suffices for normalization. -/
theorem Cover.exists_opposite_of_pairFinite (C : Cover) (pairFin : ∀ M : Cover, M.PairFinite) :
    ∃ D : Cover, D.Opposite :=
  C.exists_opposite_of_small fun M => M.small_of_pairFinite (pairFin M)

end Erdos508.Geometry
