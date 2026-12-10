import Submission.BoundedPathLists
import Submission.RichAdapters

/-! Convert bounded-endpoint path lists into the fragments used by rich routing. -/

namespace EG.Rich

variable {V : Type*}

/-- A supported loopless edge set has a fragment decomposition with at most two ends per vertex. -/
theorem fragsOn_of_on {U : Finset V} {D : Finset (Sym2 V)} [DecidableEq V]
    (h : On U D) : Nonempty (FragsOn U D) := by
  obtain ⟨P, hP, he, hlen, hend⟩ := exists_boundedPathLists h
  exact fragsOfLists P hP he hlen fun v ↦ list_count_le_of_multiset_count_le (hend v)

end EG.Rich
