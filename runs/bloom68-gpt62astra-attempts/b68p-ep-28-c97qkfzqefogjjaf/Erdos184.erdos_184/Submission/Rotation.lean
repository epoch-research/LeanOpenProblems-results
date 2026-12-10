import Submission.Basic
import Submission.RotationBounds
import Submission.RotationCycle

/-! # Pósa rotations of a longest path

All attainable ends lie on a single cycle. Their closed neighborhood is
covered by the ends and their predecessors and successors on the original path.
-/

namespace EG

variable {V : Type*} [DecidableEq V]

/-- The rotation observation for a finite simple graph of minimum degree two. -/
theorem rotation (U : Finset V) (E : ES V) (hne : U.Nonempty) (hG : Good U E)
    (hm : ∀ v ∈ U, 2 ≤ (nb U E v).card) :
    ∃ (A : Finset V) (w : List V), A.Nonempty ∧ A ⊆ w.toFinset ∧ w.Nodup ∧ 3 ≤ w.length ∧
      (ring w).toFinset ⊆ E ∧ (A ∪ A.biUnion (nb U E)).card ≤ 3*A.card := by
  obtain ⟨p, v, hp⟩ := Rotation.exists_longest (E := E) hne
  obtain ⟨w, hAw, hn, hl, hr⟩ := Rotation.attainable_cycle hp hG hm
  exact ⟨Rotation.ends E p v, w, ⟨v, Rotation.Reach.base.end_mem⟩, hAw, hn, hl, hr,
    Rotation.neighborhood_bound hp hG⟩

end EG
