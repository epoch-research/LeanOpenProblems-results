import Submission.HNSix.Lens
import Submission.HNSix.RawMesh

namespace HNSix.Degree

/-- A mod-2 cycle whose every odd edge is in P. P will be a symmetric strong-pair relation. -/
def Fills (P : H → H → Prop) : Prop :=
  ∀ d : H → H → Bit, (∀ i j, d i j = d j i) → (∀ i, d i i = 0) →
    (∀ i, ∑ j, d i j = 0) → (∀ i j, d i j ≠ 0 → P i j) →
    ∃ C : Lens.Chain, (∀ t ∈ C, t.card = 3 ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → P i j) ∧
      ∀ i j, Lens.coeff C i j = d i j

end HNSix.Degree
