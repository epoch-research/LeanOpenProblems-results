import Submission.ShiftedException
import Submission.ShiftedSamples

/-! The shifted sample shear has the generators required by the exceptional chart. -/

namespace Erdos1083.ShiftedException

theorem isShear_samples {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}
    (U : Matrix (Fin d) (Fin d) E) (c : Fin d → k) :
    IsShear U (algebraMap k E ∘ c) (ShiftedSamples.shear U c) :=
  ⟨ShiftedSamples.shear_visible U c, ShiftedSamples.shear_hidden U c⟩

end Erdos1083.ShiftedException
