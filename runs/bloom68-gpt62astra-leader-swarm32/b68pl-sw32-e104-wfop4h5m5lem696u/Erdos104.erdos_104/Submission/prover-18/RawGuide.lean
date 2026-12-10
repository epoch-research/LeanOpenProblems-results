import Submission.RawQuota
import Submission.JetTCInterface

/-! # Quantified field-side output of the uniform raw contact estimate -/

namespace Erdos104.CurveDiagram
open TauCeti JetInterpolation.TC ScalarContact

/-- The shape of the global interpolation quota at variable complexity `X`, with
fixed precision, capacity and relative-width factor. All finite place test sets
are allowed in the given field. The coefficient is uniform in field, X and H. -/
def RawGuide (q K A : ℕ) : Prop :=
  ∀{F I : Type} [Field F] [Algebra ℂ F] [Fintype I] (hF : IsFunctionField ℂ F) {X H : ℕ},
    0<H → (∀ tests : Finset (Place ℂ F), Nonempty (JetField hF tests X H)) →
    A*(X+1)^2 ≤ Fintype.card I → Quota hF I q H K

end Erdos104.CurveDiagram
