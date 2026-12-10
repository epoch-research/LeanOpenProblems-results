import Submission.VW.ScaleDefs

/-! Ordinary positive-step progressions in a half-open interval starting at zero. -/
namespace VW

def Colorable (k N : ℕ) : Prop :=
  ∃ f : ℕ → Bool, ∀ v ∈ params k N, ∀ z : Bool, ∃ t : Fin k, f (v.1+t.val*v.2) ≠ z

end VW
