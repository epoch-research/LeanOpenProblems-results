import Submission.Proof.Work.PolarClaims5
import Submission.Proof.Work.CanonicalCut

/-! # The real canonical carriers for the polar incidence claims -/

namespace Erdos1083.PolarClaims5

/-- Specialize the induction interface to the actual null flats and spanning quadric sections. -/
def RealCanon : CanonicalSystem :=
  fun {E} _ _ _ ↦ @QuadricCore.Carrier ℝ E _ _ _

end Erdos1083.PolarClaims5
