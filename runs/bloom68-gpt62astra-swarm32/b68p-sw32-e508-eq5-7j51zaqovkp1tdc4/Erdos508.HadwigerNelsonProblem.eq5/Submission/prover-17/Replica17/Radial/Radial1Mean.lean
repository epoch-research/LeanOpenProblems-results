import Submission.Replica17.Radial.Smooth30

/-! # A scalar mean with linear cancellation for singular vectors -/

namespace AffineInt12.CovExt

/-- Forget dilation covariance. The bounds in `AffineInt12.Local` and `Radial1.Small`
are definitionally equal, so no change of scalar functional is needed. -/
def toMean (e : CovExt) : Radial1.Mean where
  app := e.toFun
  add := e.add
  smul := e.smul
  pos := e.pos
  trans := e.trans
  regular := e.regular

@[simp] theorem toMean_app (e : CovExt) : e.toMean.app = e.toFun := rfl

/-- Every covariant extension has the cancellation property, in any Hilbert-space universe. -/
theorem linearCancellation.{u} (e : CovExt) : Radial1.LinearCancellation.{u} e.toMean := by
  intro H _ _ _ ρ v w hv a b ha φ hc hs
  exact Smooth30.affine_zero e ρ v w hv hc hs ha b

end AffineInt12.CovExt

namespace Radial1

/-- A translation-invariant extension of the integral which kills affine coefficients of
singular vectors against continuous compactly supported weights. -/
theorem exists_linearMean.{u} : ∃ (L : Mean), LinearCancellation.{u} L := by
  obtain ⟨e⟩ := AffineInt12.exists_covExt
  exact ⟨e.toMean, e.linearCancellation⟩

end Radial1
