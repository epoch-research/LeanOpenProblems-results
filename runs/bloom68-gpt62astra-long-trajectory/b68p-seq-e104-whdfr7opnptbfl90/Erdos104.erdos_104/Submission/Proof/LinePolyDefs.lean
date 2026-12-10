import Submission.Proof.LineBase

/-! # Bidegrees for scalar composition certificates -/
namespace Audit104.LineSweep

abbrev Bi := Polynomial (Polynomial ℂ)

def BoxDeg (d : ℕ) (F : Bi) : Prop := F.natDegree ≤ d ∧ ∀ i, (F.coeff i).natDegree ≤ d

noncomputable def value (F : Bi) (x y : ℂ) : ℂ := (F.map (Polynomial.evalRingHom x)).eval y

end Audit104.LineSweep
