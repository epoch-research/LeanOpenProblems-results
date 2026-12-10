import Submission.E773.GridStrips1
import Submission.E773.GridRotation1

/-! # Finite common-lattice model for a lifted pair of square phases. -/

namespace E773.Grid1

noncomputable section
open scoped ComplexConjugate

/-- Anisotropic and linear parameters at the real place. -/
structure Smooth where
  quad : ℝ
  linX : ℝ
  linY : ℝ

/-- Radial integer phase, finite-modulus parameters, and real residual parameters of a pair atom. -/
structure Lift where
  rad : AddCircle (1 : ℝ)
  den : ℕ
  quad : AddCircle (1 : ℝ)
  linX : AddCircle (1 : ℝ)
  linY : AddCircle (1 : ℝ)
  sm : Smooth

def evalSm (v : Smooth) (z : ℝ × ℝ) : ℝ := v.quad*z.1^2 + v.linX*z.1 + v.linY*z.2

def rotGate (N : ℕ) (b z : ℤ × ℤ) : Prop :=
  bandWindow (rotA b) (-(rotB b)) (gNorm b) N z ∧
    bandWindow (rotB b) (rotA b) (gNorm b) N z

def char1 (t : AddCircle (1 : ℝ)) : ℂ := AddCircle.toCircle_addChar t

def modelPhase (p : Lift) (b z : ℤ × ℤ) : AddCircle (1 : ℝ) :=
  (gNorm z) • p.rad + rotRatPhase p.quad p.linX p.linY (rotResidue b p.den z) +
    (evalSm p.sm (realRot b (gToReal z)) : ℝ)

/-- An atom of the common Gram model, with zero on bad indices for this atom's own denominator. -/
def model (N : ℕ) (p : Lift) (b z : ℤ × ℤ) : ℂ := by
  classical
  exact if IsCoprime (gNorm b) (p.den : ℤ) ∧ rotGate N b z then char1 (modelPhase p b z) else 0

/-- The original pair atom on the integer root pair plane, in the decomposition of the lift. -/
def physicalPhase (p : Lift) (v : ℤ × ℤ) : AddCircle (1:ℝ) :=
  gNorm v • p.rad + rotRatPhase p.quad p.linX p.linY v + (evalSm p.sm (gToReal v) : ℝ)

def physical (N : ℕ) (p : Lift) (v : ℤ × ℤ) : ℂ := by
  classical
  exact if (0<v.1 ∧ v.1≤(N:ℤ)) ∧ (0<v.2 ∧ v.2≤(N:ℤ)) then char1 (physicalPhase p v) else 0

def rationalOk (p : Lift) : Prop :=
  (p.den:ℤ) • p.quad = 0 ∧ (p.den:ℤ) • p.linX = 0 ∧ (p.den:ℤ) • p.linY = 0

def smoothOk (N : ℕ) (A : ℝ) (p : Smooth) : Prop :=
  |p.quad| ≤ A/(N:ℝ)^2 ∧ |p.linX| ≤ A/N ∧ |p.linY| ≤ A/N

end
end E773.Grid1
