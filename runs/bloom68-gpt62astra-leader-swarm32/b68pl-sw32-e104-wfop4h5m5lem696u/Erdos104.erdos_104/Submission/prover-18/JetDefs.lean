import FormalConjecturesUtil

/-! # Shared definitions for the jet, curve and sheet interfaces -/

open Polynomial
open scoped Polynomial.Bivariate

namespace Erdos104.JetInterpolation
noncomputable section
variable {F : Type*} [Field F]

/-- Sum of the multiplicities in an effective divisor. -/
noncomputable def mass (V : Type*) : (V →₀ ℕ) →+ ℕ :=
  Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℕ)

/-- The inner-variable partial derivative evaluated at a point. -/
def dxEval (Q : F[X][Y]) (x y : F) : F := (Q.eval (C y)).derivative.eval x

/-- The derivative of the ordinate with respect to the abscissa, after scaling
ordinary jet ordinates by the local Euler multiplier `lam`. -/
def slope (Q : F[X][Y]) (lam x y : F) : F :=
  -lam * dxEval Q x y / Q.derivative.evalEval x y

/-- Resolved root of an implicit equation (projection to the inner-coordinate
axis is unramified at this root on the curve over `F`). -/
def Simple (Q : F[X][Y]) (x y : F) : Prop := Q.evalEval x y = 0 ∧ Q.derivative.evalEval x y ≠ 0

end
end Erdos104.JetInterpolation
