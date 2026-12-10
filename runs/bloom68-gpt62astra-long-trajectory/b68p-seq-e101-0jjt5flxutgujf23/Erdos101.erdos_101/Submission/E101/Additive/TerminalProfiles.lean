import Mathlib.Tactic

/-! Scalar identities behind the three excess columns of the parallel-bank
Jacobian. `ds` is the *formal derivative of an offset key*, not a derivation on
the specialized number field. -/

namespace E101.Terminal

/-- Restriction of the non-ordinary part of a diagonal packet profile to the
wire `x+r*y=k`, once its quadratic coefficient has been cancelled. -/
theorem diagonal_profile (τ u v c r dr ds k y : ℝ)
    (hc : c*r*(r-1) = dr*(v-r*u)) :
    (τ+u*(k-r*y)+v*y)*(ds-dr*y) + c*((k-r*y)^2-r*y^2) =
      (τ+u*k)*ds+c*k^2 + y*((v-r*u)*ds-(τ+u*k)*dr-2*c*k*r) := by
  linear_combination y^2 * hc

/-- A single choice of `c` cancels both quadratic coefficients, uniformly for
all `r≠0,1`. -/
theorem profile_cancellations (r u v : ℝ) (hr : r ≠ 0) (h1 : r ≠ 1) :
    let c := (v-r*u)/(r*(r-1))
    c*1*(1-1) = 0*(v-1*u) ∧ c*r*(r-1) = 1*(v-r*u) := by
  dsimp
  constructor
  · ring
  · field_simp [hr, sub_ne_zero.mpr h1]

/-- With `j=t+J` and `ds=di+r*dj+dr*J`, the outer-start correction to the
output vector evaluates to `dr*t*(τ+u*i+v*j)`. Omitting it breaks (2). -/
theorem profile_glue (τ u v c r dr di dj ds i j t : ℝ)
    (hds : ds=di+r*dj+dr*(j-t)) :
    (τ+u*i+v*j)*(ds-dr*j) + c*(i^2-r*j^2) + dr*t*(τ+u*i+v*j) =
      ((τ+u*i+v*j)*di+c*i^2) + r*((τ+u*i+v*j)*dj-c*j^2) := by
  rw [hds]
  ring

end E101.Terminal
