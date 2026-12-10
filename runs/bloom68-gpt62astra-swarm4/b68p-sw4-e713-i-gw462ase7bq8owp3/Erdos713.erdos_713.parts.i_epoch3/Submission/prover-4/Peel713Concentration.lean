import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Scalar near-equality estimate at the square orders -/
namespace Erdos713.Peel

/-- Finite concentration with an explicit tolerance. `p` is the peak twice-edge
mass, `p² = 5 n³`. First force the active vertex count small with the *dual*
bound, and only then use the *primal* energy estimate to bound lost mass. -/
theorem concentrate {n x p s b z : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hs : p^2 = 5*n^3) (hz : 0 < z) (hz1 : z ≤ 1) (u : ℝ) (hu : u = z^2/400)
    (hedge : (1-3*u)*p ≤ 2*s+b)
    (hdual : (2*s+b)^2 ≤ (5*n-x)*((1+3*u)*n^2))
    (hprimal : s^2 ≤ x*((1+3*u)*n^2)) : x ≤ 45*u*n ∧ (1-z)*p ≤ b := by
  have hu0 : 0 < u := hu ▸ by positivity
  have hzsq : z^2 ≤ z := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1)]
  have small : 3*u ≤ z/2 := by rw [hu]; linarith
  have small' : 3*u ≤ 1 := by linarith
  have d : 5*n*(1-3*u)^2 ≤ (5*n-x)*(1+3*u) := by
    apply le_of_mul_le_mul_right ?_ (by positivity : 0 < n^2)
    calc
      5*n*(1-3*u)^2*n^2 = ((1-3*u)*p)^2 := by rw [mul_pow,hs]; ring
      _ ≤ (2*s+b)^2 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr small') hp) hedge _
      _ ≤ _ := by linarith only [hdual]
  have count : x ≤ 45*u*n := by nlinarith only [d,mul_nonneg hx hu0.le,mul_nonneg hn.le (sq_nonneg u)]
  have mass : s ≤ z*p/4 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    calc
      s^2 ≤ x*((1+3*u)*n^2) := hprimal
      _ ≤ (45*u*n)*(2*n^2) := by
        apply mul_le_mul count _ (by positivity) (by positivity)
        gcongr; linarith
      _ ≤ (z*p/4)^2 := by
        rw [hu,div_pow,mul_pow,hs]; nlinarith only [mul_nonneg (sq_nonneg z) (pow_nonneg hn.le 3)]
  refine ⟨count,?_⟩; nlinarith only [hedge,mass,mul_le_mul_of_nonneg_right small hp]

end Erdos713.Peel
