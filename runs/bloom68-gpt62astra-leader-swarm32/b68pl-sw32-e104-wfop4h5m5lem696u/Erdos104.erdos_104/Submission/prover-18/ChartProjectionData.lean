import FormalConjecturesUtil

/-! # Ordinary real planes for the lifted sign-cube

The first coordinate of each chart is the actual squared site, not a linear
combination depending on the plane. This keeps the old-coordinate tests in the
finite secant obstruction unchanged when the chart varies from row to row.
-/

noncomputable section
open Polynomial
namespace Erdos104.ChartProjection

/-- Third coordinate of the lift from the complex plane to real three-space. -/
def height (z : ℂ) : ℝ := (Complex.normSq z)^2 - 2 * Complex.normSq z

/-- The two compatible choices of second coordinate. -/
def ordinate (kind : Bool) (z : ℂ) : ℂ := if kind then (height z : ℂ) else (star z)^2

def Plane (r : ℝ) (s : ℂ) (d : ℝ) (z : ℂ) : Prop := r*height z + 2*(s*z^2).re + d = 0

/-- Ordered as `1, z, bar(z), z bar(z)` in the ordinary double-hit law. -/
def form (c : Fin 4 → ℂ) (z : ℂ) := c 0 + c 1 * z + c 2 * star z + c 3 * z * star z

def Covered (r : ℝ) (s : ℂ) (d : ℝ) : Prop :=
  ∃ c c' : Fin 4 → ℂ, c≠0 ∧ c'≠0 ∧ ∀ z, Plane r s d z → form c z=0 ∨ form c' z=0

/-- One chart and one quartic work on the entire plane, independently of marks
or frame labels. The bounds and nonzero entry use the triangle convention. -/
def Regular (r : ℝ) (s : ℂ) (d : ℝ) : Prop := ∃ p : ℂ[X][X], ∃ kind : Bool,
  Irreducible p ∧ 2 ≤ p.natDegree ∧ (p.natDegree≤4 ∧ ∀ j≤4, (p.coeff j).natDegree≤4-j) ∧
  (∃ j≤4, (p.coeff j).coeff (4-j)≠0) ∧
  ∀ z, Plane r s d z → p.eval₂ (aeval (z^2)).toRingHom (ordinate kind z)=0

end Erdos104.ChartProjection
