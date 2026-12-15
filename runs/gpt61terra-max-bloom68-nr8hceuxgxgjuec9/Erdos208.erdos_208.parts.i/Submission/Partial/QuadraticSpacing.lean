import Submission.Partial.FivePoint

/-! A four-point spacing estimate for witnesses on a quadratic graph.
This estimate is weaker than the full graph-counting lemma needed for 1/5. -/
namespace Independent208QuadraticSpacing
open Independent208FivePoint
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Cleared four-point divided-difference identity for a quadratic graph.
The four offsets can have either sign and the coefficient ring is arbitrary. -/
theorem quadratic_graph_error_identity {R : Type*} [CommRing R]
    (a u v w X A B C r₀ r₁ r₂ r₃ : R)
    (h₀ : a^2*(A+B*a+C*a^2)=X+r₀)
    (h₁ : (a+u)^2*(A+B*(a+u)+C*(a+u)^2)=X+r₁)
    (h₂ : (a+u+v)^2*(A+B*(a+u+v)+C*(a+u+v)^2)=X+r₂)
    (h₃ : (a+u+v+w)^2*(A+B*(a+u+v+w)+C*(a+u+v+w)^2)=X+r₃) :
    let b := a+u
    let c := a+u+v
    let d := a+u+v+w
    let T₀ := v*(v+w)*w
    let T₁ := (u+v)*(u+v+w)*w
    let T₂ := u*(u+v+w)*(v+w)
    let T₃ := u*(u+v)*v
    let V := u*(u+v)*v*(u+v+w)*(v+w)*w
    X*V*sym3 a b c d + T₀*r₀*b^2*c^2*d^2 + T₂*r₂*a^2*b^2*d^2 =
      T₁*r₁*a^2*c^2*d^2 + T₃*r₃*a^2*b^2*c^2 := by
  dsimp only
  let b := a+u
  let c := a+u+v
  let d := a+u+v+w
  let T₀ := v*(v+w)*w
  let T₁ := (u+v)*(u+v+w)*w
  let T₂ := u*(u+v+w)*(v+w)
  let T₃ := u*(u+v)*v
  let V := u*(u+v)*v*(u+v+w)*(v+w)*w
  let Q (x : R) := A+B*x+C*x^2
  have hcol : -T₀*Q a + T₁*Q b - T₂*Q c + T₃*Q d = 0 := by
    dsimp [T₀,T₁,T₂,T₃,b,c,d,Q]
    ring
  have hrecip : -T₀*b^2*c^2*d^2 + T₁*a^2*c^2*d^2 -
      T₂*a^2*b^2*d^2 + T₃*a^2*b^2*c^2 = -V*sym3 a b c d := by
    dsimp [T₀,T₁,T₂,T₃,V,b,c,d,sym3]
    ring
  have hexp : (a^2*b^2*c^2*d^2)*(-T₀*Q a + T₁*Q b - T₂*Q c + T₃*Q d) =
      -T₀*(a^2*Q a)*b^2*c^2*d^2 + T₁*(b^2*Q b)*a^2*c^2*d^2 -
      T₂*(c^2*Q c)*a^2*b^2*d^2 + T₃*(d^2*Q d)*a^2*b^2*c^2 := by ring
  change a^2*Q a=X+r₀ at h₀
  change b^2*Q b=X+r₁ at h₁
  change c^2*Q c=X+r₂ at h₂
  change d^2*Q d=X+r₃ at h₃
  rw [hcol, mul_zero, h₀, h₁, h₂, h₃] at hexp
  change X*V*sym3 a b c d + T₀*r₀*b^2*c^2*d^2 + T₂*r₂*a^2*b^2*d^2 =
      T₁*r₁*a^2*c^2*d^2 + T₃*r₃*a^2*b^2*c^2
  linear_combination hexp + X*hrecip


end Independent208QuadraticSpacing
