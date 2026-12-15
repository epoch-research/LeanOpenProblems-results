import Submission.Partial.QuadraticSpacing

/-!
Four-point spacing on a quadratic graph, toward the 1/5 determinant method.
The band errors are one-sided, as for `X ≤ d² k ≤ X+H`.
No specification file is imported and no axioms are added.
-/
namespace Independent208FivePointGraphCount
open Independent208FivePoint Independent208QuadraticSpacing
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- Four points of a quadratic graph lying in the reciprocal-square band
cannot have three simultaneously large successive gaps. The constants are
uniform in the coefficients of the graph. -/
theorem quadratic_graph_four_gap_bound
    (D X H a u v w A B C r₀ r₁ r₂ r₃ : ℝ)
    (hD : 0 < D) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (ha : D ≤ a) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hd : a+u+v+w ≤ 2*D)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁ ∧ r₁ ≤ H)
    (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃ ∧ r₃ ≤ H)
    (h₀ : a^2*(A+B*a+C*a^2)=X+r₀)
    (h₁ : (a+u)^2*(A+B*(a+u)+C*(a+u)^2)=X+r₁)
    (h₂ : (a+u+v)^2*(A+B*(a+u+v)+C*(a+u+v)^2)=X+r₂)
    (h₃ : (a+u+v+w)^2*(A+B*(a+u+v+w)+C*(a+u+v+w)^2)=X+r₃) :
    X*u*v*w ≤ 32*H*D^3 := by
  let b := a+u
  let c := a+u+v
  let d := a+u+v+w
  let T₀ := v*(v+w)*w
  let T₁ := (u+v)*(u+v+w)*w
  let T₂ := u*(u+v+w)*(v+w)
  let T₃ := u*(u+v)*v
  let V := u*(u+v)*v*(u+v+w)*(v+w)*w
  let S := u*v*w
  have hb : D ≤ b ∧ b ≤ 2*D := by dsimp [b]; constructor <;> linarith
  have hc : D ≤ c ∧ c ≤ 2*D := by dsimp [c]; constructor <;> linarith
  have hd' : D ≤ d ∧ d ≤ 2*D := by dsimp [d]; constructor <;> linarith
  have ha' : D ≤ a ∧ a ≤ 2*D := by constructor <;> linarith
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hT₁ : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hT₂ : 0 ≤ T₂ := by dsimp [T₂]; positivity
  have hT₃ : 0 ≤ T₃ := by dsimp [T₃]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hroot3 (x y z : ℝ) (hx : D ≤ x ∧ x ≤ 2*D)
      (hy : D ≤ y ∧ y ≤ 2*D) (hz : D ≤ z ∧ z ≤ 2*D) :
      x^2*y^2*z^2 ≤ 64*D^6 := by
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hz0 : 0 ≤ z := by linarith [hz.1]
    calc
      _ ≤ (2*D)^2*(2*D)^2*(2*D)^2 := by gcongr <;> linarith [hx.2, hy.2, hz.2]
      _ = 64*D^6 := by ring
  have ha0 : 0 < a := lt_of_lt_of_le hD ha
  have hb0 : 0 < b := lt_of_lt_of_le hD hb.1
  have hc0 : 0 < c := lt_of_lt_of_le hD hc.1
  have hd0 : 0 < d := lt_of_lt_of_le hD hd'.1
  have habc : D^3 ≤ a*b*c := by
    calc
      D^3 = D*D*D := by ring
      _ ≤ a*b*c := by gcongr <;> first | positivity | linarith [ha'.1, hb.1, hc.1]
  have habd : D^3 ≤ a*b*d := by
    calc
      D^3 = D*D*D := by ring
      _ ≤ a*b*d := by gcongr <;> first | positivity | linarith [ha'.1, hb.1, hd'.1]
  have hacd : D^3 ≤ a*c*d := by
    calc
      D^3 = D*D*D := by ring
      _ ≤ a*c*d := by gcongr <;> first | positivity | linarith [ha'.1, hc.1, hd'.1]
  have hbcd : D^3 ≤ b*c*d := by
    calc
      D^3 = D*D*D := by ring
      _ ≤ b*c*d := by gcongr <;> first | positivity | linarith [hb.1, hc.1, hd'.1]
  have hsym : 4*D^3 ≤ sym3 a b c d := by
    dsimp [sym3]
    linarith only [habc, habd, hacd, hbcd]
  have heq := quadratic_graph_error_identity a u v w X A B C r₀ r₁ r₂ r₃ h₀ h₁ h₂ h₃
  change X*V*sym3 a b c d + T₀*r₀*b^2*c^2*d^2 + T₂*r₂*a^2*b^2*d^2 =
      T₁*r₁*a^2*c^2*d^2 + T₃*r₃*a^2*b^2*c^2 at heq
  have he0 : 0 ≤ T₀*r₀*b^2*c^2*d^2 := by positivity
  have he2 : 0 ≤ T₂*r₂*a^2*b^2*d^2 := by positivity
  have he1 : T₁*r₁*a^2*c^2*d^2 ≤ T₁*H*(64*D^6) := by
    calc
      _ = T₁*r₁*(a^2*c^2*d^2) := by ring
      _ ≤ T₁*H*(64*D^6) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hr₁.2 hT₁)
          (hroot3 a c d ha' hc hd') (by positivity) (by positivity)
  have he3 : T₃*r₃*a^2*b^2*c^2 ≤ T₃*H*(64*D^6) := by
    calc
      _ = T₃*r₃*(a^2*b^2*c^2) := by ring
      _ ≤ T₃*H*(64*D^6) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hr₃.2 hT₃)
          (hroot3 a b c ha' hb hc) (by positivity) (by positivity)
  have hcurv : X*V*sym3 a b c d ≤ 64*H*D^6*(T₁+T₃) := by
    nlinarith only [heq, he0, he2, he1, he3]
  have hs1 : T₁*S ≤ V := by
    dsimp [S]
    calc
      T₁*(u*v*w) ≤ T₁*(u*v*(v+w)) := by gcongr; linarith
      _ = V := by dsimp [T₁, V]; ring
  have hs3 : T₃*S ≤ V := by
    dsimp [S]
    calc
      T₃*(u*v*w) ≤ T₃*((u+v+w)*(v+w)*w) := by gcongr <;> linarith
      _ = V := by dsimp [T₃, V]; ring
  have hs : (T₁+T₃)*S ≤ 2*V := by nlinarith only [hs1, hs3]
  have hbig : (4*X*S)*D^3*V ≤ (128*H*D^3)*D^3*V := by
    calc
      _ = X*V*(4*D^3)*S := by ring
      _ ≤ X*V*sym3 a b c d*S := by gcongr
      _ ≤ (64*H*D^6*(T₁+T₃))*S := by gcongr
      _ = (64*H*D^6)*((T₁+T₃)*S) := by ring
      _ ≤ (64*H*D^6)*(2*V) := by gcongr
      _ = (128*H*D^3)*D^3*V := by ring
  have hcancel := le_of_mul_le_mul_right hbig hV
  have hcancel' := le_of_mul_le_mul_right hcancel (pow_pos hD 3)
  dsimp [S] at hcancel'
  nlinarith only [hcancel']

end Independent208FivePointGraphCount
