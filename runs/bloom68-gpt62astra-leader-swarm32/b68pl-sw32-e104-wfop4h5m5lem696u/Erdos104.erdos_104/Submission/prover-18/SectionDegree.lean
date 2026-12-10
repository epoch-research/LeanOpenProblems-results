import FormalConjecturesUtil

/-! # Polynomial charts for plane sections of the lifted surface

The inner polynomial variable is `x`. The outer one is `y` in `slope` and `T` in
`vertical`. Both charts are obtained by clearing the plane equation without division.
-/

noncomputable section

open Polynomial

namespace Erdos104.SectionDegree

variable {K : Type*} [Field K]

/-- The `(x,y)` chart for the plane `r T + s x + u y + d = 0`. -/
def slope (r s u d : K) : K[X][X] :=
  (C (C r * X + C u) * X + C (C s * X + C d)) ^ 2 - C (4 * C (r ^ 2) * X) * X

/-- The `(x,T)` chart for the vertical plane `s x + u y + d = 0`. -/
def vertical (s u d : K) : K[X][X] :=
  (C (C s * X ^ 2 + C d * X) + C (C u) * X) ^ 2 + C (4 * C u * X * (C s * X + C d))

lemma slope_evalEval (r s u d x y : K) :
    (slope r s u d).evalEval x y = ((r * x + u) * y + (s * x + d)) ^ 2 - 4 * r ^ 2 * x * y := by
  simp [slope, evalEval_C]

lemma vertical_evalEval (s u d x T : K) :
    (vertical s u d).evalEval x T = (s * x ^ 2 + d * x + u * T) ^ 2 + 4 * u * x * (s * x + d) := by
  simp [vertical, evalEval_C]

/-- On `y = m x + t`, the quartic coefficient of the slope chart is `(r m)²`. -/
lemma slope_line_degree (r s u d m t : K) (hrm : r * m ≠ 0) :
    ((slope r s u d).eval (C m * X + C t)).natDegree = 4 := by
  simp only [slope, eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X]
  compute_degree <;> first | exact pow_ne_zero 2 hrm | decide

/-- On `T = m x + t`, the quartic coefficient of the vertical chart is `s²`. -/
lemma vertical_line_degree (s u d m t : K) (hs : s ≠ 0) :
    ((vertical s u d).eval (C m * X + C t)).natDegree = 4 := by
  simp only [vertical, eval_pow, eval_add, eval_mul, eval_C, eval_X]
  compute_degree <;> first | exact pow_ne_zero 2 hs | decide

/-- The lift `(x,y,T) = (z²,w²,z²w²−2zw)` lies on `(xy−T)² = 4xy`. -/
lemma lift_relation (z w : K) :
    (z ^ 2 * w ^ 2 - (z ^ 2 * w ^ 2 - 2 * z * w)) ^ 2 = 4 * z ^ 2 * w ^ 2 := by
  ring

/-- A point on the surface and the plane satisfies the `(x,y)` chart equation. -/
lemma slope_zero_of_plane {r s u d x y T : K} (hrel : (x * y - T) ^ 2 = 4 * x * y)
    (hplane : r * T + s * x + u * y + d = 0) : (slope r s u d).evalEval x y = 0 := by
  have h : (r * x + u) * y + (s * x + d) = r * (x * y - T) := by
    linear_combination hplane
  rw [slope_evalEval, h, mul_pow, hrel]
  ring

/-- A point on a vertical section satisfies its `(x,T)` chart equation, even if `u = 0`. -/
lemma vertical_zero_of_plane {s u d x y T : K} (hrel : (x * y - T) ^ 2 = 4 * x * y)
    (hplane : s * x + u * y + d = 0) : (vertical s u d).evalEval x T = 0 := by
  have h : s * x ^ 2 + d * x + u * T = -u * (x * y - T) := by
    linear_combination x * hplane
  have hl : s * x + d = -(u * y) := by linear_combination hplane
  rw [vertical_evalEval, h, hl, mul_pow, hrel]
  ring

end Erdos104.SectionDegree
