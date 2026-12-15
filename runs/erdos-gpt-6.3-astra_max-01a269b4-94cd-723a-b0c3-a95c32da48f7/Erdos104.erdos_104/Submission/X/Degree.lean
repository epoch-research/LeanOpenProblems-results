import Submission.X.Hyperbola

noncomputable section
namespace Erdos104.Flex.Pole
open Polynomial

lemma func_poly (a v E A B : ℝ) : U.Poly (func a v E A B) := by
  let u := C (para A) + C B * X * C (2:ℝ)⁻¹
  let d := 1 - u^2
  let y := X * (1 + C A * (u + C (para A)) * C (2:ℝ)⁻¹)
  let b := C E * y * d^2 + C (3/4) * (C E * y)^2 * d + C (3/4) * (C E * y)^3 - C v * d^3
  let P := C a * (C 2 * u) * d^6 + b * d^4 -
    (1 + u^2) * ((C a * d^3)^2 + b^2) * C (2:ℝ)⁻¹
  refine ⟨P, le_trans (b := 14) ?_ (by decide), ?_⟩
  · dsimp only [P, b, y, d, u]
    compute_degree!
  intro x
  simp only [func, numer, lden, num, cubic, factor, tau, P, b, y, d, u, eval_add, eval_mul,
    eval_sub, eval_pow, eval_C, eval_X, eval_one, div_eq_mul_inv]

end Erdos104.Flex.Pole
