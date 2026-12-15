import Mathlib

/-!
A partial result for Erdős 324: an infinite one-parameter family of quintic
polynomials has an explicit strict-pair collision. This does not settle the
conjecture for all integer polynomials.
-/

open Polynomial

namespace QuinticObstruction

/-- Scaling the equality `2^5 + 17^5 - 13^5 - 16^5 = 20` gives a
    collision for every polynomial `X^5 + 2t^4 X`. -/
theorem scaled_collision (t : ℤ) :
    (2*t)^5 + 2*t^4*(2*t) + ((17*t)^5 + 2*t^4*(17*t)) =
      (13*t)^5 + 2*t^4*(13*t) + ((16*t)^5 + 2*t^4*(16*t)) := by
  ring

/-- Every positive member of the family fails the strict-pair condition. -/
theorem quintic_plus_twice_fourth_not_injon (t : ℕ) (ht : 0 < t) :
    ¬ {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) =>
        (X^5 + C (2*(t:ℤ)^4) * X : ℤ[X]).eval (a:ℤ) +
        (X^5 + C (2*(t:ℤ)^4) * X : ℤ[X]).eval (b:ℤ)) := by
  intro hinj
  have hleft : 2*t < 17*t := by nlinarith
  have hright : 13*t < 16*t := by nlinarith
  have heq :
      (X^5 + C (2*(t:ℤ)^4) * X : ℤ[X]).eval ((2*t : ℕ):ℤ) +
      (X^5 + C (2*(t:ℤ)^4) * X : ℤ[X]).eval ((17*t : ℕ):ℤ) =
      (X^5 + C (2*(t:ℤ)^4) * X : ℤ[X]).eval ((13*t : ℕ):ℤ) +
      (X^5 + C (2*(t:ℤ)^4) * X : ℤ[X]).eval ((16*t : ℕ):ℤ) := by
    simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C, Nat.cast_mul, Nat.cast_ofNat]
    exact scaled_collision (t:ℤ)
  have hp : (2*t,17*t) = (13*t,16*t) := hinj hleft hright heq
  have he := congrArg Prod.fst hp
  nlinarith

end QuinticObstruction
