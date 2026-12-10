import FormalConjecturesUtil

/-! # Homogenization identity for the paired unit symbols -/

namespace E97
noncomputable section
open Polynomial

/-- Four real parts of unit complex symbols give a closed product in the cubic
quotient if their shifted linear factors multiply to the prescribed quartic. -/
theorem quartic_homogenize (a b D : ℂ) (x : Fin 4 → ℂ)
    (hq : ((X+C a)*(X+C b))^2 - C D *
        ((4*((X+C a)*(X+C b))+1)^2-16*((X+C a)*(X+C b))*X^2) =
          ∏ j : Fin 4, (X + C (x j))) :
    (X^3+C (2*(a+b))*X^2+C (2+4*a*b)*X+C (2*(a+b))) ∣
      (∏ j : Fin 4, ((1:ℂ[X])+C (2*x j)*X+X^2)) - 1 := by
  let P : ℂ[X] := (1+C (2*a)*X+X^2)*(1+C (2*b)*X+X^2)
  refine ⟨X*(P+1-C (16*D)*(P-X^4)), ?_⟩
  have htP : (X^3+C (2*(a+b))*X^2+C (2+4*a*b)*X+C (2*(a+b)))*X = P-1 := by
    simp only [P, map_add, map_mul, map_ofNat]; ring
  rw [← mul_assoc, htP]
  apply Polynomial.funext; intro t
  simp only [Polynomial.eval_prod, eval_one, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub]
  by_cases ht : t=0
  · subst t; simp [P]
  let y : ℂ := (t^2+1)/(2*t)
  let g : ℂ := (y+a)*(y+b)
  have hh := congrArg (Polynomial.eval y) hq
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_ofNat, eval_one,
    Polynomial.eval_prod] at hh
  change g^2-D*((4*g+1)^2-16*g*y^2) = ∏ j : Fin 4, (y+x j) at hh
  have ey : 2*t*y=t^2+1 := by dsimp [y]; field_simp
  have pair (q:ℂ) : 1+2*q*t+t^2=(2*t)*(y+q) := by linear_combination -ey
  have hp : 4*t^2*g = eval t P := by
    simp only [P, eval_one, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    rw [pair, pair]; dsimp [g]; ring
  simp_rw [pair]; rw [Finset.prod_mul_distrib]; rw [← hh]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Clear the rational change of variable using only its two defining relations.
  rw [← hp]
  linear_combination (64*D*t^2*g)*(2*t*y+t^2+1)*ey

/-- Product of paired symbols, in the usual order of four symbols followed by
four conjugates. The hypotheses on the pair can also be established by
`Complex.add_conj` and `Complex.mul_conj`. -/
theorem quad_product_eight (u : Fin 8 → ℂ) (x : Fin 4 → ℂ)
    (ha : ∀ i : Fin 4, u (i.castAdd 4) + u (Fin.natAdd 4 i) = 2*x i)
    (hm : ∀ i : Fin 4, u (i.castAdd 4) * u (Fin.natAdd 4 i) = 1) :
    (∏ j : Fin 8, (1 + C (u j)*X)) =
      ∏ i : Fin 4, ((1:ℂ[X])+C (2*x i)*X+X^2) := by
  rw [Fin.prod_univ_add (a:=4) (b:=4), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = 1 + C (u (i.castAdd 4)+u (Fin.natAdd 4 i))*X +
        C (u (i.castAdd 4)*u (Fin.natAdd 4 i))*X^2 := by
          simp only [map_add,map_mul]; ring
    _ = _ := by rw [ha, hm]; simp

end
end E97
