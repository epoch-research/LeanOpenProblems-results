import FormalConjecturesUtil

open Complex Polynomial
open scoped BigOperators ComplexConjugate Polynomial

namespace Erdos97Palette
noncomputable section
/-- Rational parametrization of the unit circle near `1`. -/
def cay (t : ℝ) : ℂ := (1 + I * (t : ℂ)) / (1 - I * (t : ℂ))

theorem cay_dem_ne (t : ℝ) : (1 - I * (t : ℂ)) ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh

theorem cay_num_ne (t : ℝ) : (1 + I * (t : ℂ)) ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh

theorem cay_ne (t : ℝ) : cay t ≠ 0 := div_ne_zero (cay_num_ne t) (cay_dem_ne t)

@[simp] theorem cay_zero : cay 0 = 1 := by simp [cay]

theorem cay_norm (t : ℝ) : ‖cay t‖ = 1 := by
  rw [cay, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (cay_dem_ne t)), ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]

@[fun_prop] theorem continuous_cay : Continuous cay := by
  unfold cay
  exact (by fun_prop : Continuous (fun t : ℝ ↦ (1 : ℂ) + I * t)).div (by fun_prop) cay_dem_ne

theorem cay_inj : Function.Injective cay := by
  intro x y he
  have e := (div_eq_div_iff (cay_dem_ne x) (cay_dem_ne y)).mp he
  have h : (x : ℂ) * I = (y : ℂ) * I := by linear_combination e / 2
  exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero h)

/-- Paired factor identity, using only real arithmetic before taking products. -/
theorem cay_pair (t v : ℝ) :
    (cay t - cay v) * (cay t - cay (-v)) =
      (-(4 : ℂ) * (↑(t ^ 2 - v ^ 2) : ℂ) / ((1 + (t:ℂ)^2)*(1 + (v:ℂ)^2))) * cay t := by
  have ht : (1 : ℂ) + (t : ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + t^2 ≠ 0)
  have hv : (1 : ℂ) + (v : ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + v^2 ≠ 0)
  have hv' := cay_dem_ne (-v)
  simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add] at hv'
  unfold cay
  push_cast
  simp only [mul_neg, sub_neg_eq_add]
  field_simp [cay_dem_ne, hv', ht, hv]
  ring_nf
  norm_num [show I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num, Complex.I_sq] <;> ring

/-- A palette initially contains four conjugate pairs. -/
def p0 (e : ℝ) (v : Fin 4 → ℝ) : ℂ[X] :=
  ∏ j : Fin 4, ((X - C (cay (e*v j/2))) * (X - C (cay (-(e*v j/2)))))

/-- Orbit break polynomial, vanishing both at zero and at each multiplier. -/
def bump (a : Fin 3 → ℂ) : ℂ[X] :=
  X * ∏ j : Fin 3, ((X - C (a j)) * (1 - C (conj (a j)) * X))

/-- The perturbed monic polynomial defining a palette of 8 rotated gains. -/
def pl (e δ : ℝ) (v : Fin 4 → ℝ) (a : Fin 3 → ℂ) : ℂ[X] :=
  p0 e v + C (↑(δ * e^8) : ℂ) * bump a

/-- Real scalar to test roots of the perturbed polynomial in the stretched coordinate. -/
def fac (e x v : ℝ) :=
  (x^2-v^2)/((1+(e*x/2)^2)*(1+(e*v/2)^2))

def test (e δ x : ℝ) (v : Fin 4 → ℝ) (a : Fin 3 → ℂ) : ℝ :=
  (∏ j : Fin 4, fac e x (v j)) + δ * ∏ j : Fin 3, Complex.normSq (cay (e*x/2)-a j)

theorem scaled_pair (e x v : ℝ) : (cay (e*x/2) - cay (e*v/2)) *
    (cay (e*x/2) - cay (-(e*v/2))) =
    (-(e:ℂ)^2 * cay (e*x/2)) * (fac e x v : ℝ) := by
  rw [cay_pair]
  unfold fac
  push_cast
  ring

theorem p0_eval_cay (e x : ℝ) (v : Fin 4 → ℝ) : (p0 e v).eval (cay (e*x/2)) =
    ((e:ℂ)^8 * cay (e*x/2)^4) * ↑(∏ j : Fin 4, fac e x (v j)) := by
  simp only [p0, eval_prod, eval_mul, eval_sub, eval_X, eval_C]
  simp_rw [scaled_pair]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast; ring

theorem bump_pair (a z : ℂ) (h : ‖z‖ = 1) :
    (z-a)*(1-conj a * z) = z*(Complex.normSq (z-a) : ℝ) := by
  have hz : conj z * z = 1 := by rw [Complex.conj_mul', h]; norm_num
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [map_sub]
  linear_combination (a-z) * hz

theorem bump_eval (a : Fin 3 → ℂ) (z : ℂ) (hz : ‖z‖ = 1) : (bump a).eval z =
    z^4 * ↑(∏ j : Fin 3, Complex.normSq (z-a j)) := by
  simp only [bump, eval_mul, eval_prod, eval_X, eval_C, eval_one, eval_sub]
  simp_rw [bump_pair _ _ hz]
  rw [Finset.prod_mul_distrib]
  simp
  ring

theorem pl_eval_cay (e δ x : ℝ) (v : Fin 4 → ℝ) (a : Fin 3 → ℂ) :
    (pl e δ v a).eval (cay (e*x/2)) =
      (e:ℂ)^8 * cay (e*x/2)^4 * ↑(test e δ x v a) := by
  simp only [pl, eval_add, eval_mul, eval_C, p0_eval_cay, bump_eval _ _ (cay_norm _), test]
  push_cast; ring

theorem test_continuous_x (e δ : ℝ) (v : Fin 4 → ℝ) (a : Fin 3 → ℂ) :
    Continuous (fun x ↦ test e δ x v a) := by
  have hn (j : Fin 4) (x : ℝ) : (1+(e*x/2)^2)*(1+(e*v j/2)^2) ≠ 0 := by positivity
  unfold test fac
  fun_prop (disch := first | assumption | exact hn _ | positivity)

end
end Erdos97Palette
