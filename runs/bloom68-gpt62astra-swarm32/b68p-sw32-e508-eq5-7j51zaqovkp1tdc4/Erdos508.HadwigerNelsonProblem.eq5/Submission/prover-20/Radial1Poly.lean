import FormalConjecturesUtil

/-! # Degrees of differences of translates of real polynomials -/

namespace Radial1

open Polynomial

/-- A real polynomial of degree one evaluates to an affine function with nonzero slope. -/
theorem exists_eval_eq_mul_add_of_natDegree_eq_one (p : Polynomial ℝ) (hp : p.natDegree = 1) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ t : ℝ, p.eval t = a * t + b := by
  obtain ⟨a, ha, b, rfl⟩ := Polynomial.natDegree_eq_one.mp hp
  exact ⟨a, b, ha, by simp⟩

/-- Differencing two distinct translates drops the natural degree by one, with truncated
subtraction covering constant polynomials as well. -/
theorem natDegree_comp_X_add_C_sub_comp_X_add_C (p : Polynomial ℝ) (h₁ h₂ : ℝ) (hh : h₁ ≠ h₂) :
    (p.comp (X + C h₁) - p.comp (X + C h₂)).natDegree = p.natDegree - 1 := by
  change (taylor h₁ p - taylor h₂ p).natDegree = p.natDegree - 1
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · -- All higher coefficients cancel: the corresponding Hasse derivatives are constant.
    intro k hk
    have hconst : (hasseDeriv k p).natDegree = 0 := by rw [natDegree_hasseDeriv]; omega
    rw [coeff_sub, taylor_coeff, taylor_coeff, eq_C_of_natDegree_eq_zero hconst]
    simp
  · by_cases hzero : p.natDegree = 0
    · simp [hzero]
    -- At degree d - 1 the Hasse derivative is affine with nonzero slope.
    apply le_natDegree_of_ne_zero
    rw [coeff_sub, sub_ne_zero, taylor_coeff, taylor_coeff]
    have hlinear : (hasseDeriv (p.natDegree - 1) p).natDegree = 1 := by
      rw [natDegree_hasseDeriv]; omega
    obtain ⟨a, b, ha, hab⟩ := exists_eval_eq_mul_add_of_natDegree_eq_one _ hlinear
    rw [hab, hab]
    exact fun he => hh (mul_left_cancel₀ ha (add_right_cancel he))

/-- The natural degree of a nontrivial single-step finite difference. -/
theorem natDegree_comp_X_add_C_sub (p : Polynomial ℝ) (h : ℝ) (hh : h ≠ 0) :
    (p.comp (X + C h) - p).natDegree = p.natDegree - 1 := by
  simpa using natDegree_comp_X_add_C_sub_comp_X_add_C p h 0 hh

/-- For degree at least two, a nonzero translation step gives a difference of positive,
strictly smaller natural degree. -/
theorem natDegree_comp_X_add_C_sub_pos_lt (p : Polynomial ℝ) (h : ℝ) (hh : h ≠ 0)
    (hp : 2 ≤ p.natDegree) :
    0 < (p.comp (X + C h) - p).natDegree ∧ (p.comp (X + C h) - p).natDegree < p.natDegree := by
  rw [natDegree_comp_X_add_C_sub p h hh]
  omega

end Radial1
