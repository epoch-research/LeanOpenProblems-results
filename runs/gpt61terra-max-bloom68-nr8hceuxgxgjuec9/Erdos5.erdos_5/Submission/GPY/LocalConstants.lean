import Submission.GPY.LocalScaling

/-!
# GPY binomial constant identities

The algebraic inside-shift constant used by `LocalScaling` agrees exactly
with the binomial/factorial coefficient in GPY Proposition 2.
-/

open GPY.LocalScaling

namespace GPY.LocalConstants

/-- The central binomial coefficient at `2ℓ+2` is twice the adjacent
coefficient at `2ℓ+1`. -/
theorem central_choose_step (ell : ℕ) :
    (Nat.choose (2 * ell + 2) (ell + 1) : ℝ) =
      2 * (Nat.choose (2 * ell + 1) ell : ℝ) := by
  have hn := Nat.add_one_mul_choose_eq (2 * ell + 1) ell
  have hn' : ((2 * ell + 2) * Nat.choose (2 * ell + 1) ell : ℕ) =
      Nat.choose (2 * ell + 2) (ell + 1) * (ell + 1) := by simpa [Nat.add_assoc] using hn
  have hr : (2 * (ell : ℝ) + 2) * (Nat.choose (2 * ell + 1) ell : ℝ) =
      (Nat.choose (2 * ell + 2) (ell + 1) : ℝ) * ((ell : ℝ) + 1) := by exact_mod_cast hn'
  have hp : (ell : ℝ) + 1 ≠ 0 := by positivity
  have hm : ((ell : ℝ) + 1) *
      ((Nat.choose (2 * ell + 2) (ell + 1) : ℝ) -
        2 * (Nat.choose (2 * ell + 1) ell : ℝ)) = 0 := by nlinarith
  have h := (mul_eq_zero.mp hm).resolve_left hp
  linarith

/-- Exact identification with the inside-shift constant in GPY (2.15). -/
theorem pointInsideConstant_eq_binomial (k ell : ℕ) : pointInsideConstant k ell =
    (Nat.choose (2 * ell + 2) (ell + 1) : ℝ) / ((k + 2 * ell + 1).factorial : ℝ) := by
  have hn := Nat.choose_mul_succ_eq (2 * ell) ell
  have hn' : Nat.choose (2 * ell) ell * (2 * ell + 1) =
      Nat.choose (2 * ell + 1) ell * (ell + 1) := by
    have hsub : 2 * ell + 1 - ell = ell + 1 := by omega
    simpa only [hsub] using hn
  have hr : (Nat.choose (2 * ell) ell : ℝ) * (2 * (ell : ℝ) + 1) =
      (Nat.choose (2 * ell + 1) ell : ℝ) * ((ell : ℝ) + 1) := by exact_mod_cast hn'
  have hfact : (((k + 2 * ell + 1).factorial : ℕ) : ℝ) =
      ((k : ℝ) + 2 * (ell : ℝ) + 1) * (((k + 2 * ell).factorial : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hden1 : ((k : ℝ) + 2 * (ell : ℝ) + 1) ≠ 0 := by positivity
  have hden2 : (ell : ℝ) + 1 ≠ 0 := by positivity
  have hf : (((k + 2 * ell).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [hfact, central_choose_step]
  unfold pointInsideConstant pointMassConstant
  field_simp
  nlinarith [hr]

#print axioms central_choose_step
#print axioms pointInsideConstant_eq_binomial

end GPY.LocalConstants
