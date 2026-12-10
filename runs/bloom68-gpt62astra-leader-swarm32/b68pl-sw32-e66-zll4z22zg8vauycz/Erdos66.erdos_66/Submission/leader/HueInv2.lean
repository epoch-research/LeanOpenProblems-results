import Submission.HueCoeff2

/-! # Specialization of the denominator-cleared inverse multipliers

These formulas include nonvanishing outside the square mask, since the table provides
an inverse numerator for every index, not only the active square ratios.
-/

namespace Erdos66.HueCoeff
variable {J : Type} {a b : J → ℤ} {G : Finset J} (T : Table a b G)
    {E : Type*} [Field E] (π : T.M.R →+* E) (hD : (T.D : E) ≠ 0)

include π hD

lemma Table.two_ne_zero_of_lam (j : J) : (2 : E) ≠ 0 := by
  intro h
  exact hD ((T.lam_invId π hD j).symm.trans (by simp [h]))

lemma Table.lam_ne_zero (j : J) : T.lam π j ≠ 0 := by
  intro h
  exact hD ((T.lam_invId π hD j).symm.trans (by simp [h]))

lemma Table.red_V (j : J) : π (T.V j) = (T.D / 2 : E) / T.lam π j := by
  rw [eq_div_iff (T.lam_ne_zero π hD j), eq_div_iff (T.two_ne_zero_of_lam π hD j)]
  linear_combination T.lam_invId π hD j

end Erdos66.HueCoeff
