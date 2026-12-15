import Submission.Basic
import Submission.Trim
import Submission.ProductSingle
import Submission.VandermondeFinish

/-!
# Conditional bound for positive smooth cliques

The sole conditional input is the displayed logarithmic height bound for
primitive cliques whose cardinality exceeds `34 * S.card ^ 6`.  Dividing a
hypothetical counterexample by its content preserves its cardinality,
positivity, and smoothness.  The height hypothesis then applies to this
primitive normalization, and the one-set product comparison and Vandermonde
finish give the contradiction.
-/

namespace Erdos126Support.PositiveBound

/-- A primitive-height theorem with the stated strict threshold implies the
uniform `34 * |S|^6` bound for every positive `S`-smooth clique, without a
primitiveness or nonemptiness assumption on the original clique. -/
theorem positive_smooth_clique_bound_of_primitive_height
    (hheight : ∀ S X : Finset ℕ,
      2 ≤ S.card → (∀ p ∈ S, p.Prime) → Positive X → SmoothSums S X →
      content X = 1 → 34 * S.card ^ 6 < X.card →
      Real.log (2 * (height X : ℝ)) < 7 * (S.card : ℝ) ^ 3) :
    ∀ S X : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ≤ S.card →
      Positive X → SmoothSums S X → X.card ≤ 34 * S.card ^ 6 := by
  intro S X hprime hk hpos hsmooth
  by_contra hnot
  have hlarge : 34 * S.card ^ 6 < X.card := Nat.lt_of_not_ge hnot
  have hne : X.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlarge)
  let Y := Trim.normalize X
  have hYpos : Positive Y := Trim.normalize_positive hpos
  have hYsmooth : SmoothSums S Y := Trim.normalize_smooth hsmooth
  have hYcard : Y.card = X.card := Trim.normalize_card X
  have hYprimitive : content Y = 1 := Trim.normalize_content_eq_one hpos hne
  have hYlarge : 34 * S.card ^ 6 < Y.card := by rwa [hYcard]
  have hYheight := hheight S Y hk hprime hYpos hYsmooth hYprimitive hYlarge
  have hYbound := VandermondeFinish.card_le_34_mul_card_pow_six S Y hk hprime
    hYpos hYsmooth (sumProd_dvd_delta_mul_sumLcm_pow Y) hYheight
  rw [hYcard] at hYbound
  exact (Nat.not_lt_of_ge hYbound) hlarge

end Erdos126Support.PositiveBound
