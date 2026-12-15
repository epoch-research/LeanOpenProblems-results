import Submission.Maynard.QuantitativeUniform
import Submission.Maynard.ShiftedConsecutive

/-!
# Quantitative consecutive-prime supply in 422 dimensions

The certified shifted fourth-moment detector supplies a positive universal
constant and a fixed, very large logarithmic exponent.  Every sufficiently
large scale has at least `c X / (1+log(3X))^K` translations with globally
consecutive prime entries for each admissible injective 422-tuple satisfying
the explicit short-window and wheel-separation conditions.  Every fixed
admissible tuple satisfies these conditions eventually.

This is a quantitative consecutive-entry theorem, not Pintz's stronger
quantitative almost-prime formulation.
-/

open Filter Finset Set Real
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.ShiftedQuantitative

open Maynard.GrowingWheel Maynard.SeparatedLocal Maynard.WeightedPintz
open Maynard.QuantitativeRemoval Maynard.QuantitativeSupply Maynard.QuantitativeCount
open Maynard.QuantitativeUniform Maynard.ShiftedConsecutive
open GPY.ScaleBounds GPY.SelbergBridge

/-- A positive, noncomputable constant common to all 422-tuples. -/
noncomputable def countConstant : ℝ :=
  cleanFraction (1 / 1000000 : ℝ) detectorProfile shiftedWindow ^ 2 / (3 * 422)

theorem countConstant_pos : 0 < countConstant := by
  unfold countConstant
  have h := cleanFraction_pos shiftedWindow_budget
  exact div_pos (pow_pos h _) (by norm_num)

/-- The explicit exponent, with no numerical evaluation of the large power. -/
theorem exponent_422 : countExponent 422 = 9286 + 2 ^ 1688 := by
  simp only [countExponent, Nat.reduceAdd, Nat.reduceMul]
  omega

/-- Uniform quantitative consecutive-entry supply on the certified window.
The wheel-separation hypothesis is essential and is not suppressed. -/
theorem eventually_uniform_short_count :
    ∀ᶠ X : ℕ in atTop, ∀ a : Fin 422 → ℕ,
      SeparatesDifferences a (wheel X) → Function.Injective a →
      Admissible (Finset.univ.image a) →
      (tupleWidth a : ℝ) ≤ shiftedWindow * Real.log (X : ℝ) →
      countConstant * (X : ℝ) / logScale (3 * X) ^ countExponent 422 ≤
        ((consecutiveBases (Finset.Ioc X (2 * X)) a).card : ℝ) := by
  simpa only [countConstant, Nat.reduceAdd, Nat.cast_ofNat] using
    (eventually_uniform_short_count_of_score (m := 421) (1 / 1000000 : ℝ)
      (by norm_num) (by norm_num) detectorProfile detectorProfile_spec.1
      detectorProfile_spec.2.1 detectorProfile_spec.2.2 shiftedWindow shiftedWindow_pos
      shiftedWindow_budget)

/-- Every fixed injective admissible 422-tuple has quantitatively many
translations with consecutive prime entries in each sufficiently large
dyadic range.  The constant and exponent do not depend on the tuple. -/
theorem eventually_fixed_tuple_count (a : Fin 422 → ℕ)
    (hinj : Function.Injective a) (hadm : Admissible (Finset.univ.image a)) :
    ∀ᶠ X : ℕ in atTop,
      countConstant * (X : ℝ) / logScale (3 * X) ^ countExponent 422 ≤
        ((consecutiveBases (Finset.Ioc X (2 * X)) a).card : ℝ) := by
  let H := tupleWidth a
  have hbound : ∀ i, a i ≤ H := tuple_le_width a
  have hsep := eventually_separates_fixed a hinj hbound
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwidth : ∀ᶠ X : ℕ in atTop,
      (tupleWidth a : ℝ) ≤ shiftedWindow * Real.log (X : ℝ) := by
    filter_upwards [hlog.eventually_ge_atTop ((H : ℝ) / shiftedWindow)] with X hX
    have hh := (div_le_iff₀ shiftedWindow_pos).mp hX
    change (H : ℝ) ≤ shiftedWindow * Real.log (X : ℝ)
    simpa only [mul_comm] using hh
  filter_upwards [eventually_uniform_short_count, hsep, hwidth] with X hu hs hw
  exact hu a hs hinj hadm hw

/-- Set-based version of the consecutive-entry translation count. -/
noncomputable def setConsecutiveBases (S : Finset ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X)).filter (fun n =>
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
      ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime)

/-- **Quantitative fixed-tuple DHL*(422,2):** each admissible 422-element
set has at least the displayed number of translations in every sufficiently
large dyadic range. -/
theorem eventually_fixed_set_count (S : Finset ℕ) (hcard : S.card = 422)
    (hadm : Admissible S) :
    ∀ᶠ X : ℕ in atTop,
      countConstant * (X : ℝ) / logScale (3 * X) ^ countExponent 422 ≤
        ((setConsecutiveBases S X).card : ℝ) := by
  classical
  let e : Fin 422 ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let a : Fin 422 → ℕ := fun i => (e i).1
  have hinj : Function.Injective a := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have himage : Finset.univ.image a = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).2
    · intro hx
      refine Finset.mem_image.mpr ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      simp [a]
  have hadm' : Admissible (Finset.univ.image a) := by rw [himage]; exact hadm
  have hsub (X : ℕ) : consecutiveBases (Finset.Ioc X (2 * X)) a ⊆
      setConsecutiveBases S X := by
    intro n hn
    have hn' : n ∈ Finset.Ioc X (2 * X) ∧ HasConsecutiveEntry a n := by
      simpa only [consecutiveBases, Finset.mem_filter] using hn
    obtain ⟨i, j, hij, hp, hq, hv⟩ := hn'.2
    have hai : a i ∈ S := (e i).2
    have haj : a j ∈ S := (e j).2
    have hentry : ∃ x ∈ S, ∃ y ∈ S, x < y ∧ (n + x).Prime ∧ (n + y).Prime ∧
        ∀ r : ℕ, n + x < r → r < n + y → ¬ r.Prime :=
      ⟨a i, hai, a j, haj, hij, hp, hq, hv⟩
    simpa only [setConsecutiveBases, Finset.mem_filter] using ⟨hn'.1, hentry⟩
  filter_upwards [eventually_fixed_tuple_count a hinj hadm'] with X hX
  have hc : ((consecutiveBases (Finset.Ioc X (2 * X)) a).card : ℝ) ≤
      ((setConsecutiveBases S X).card : ℝ) := by exact_mod_cast Finset.card_le_card (hsub X)
  exact hX.trans hc

#print axioms countConstant_pos
#print axioms exponent_422
#print axioms eventually_uniform_short_count
#print axioms eventually_fixed_tuple_count
#print axioms eventually_fixed_set_count

end Maynard.ShiftedQuantitative
