import Submission.Maynard.SeparatedLocal

/-!
# An explicit growing fixed-tuple pre-sieve

The primorial through `floor(log₄(floor(1+log X)))` tends to include every
fixed prime, is squarefree, and is bounded by `1+log X`.  Hence it meets
the previously verified uniform pre-sieve error hypotheses with exponent
`w=1`.  For a fixed injective admissible tuple it eventually separates every
shift difference and admits a reduced residue class.  This fixed-tuple
statement is not the moving logarithmic-tuple uniformity needed by Pintz.
-/

open Filter Finset
open scoped Topology BigOperators

namespace Maynard.GrowingWheel

open GPY.Bridge GPY.ScaleBounds GPY.SelbergBridge Maynard.SeparatedLocal Maynard.PresieveResidue

/-- A slowly growing prime cutoff. -/
noncomputable def wheelDepth (X : ℕ) : ℕ := Nat.log 4 ⌊logScale X⌋₊

/-- The corresponding squarefree primorial pre-sieve modulus. -/
noncomputable def wheel (X : ℕ) : ℕ := primorial (wheelDepth X)

/-- The logarithmic scale tends to infinity. -/
theorem tendsto_logScale : Tendsto logScale atTop atTop := by
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' := Filter.tendsto_atTop_add_const_right atTop 1 h
  change Tendsto (fun X : ℕ => 1 + Real.log (X : ℝ)) atTop atTop
  simpa only [Function.comp_def, add_comm] using h'

/-- The prime cutoff tends to infinity. -/
theorem tendsto_wheelDepth : Tendsto wheelDepth atTop atTop := by
  have hfloor : Tendsto (fun X : ℕ => ⌊logScale X⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp tendsto_logScale
  apply tendsto_atTop.mpr
  intro H
  filter_upwards [hfloor.eventually_ge_atTop (4 ^ H)] with X hX
  exact Nat.le_log_of_pow_le (by norm_num) hX

/-- The pre-sieve is positive, squarefree, and at most one logarithmic scale. -/
theorem wheel_properties (X : ℕ) :
    0 < wheel X ∧ Squarefree (wheel X) ∧ (wheel X : ℝ) ≤ logScale X := by
  have hL := logScale_ge_one X
  have hfloor : 0 < ⌊logScale X⌋₊ := Nat.floor_pos.mpr hL
  have hpow : 4 ^ Nat.log 4 ⌊logScale X⌋₊ ≤ ⌊logScale X⌋₊ :=
    Nat.pow_log_le_self 4 hfloor.ne'
  have hnat : wheel X ≤ ⌊logScale X⌋₊ :=
    (primorial_le_four_pow (wheelDepth X)).trans hpow
  have hreal : (wheel X : ℝ) ≤ (⌊logScale X⌋₊ : ℝ) := by exact_mod_cast hnat
  refine ⟨primorial_pos _, squarefree_primorial _, ?_⟩
  exact hreal.trans (Nat.floor_le (by linarith))

/-- Eventually this wheel contains all the prime divisors of every fixed
shift difference. -/
theorem eventually_separates_fixed {k H : ℕ} (h : Fin k → ℕ)
    (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ H) :
    ∀ᶠ X : ℕ in atTop, SeparatesDifferences h (wheel X) := by
  filter_upwards [tendsto_wheelDepth.eventually_ge_atTop H] with X hdepth
  exact primorial_separates h hinj (fun i => (hbound i).trans hdepth)

/-- For every fixed injective admissible tuple, the explicit growing wheel
has all hypotheses needed by the pre-sieved remainders and the exact local
root formulas, together with a reduced residue class. -/
theorem eventually_fixed_tuple_wheel {k H : ℕ} (h : Fin k → ℕ)
    (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ H)
    (hadm : Admissible (Finset.univ.image h)) :
    ∀ᶠ X : ℕ in atTop,
      0 < wheel X ∧ Squarefree (wheel X) ∧ (wheel X : ℝ) ≤ logScale X ∧
      SeparatesDifferences h (wheel X) ∧
      ∃ v < wheel X, ∀ i, Nat.Coprime (v + h i) (wheel X) := by
  filter_upwards [eventually_separates_fixed h hinj hbound] with X hsep
  have hw := wheel_properties X
  obtain ⟨v, hv, hred⟩ := exists_reduced_residue_for_tuple h hadm hw.1
  exact ⟨hw.1, hw.2.1, hw.2.2, hsep, v, hv, hred⟩

#print axioms tendsto_wheelDepth
#print axioms wheel_properties
#print axioms eventually_separates_fixed
#print axioms eventually_fixed_tuple_wheel

end Maynard.GrowingWheel
