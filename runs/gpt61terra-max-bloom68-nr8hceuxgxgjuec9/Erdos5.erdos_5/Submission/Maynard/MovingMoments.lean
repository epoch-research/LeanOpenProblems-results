import Submission.Maynard.BoundedGaps

/-!
# Uniform moments for separated moving tuples

The mass and prime-log moment limits do not require the shifts to be fixed.
They remain valid for any moving family whose differences are eventually
separated by the explicit growing wheel, whose shifts stay below `X`, and
whose chosen residue class is reduced.  In particular the analytic results
are uniform for any family with fixed prime support in its shift
differences.  This does not establish roughness or exclude outside primes.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.MovingMoments

open Maynard.CoefficientSupport Maynard.SeparatedForms Maynard.SeparatedLocal
open Maynard.Presieve Maynard.PresieveMassLimit Maynard.PresievePrimeLimit
open Maynard.MassFormLimit Maynard.PrimeFormLimit Maynard.GrowingWheel
open Maynard.SimplexScale Maynard.PiecewiseTest
open GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput

/-- The exact mass main term for an eventually separated moving tuple. -/
theorem tendsto_moving_preMassMain (k : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (h : ℕ → Fin k → ℕ) (v : ℕ → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (F : (Fin k → ℝ) →ᵇ ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex k) :
    Tendsto (fun X : ℕ =>
      preMassMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) / massScale δ k X)
      atTop (𝓝 (unitMass k F)) := by
  have hlim := tendsto_sampledMassForm k δ hδ F hF hsupp
  apply hlim.congr'
  filter_upwards [hsep, eventually_ge_atTop 1] with X hsepX hX
  have hW := (wheel_properties X).1
  have hp : ∀ d ∈ validVectors k (level δ X) (wheel X), ∀ j, 0 < d j :=
    fun d hd => (mem_validVectors_iff.mp hd).1
  have hc : ∀ d ∈ validVectors k (level δ X) (wheel X),
      Nat.Coprime (wheel X) (∏ j, d j) := fun d hd => (mem_validVectors_iff.mp hd).2.2.2
  rw [preMassMain_eq_form hW X (v X) _ _ (h X) hp hc hsepX]
  have hX' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hW' : (0 : ℝ) < wheel X := by exact_mod_cast hW
  have ha : (X : ℝ) / (wheel X : ℝ) ≠ 0 := ne_of_gt (div_pos hX' hW')
  unfold massScale
  rw [mul_assoc]
  exact (mul_div_mul_left _ _ ha).symm

/-- The actual mass moment for an eventually separated moving tuple. -/
theorem tendsto_moving_preMass (k : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (h : ℕ → Fin k → ℕ) (v : ℕ → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (F : (Fin k → ℝ) →ᵇ ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex k) :
    Tendsto (fun X : ℕ =>
      preMass X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) / massScale δ k X)
      atTop (𝓝 (unitMass k F)) := by
  have hmain := tendsto_moving_preMassMain k δ hδ h v hsep F hF hsupp
  have habs := tendsto_sampled_preMass_error_relative k δ hδ0 hδ v h F hF
  have hdiff : Tendsto (fun X : ℕ =>
      (preMass X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) -
       preMassMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X)) / massScale δ k X)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply habs.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    simp only [Function.comp_def, abs_div,
      abs_of_pos (massScale_pos (δ := δ) (k := k) (X := X) (by omega))]
  have hlim := hdiff.add hmain
  have hlim' : Tendsto (fun X : ℕ =>
      (preMass X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) -
       preMassMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X)) / massScale δ k X +
      preMassMain X (wheel X) (v X) (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) / massScale δ k X)
      atTop (𝓝 (unitMass k F)) := by simpa only [zero_add] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  ring

/-- The prime local main term for an eventually separated moving tuple. -/
theorem tendsto_moving_prePrimeMain (m : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (h : ℕ → Fin (m + 1) → ℕ) (v : ℕ → ℕ) (i : Fin (m + 1))
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hred : ∀ᶠ X : ℕ in atTop, Nat.Coprime (v X + h X i) (wheel X))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ =>
      prePrimeMain X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i / primeScale δ (m + 1) X)
      atTop (𝓝 (unitSliceJ m F i)) := by
  have hlim := tendsto_sampledPrimeForm m δ hδ i F hF hsupp
  apply hlim.congr'
  filter_upwards [hsep, eventually_ge_atTop 1, hred] with X hsepX hX hredX
  have hW := (wheel_properties X).1
  have hp : ∀ d ∈ validVectors (m + 1) (level δ X) (wheel X), ∀ j, 0 < d j :=
    fun d hd => (mem_validVectors_iff.mp hd).1
  have hc : ∀ d ∈ validVectors (m + 1) (level δ X) (wheel X),
      Nat.Coprime (wheel X) (∏ j, d j) := fun d hd => (mem_validVectors_iff.mp hd).2.2.2
  rw [prePrimeMain_eq_form hW X (v X) _ _ (h X) i hp hc hsepX hredX]
  have hX' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hφ : (0 : ℝ) < (wheel X).totient := by exact_mod_cast (Nat.totient_pos.mpr hW)
  have ha : (X : ℝ) / ((wheel X).totient : ℝ) ≠ 0 := ne_of_gt (div_pos hX' hφ)
  unfold primeScale
  rw [mul_assoc]
  exact (mul_div_mul_left _ _ ha).symm

/-- The actual prime-log moment for an eventually separated moving tuple. -/
theorem tendsto_moving_preThetaMoment (m : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (h : ℕ → Fin (m + 1) → ℕ) (v : ℕ → ℕ) (i : Fin (m + 1))
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hred : ∀ᶠ X : ℕ in atTop, Nat.Coprime (v X + h X i) (wheel X))
    (hshift : ∀ᶠ X : ℕ in atTop, h X i ≤ X)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ =>
      preThetaMoment X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i / primeScale δ (m + 1) X)
      atTop (𝓝 (unitSliceJ m F i)) := by
  have hmain := tendsto_moving_prePrimeMain m δ hδ h v i hsep hred F hF hsupp
  have habs := tendsto_sampled_preTheta_error_relative (m + 1) δ hδ0 hδ v h i hshift F hF
  have hdiff : Tendsto (fun X : ℕ =>
      (preThetaMoment X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i -
       prePrimeMain X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i) / primeScale δ (m + 1) X)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply habs.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    simp only [Function.comp_def, abs_div,
      abs_of_pos (primeScale_pos (δ := δ) (k := m + 1) (X := X) (by omega))]
  have hlim := hdiff.add hmain
  have hlim' : Tendsto (fun X : ℕ =>
      (preThetaMoment X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i -
       prePrimeMain X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i) / primeScale δ (m + 1) X +
      prePrimeMain X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i / primeScale δ (m + 1) X)
      atTop (𝓝 (unitSliceJ m F i)) := by simpa only [zero_add] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  ring

#print axioms tendsto_moving_preMass
#print axioms tendsto_moving_preThetaMoment

end Maynard.MovingMoments
