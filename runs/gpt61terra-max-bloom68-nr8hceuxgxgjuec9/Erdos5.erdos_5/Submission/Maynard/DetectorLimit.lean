import Submission.Maynard.PresievePrimeLimit
import Submission.Maynard.PresieveDetector
import Submission.GPY.MomentComponents

/-!
# The positive Maynard detector from the evaluated moments

The normalized difference between the sum of the actual prime-log moments
and `r` times the mass moment converges to the standard Maynard
variational expression.  Any test with a strictly positive expression
therefore yields more than `r` prime coordinates for all sufficiently
large scales.  The quantitative test condition is an explicit hypothesis;
an unconditional concrete witness is supplied separately.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.DetectorLimit

open Maynard.CoefficientSupport Maynard.Presieve Maynard.PresieveDetector
open Maynard.PresieveMassLimit Maynard.PresievePrimeLimit Maynard.GrowingWheel
open Maynard.SimplexScale Maynard.PiecewiseTest
open GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput GPY.MomentComponents

/-- The prime scale is the mass scale times the sieve-level logarithm. -/
theorem primeScale_eq_massScale_mul_logScale (δ : ℝ) (k X : ℕ) :
    primeScale δ k X = massScale δ k X * logScale (level δ X) := by
  have hW : (wheel X : ℝ) ≠ 0 := by exact_mod_cast (wheel_properties X).1.ne'
  have hφ : ((wheel X).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1).ne'
  unfold primeScale massScale
  rw [pow_succ, pow_succ]
  field_simp
  <;> ring

/-- `logScale R / log(3X)` tends to the sieve exponent. -/
theorem tendsto_level_logScale_over_log_three (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => logScale (level δ X) / Real.log (3 * (X : ℝ)))
      atTop (𝓝 ((1 / 4 : ℝ) - δ)) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun X : ℕ => (Real.log (X : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hlevel := tendsto_level_log_ratio δ hδ
  have hsum := hlevel.add hinv
  have hratio : Tendsto (fun X : ℕ => logScale (level δ X) / Real.log (X : ℝ))
      atTop (𝓝 ((1 / 4 : ℝ) - δ)) := by
    have hsum' : Tendsto (fun X : ℕ =>
        Real.log (level δ X : ℝ) / Real.log (X : ℝ) + (Real.log (X : ℝ))⁻¹)
        atTop (𝓝 ((1 / 4 : ℝ) - δ)) := by simpa using hsum
    apply hsum'.congr'
    filter_upwards [] with X
    unfold logScale
    ring
  have hquot := hratio.div tendsto_log_three_ratio (by norm_num : (1 : ℝ) ≠ 0)
  have hquot' : Tendsto (fun X : ℕ =>
      (logScale (level δ X) / Real.log (X : ℝ)) /
        (Real.log (3 * (X : ℝ)) / Real.log (X : ℝ)))
      atTop (𝓝 ((1 / 4 : ℝ) - δ)) := by simpa [Pi.div_def] using hquot
  apply hquot'.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hlogX : Real.log (X : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  have hlog3 : Real.log (3 * (X : ℝ)) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  field_simp

/-- The complete actual detector margin has the expected variational
limit, uniformly along any eventually reduced residue sequence. -/
theorem tendsto_detector_margin (m H r : ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (h : Fin (m + 1) → ℕ) (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ H)
    (v : ℕ → ℕ) (hred : ∀ᶠ X : ℕ in atTop, ∀ i, Nat.Coprime (v X + h i) (wheel X))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ =>
      ((∑ i : Fin (m + 1), preThetaMoment X (wheel X) (v X)
        (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i) -
        (r : ℝ) * Real.log (3 * (X : ℝ)) *
          preMass X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
            (sampledCoefficient (level δ X) (wheel X) F) h) /
      (massScale δ (m + 1) X * Real.log (3 * (X : ℝ)))) atTop
      (𝓝 (((1 / 4 : ℝ) - δ) * (∑ i : Fin (m + 1), unitSliceJ m F i) -
        (r : ℝ) * unitMass (m + 1) F)) := by
  have hprime : Tendsto (fun X : ℕ => ∑ i : Fin (m + 1),
      preThetaMoment X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i / primeScale δ (m + 1) X)
      atTop (𝓝 (∑ i : Fin (m + 1), unitSliceJ m F i)) := by
    apply tendsto_finset_sum
    intro i hi
    exact tendsto_sampled_preThetaMoment m H δ hδ0 hδ h hinj hbound v i
      (hred.mono (fun X hX => hX i)) F hF hsupp
  have hmass := tendsto_sampled_preMass (m + 1) H δ hδ0 hδ h hinj hbound v F hF hsupp
  have hratio := tendsto_level_logScale_over_log_three δ hδ
  have hlim := (hratio.mul hprime).sub (hmass.const_mul (r : ℝ))
  have hlim' : Tendsto (fun X : ℕ =>
      (logScale (level δ X) / Real.log (3 * (X : ℝ))) *
        (∑ i : Fin (m + 1), preThetaMoment X (wheel X) (v X)
          (validVectors (m + 1) (level δ X) (wheel X))
          (sampledCoefficient (level δ X) (wheel X) F) h i / primeScale δ (m + 1) X) -
      (r : ℝ) * (preMass X (wheel X) (v X)
        (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h / massScale δ (m + 1) X))
      atTop (𝓝 (((1 / 4 : ℝ) - δ) * (∑ i : Fin (m + 1), unitSliceJ m F i) -
        (r : ℝ) * unitMass (m + 1) F)) := hlim
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hmassne : massScale δ (m + 1) X ≠ 0 :=
    ne_of_gt (massScale_pos (δ := δ) (k := m + 1) (X := X) (by omega))
  have hMne : logScale (level δ X) ≠ 0 := by
    have := logScale_ge_one (level δ X)
    linarith
  have hlog3 : Real.log (3 * (X : ℝ)) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  rw [← Finset.sum_div, primeScale_eq_massScale_mul_logScale]
  field_simp
  <;> ring

/-- A strict variational margin detects more than `r` prime coordinates in
all sufficiently large pre-sieved intervals. -/
theorem eventually_more_than_r_primes_of_score (m H r : ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (h : Fin (m + 1) → ℕ) (hinj : Function.Injective h) (hbound : ∀ i, h i ≤ H)
    (v : ℕ → ℕ) (hred : ∀ᶠ X : ℕ in atTop, ∀ i, Nat.Coprime (v X + h i) (wheel X))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : (r : ℝ) * unitMass (m + 1) F <
      ((1 / 4 : ℝ) - δ) * ∑ i : Fin (m + 1), unitSliceJ m F i) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X), n ≡ v X [MOD wheel X] ∧
      0 < Maynard.MultiSieve.sieveWeight (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h n ∧
      r < (Finset.univ.filter (fun i : Fin (m + 1) => (n + h i).Prime)).card := by
  have hlim := tendsto_detector_margin m H r δ hδ0 hδ h hinj hbound v hred F hF hsupp
  have hpos := hlim.eventually_const_lt (sub_pos.mpr hscore)
  filter_upwards [hpos, eventually_ge_atTop (max H 1)] with X hmargin hX
  have hX1 : 1 ≤ X := (le_max_right H 1).trans hX
  have hH : H ≤ X := (le_max_left H 1).trans hX
  have hlog : 0 < Real.log (3 * (X : ℝ)) := by
    apply Real.log_pos
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    nlinarith
  have hden : 0 < massScale δ (m + 1) X * Real.log (3 * (X : ℝ)) :=
    mul_pos (massScale_pos (by omega)) hlog
  have hmargin' := (div_pos_iff_of_pos_right hden).mp hmargin
  have hwin : (r : ℝ) * Real.log (3 * (X : ℝ)) *
      preMass X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h <
      ∑ i : Fin (m + 1), preThetaMoment X (wheel X) (v X)
        (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) h i := by linarith
  exact more_than_r_primes_of_preThetaMoment (r := r) _ _ h hX1
    (fun i => (hbound i).trans hH) hwin

#print axioms primeScale_eq_massScale_mul_logScale
#print axioms tendsto_level_logScale_over_log_three
#print axioms tendsto_detector_margin
#print axioms eventually_more_than_r_primes_of_score

end Maynard.DetectorLimit
