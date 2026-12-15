import Submission.Maynard.MovingMoments

/-!
# A separated moving-tuple Maynard theorem

The fixed-tuple detector extends to arbitrary moving admissible tuples as
long as the explicit growing wheel separates every shift difference.  This
proves two prime entries at all sufficiently large dyadic scales for that
restricted class.  It does not show that those primes are consecutive.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.MovingDetector

open Maynard.CoefficientSupport Maynard.SeparatedLocal Maynard.Presieve
open Maynard.PresieveDetector Maynard.PresieveMassLimit Maynard.PresievePrimeLimit
open Maynard.DetectorLimit Maynard.MovingMoments Maynard.BoundedGaps
open Maynard.GrowingWheel Maynard.SimplexScale Maynard.PiecewiseTest
open GPY.Bridge GPY.ScaleBounds GPY.SelbergBridge

/-- The actual detector margin for an eventually separated moving tuple. -/
theorem tendsto_moving_detector_margin (m r : ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (h : ℕ → Fin (m + 1) → ℕ) (v : ℕ → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X)
    (hred : ∀ᶠ X : ℕ in atTop, ∀ i, Nat.Coprime (v X + h X i) (wheel X))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ =>
      ((∑ i : Fin (m + 1), preThetaMoment X (wheel X) (v X)
        (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i) -
        (r : ℝ) * Real.log (3 * (X : ℝ)) *
          preMass X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
            (sampledCoefficient (level δ X) (wheel X) F) (h X)) /
      (massScale δ (m + 1) X * Real.log (3 * (X : ℝ)))) atTop
      (𝓝 (((1 / 4 : ℝ) - δ) * (∑ i : Fin (m + 1), unitSliceJ m F i) -
        (r : ℝ) * unitMass (m + 1) F)) := by
  have hprime : Tendsto (fun X : ℕ => ∑ i : Fin (m + 1),
      preThetaMoment X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i / primeScale δ (m + 1) X)
      atTop (𝓝 (∑ i : Fin (m + 1), unitSliceJ m F i)) := by
    apply tendsto_finsetSum
    intro i hi
    exact tendsto_moving_preThetaMoment m δ hδ0 hδ h v i hsep
      (hred.mono (fun X hX => hX i)) (hshift.mono (fun X hX => hX i)) F hF hsupp
  have hmass := tendsto_moving_preMass (m + 1) δ hδ0 hδ h v hsep F hF hsupp
  have hratio := tendsto_level_logScale_over_log_three δ hδ
  have hlim := (hratio.mul hprime).sub (hmass.const_mul (r : ℝ))
  have hlim' : Tendsto (fun X : ℕ =>
      (logScale (level δ X) / Real.log (3 * (X : ℝ))) *
        (∑ i : Fin (m + 1), preThetaMoment X (wheel X) (v X)
          (validVectors (m + 1) (level δ X) (wheel X))
          (sampledCoefficient (level δ X) (wheel X) F) (h X) i / primeScale δ (m + 1) X) -
      (r : ℝ) * (preMass X (wheel X) (v X)
        (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) / massScale δ (m + 1) X))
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

/-- A strict score margin detects more than `r` prime coordinates for every
sufficiently large scale of an eventually separated moving tuple. -/
theorem eventually_moving_more_than_r_of_score (m r : ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (h : ℕ → Fin (m + 1) → ℕ) (v : ℕ → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X)
    (hred : ∀ᶠ X : ℕ in atTop, ∀ i, Nat.Coprime (v X + h X i) (wheel X))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : (r : ℝ) * unitMass (m + 1) F <
      ((1 / 4 : ℝ) - δ) * ∑ i : Fin (m + 1), unitSliceJ m F i) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X), n ≡ v X [MOD wheel X] ∧
      0 < Maynard.MultiSieve.sieveWeight (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) n ∧
      r < (Finset.univ.filter (fun i : Fin (m + 1) => (n + h X i).Prime)).card := by
  have hlim := tendsto_moving_detector_margin m r δ hδ0 hδ h v hsep hshift hred F hF hsupp
  have hpos := hlim.eventually_const_lt (sub_pos.mpr hscore)
  filter_upwards [hpos, hshift, eventually_ge_atTop 1] with X hmargin hshiftX hX
  have hlog : 0 < Real.log (3 * (X : ℝ)) := by
    apply Real.log_pos
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hden : 0 < massScale δ (m + 1) X * Real.log (3 * (X : ℝ)) :=
    mul_pos (massScale_pos (by omega)) hlog
  have hmargin' := (div_pos_iff_of_pos_right hden).mp hmargin
  have hwin : (r : ℝ) * Real.log (3 * (X : ℝ)) *
      preMass X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) <
      ∑ i : Fin (m + 1), preThetaMoment X (wheel X) (v X)
        (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i := by linarith
  exact more_than_r_primes_of_preThetaMoment (r := r) _ _ (h X) hX hshiftX hwin

/-- Choose a reduced residue whenever the moving tuple is admissible. -/
noncomputable def movingResidue {k : ℕ} (h : ℕ → Fin k → ℕ) (X : ℕ) : ℕ :=
  if ha : Admissible (Finset.univ.image (h X)) then tupleResidue (h X) ha X else 0

theorem eventually_movingResidue_reduced {k : ℕ} (h : ℕ → Fin k → ℕ)
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X))) :
    ∀ᶠ X : ℕ in atTop, ∀ i, Nat.Coprime (movingResidue h X + h X i) (wheel X) := by
  filter_upwards [hadm] with X hX
  simpa only [movingResidue, dif_pos hX] using tupleResidue_reduced (h X) hX X

/-- Every eventually admissible and wheel-separated moving 10,000-tuple
with shifts at most `X` has two prime entries in every sufficiently large
dyadic interval.  The primes are not asserted to be consecutive. -/
theorem eventually_moving_dhl_10000_2 (h : ℕ → Fin 10000 → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X)
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X))) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X),
      1 < (Finset.univ.filter (fun i : Fin 10000 => (n + h X i).Prime)).card := by
  obtain ⟨F, hF, hsupp, hscore⟩ := exists_detector_witness
  have hscore' : ((1 : ℕ) : ℝ) * unitMass 10000 F <
      ((1 / 4 : ℝ) - 1 / 200) * ∑ i : Fin 10000, unitSliceJ 9999 F i := by
    simpa using hscore
  have h := eventually_moving_more_than_r_of_score 9999 1 (1 / 200 : ℝ)
    (by norm_num) (by norm_num) h (movingResidue h) hsep hshift
    (eventually_movingResidue_reduced h hadm) F hF hsupp hscore'
  filter_upwards [h] with X hX
  obtain ⟨n, hn, hres, hw, hc⟩ := hX
  exact ⟨n, hn, hc⟩

#print axioms tendsto_moving_detector_margin
#print axioms eventually_moving_more_than_r_of_score
#print axioms eventually_movingResidue_reduced
#print axioms eventually_moving_dhl_10000_2

end Maynard.MovingDetector
