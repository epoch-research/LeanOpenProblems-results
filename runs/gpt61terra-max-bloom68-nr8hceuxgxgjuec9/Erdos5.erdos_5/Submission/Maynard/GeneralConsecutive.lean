import Submission.Maynard.GeneralOutsider

/-!
# A general short-window consecutive-tuple theorem

Any bounded-continuous simplex test with a strict Maynard detector margin
produces a positive weighted pair supply.  The uniform averaged outside
main-term bound and summed BV error cost only a constant times the window
width.  Their strict budget therefore yields globally consecutive prime
tuple entries for every sufficiently large scale of any short,
wheel-separated, admissible injective moving tuple.
-/

open Filter Finset Real
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.GeneralConsecutive

open Maynard.CoefficientSupport Maynard.GrowingWheel Maynard.SeparatedLocal
open Maynard.MovingDetector Maynard.WeightedSupply Maynard.WeightedPintz
open Maynard.WeightedRemoval Maynard.OutsiderReduction Maynard.OutsideMainBound
open Maynard.PresieveMassLimit Maynard.SimplexScale Maynard.PiecewiseTest
open GPY.Bridge GPY.ScaleBounds GPY.SelbergBridge

/-- Logarithmically short moving tuples fit inside the ambient scale, with
a uniformly logarithmic upper bound for their width plus one. -/
theorem eventually_short_width_bounds {k : ℕ} (h : ℕ → Fin k → ℕ) (η : ℝ)
    (hη : 0 < η)
    (hwidth : ∀ᶠ X : ℕ in atTop,
      (tupleWidth (h X) : ℝ) ≤ η * Real.log (X : ℝ)) :
    (∀ᶠ X : ℕ in atTop, tupleWidth (h X) ≤ X) ∧
    (∀ᶠ X : ℕ in atTop,
      ((tupleWidth (h X) + 1 : ℕ) : ℝ) ≤ (η + 1) * logScale X) := by
  constructor
  · filter_upwards [hwidth, eventually_window_le η hη] with X hw hwindow
    have hf : tupleWidth (h X) ≤ window η X := Nat.le_floor hw
    exact hf.trans hwindow
  · filter_upwards [hwidth] with X hw
    have hl : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
    have hle : (1 : ℝ) ≤ logScale X := logScale_ge_one X
    change ((tupleWidth (h X) + 1 : ℕ) : ℝ) ≤ (η + 1) * logScale X
    push_cast
    dsimp [logScale]
    nlinarith [mul_nonneg hη.le hl]

/-- Full weighted deletion for an arbitrary detector with strict margin.
The prime values are globally consecutive, and the wheel-separation and
small-window requirements remain explicit. -/
theorem eventually_consecutive_of_score {m : ℕ} (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i)
    (η : ℝ) (hη : 0 < η)
    (hmargin : outsideMainConstant (m + 1) * η <
      Maynard.GeneralWeightedSupply.pairFraction δ F)
    (h : ℕ → Fin (m + 1) → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hinj : ∀ᶠ X : ℕ in atTop, Function.Injective (h X))
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X)))
    (hwidth : ∀ᶠ X : ℕ in atTop,
      (tupleWidth (h X) : ℝ) ≤ η * Real.log (X : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X),
      n ≡ movingResidue h X [MOD wheel X] ∧
      ∃ i j : Fin (m + 1), h X i < h X j ∧
        (n + h X i).Prime ∧ (n + h X j).Prime ∧
        ∀ r : ℕ, n + h X i < r → r < n + h X j → ¬ r.Prime := by
  let B := outsideMainConstant (m + 1)
  let P := Maynard.GeneralWeightedSupply.pairFraction δ F
  let ε : ℝ := (P - B * η) / 2
  have hε : 0 < ε := by dsimp [ε, P, B]; linarith
  have hmargin' : B * η + ε < P := by dsimp [ε, P, B]; linarith
  have ⟨hwidthX, hwidthScale⟩ := eventually_short_width_bounds h η hη hwidth
  have hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X := by
    filter_upwards [hwidthX] with X hw i
    exact (tuple_le_width (h X) i).trans hw
  have hpair := Maynard.GeneralWeightedSupply.eventually_sampledPairWeight_lower
    δ hδ0 hδ F hF hsupp hscore h hsep hshift hadm
  have herr := Maynard.GeneralOutsider.eventually_sampled_outside_error_small
    δ hδ0 hδ F hF h (movingResidue h) (η + 1) ε
    (by linarith) hε hwidthScale hwidthX
  have hmain := eventually_sum_outsiderMain_le (k := m + 1) δ η hδ hη F hF
  filter_upwards [hpair, herr, hmain, hsep, hinj, hwidth,
    eventually_ge_atTop 2] with X hp he hm hs hi hw hX
  let v := movingResidue h X
  let S := massScale δ (m + 1) X
  let T := Real.log (X : ℝ)
  let M := Maynard.GeneralOutsider.sampledOutsideMain δ F X v (h X)
  let Θ := Maynard.GeneralOutsider.sampledOutsideTheta δ F X v (h X)
  let Q := Maynard.GeneralWeightedSupply.sampledPairWeight δ F X v (h X)
  let O := Maynard.GeneralOutsider.sampledOutsideWeight δ F X v (h X)
  have hS : 0 < S := massScale_pos (by omega)
  have hT : 0 < T := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hM : M ≤ B * η * S * T := hm v (h X) hs hw
  have hE : |Θ - M| < ε * S * T := he
  have hΘ : Θ < (B * η + ε) * S * T := by
    have hh := (abs_lt.mp hE).2
    nlinarith
  have hOT : O * T ≤ Θ := by
    simpa only [mul_comm] using
      Maynard.GeneralOutsider.sampledOutsideWeight_mul_log_le_theta δ F (h X) hX
  have hO : O < (B * η + ε) * S :=
    (mul_lt_mul_iff_of_pos_right hT).mp (hOT.trans_lt hΘ)
  have hQ : P * S < Q := hp
  have hbudget' : O < Q := hO.trans
    ((mul_lt_mul_of_pos_right hmargin' hS).trans hQ)
  let D := validVectors (m + 1) (level δ X) (wheel X)
  let coeff := sampledCoefficient (level δ X) (wheel X) F
  have hbudget : outsideWeight (activeBases X v) (tupleWidth (h X)) D coeff (h X) <
      pairWeight (activeBases X v) D coeff (h X) := hbudget'
  obtain ⟨n, hn, i, j, hij, hpi, hpj, hvoid⟩ :=
    consecutive_of_weight_budget (activeBases X v) (tupleWidth (h X)) D coeff (h X)
      hi (tuple_le_width (h X)) hbudget
  have hn' : n ∈ Finset.Ioc X (2 * X) ∧ n ≡ v [MOD wheel X] := by
    simpa only [activeBases, Finset.mem_filter] using hn
  exact ⟨n, hn'.1, hn'.2, i, j, hij, hpi, hpj, hvoid⟩

/-- A positive short window associated to any detector with positive score
excess. -/
noncomputable def detectorWindow {m : ℕ} (δ : ℝ)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ) : ℝ :=
  Maynard.GeneralWeightedSupply.pairFraction δ F /
    (2 * (outsideMainConstant (m + 1) + 1))

theorem detectorWindow_pos {m : ℕ} {δ : ℝ}
    {F : (Fin (m + 1) → ℝ) →ᵇ ℝ}
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i) :
    0 < detectorWindow δ F := by
  unfold detectorWindow
  exact div_pos (Maynard.GeneralWeightedSupply.pairFraction_pos hscore) (by
    have := outsideMainConstant_nonneg (m + 1)
    linarith)

theorem detectorWindow_budget {m : ℕ} {δ : ℝ}
    {F : (Fin (m + 1) → ℝ) →ᵇ ℝ}
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i) :
    outsideMainConstant (m + 1) * detectorWindow δ F <
      Maynard.GeneralWeightedSupply.pairFraction δ F := by
  let B := outsideMainConstant (m + 1)
  let P := Maynard.GeneralWeightedSupply.pairFraction δ F
  have hB : 0 ≤ B := outsideMainConstant_nonneg (m + 1)
  have hP : 0 < P := Maynard.GeneralWeightedSupply.pairFraction_pos hscore
  have hden : 0 < 2 * (B + 1) := by linarith
  change B * (P / (2 * (B + 1))) < P
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hden).2
  nlinarith [mul_nonneg hB hP.le]

#print axioms eventually_short_width_bounds
#print axioms eventually_consecutive_of_score
#print axioms detectorWindow_pos
#print axioms detectorWindow_budget

end Maynard.GeneralConsecutive
