import Submission.Maynard.PintzInterval

/-!
# Consecutive primes in short separated moving tuples

The weighted detector and the now-proved outside average give a uniform
consecutive-prime conclusion for every sufficiently large scale of an
admissible, injective moving tuple, provided its differences are separated by
the growing wheel and its width obeys the strict Pintz budget.  The wheel
separation hypothesis is essential: this is not the unrestricted moving-tuple
theorem needed to cover every normalized gap value.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace Maynard.MovingConsecutive

open Maynard.CoefficientSupport Maynard.GrowingWheel Maynard.SeparatedLocal
open Maynard.MovingDetector Maynard.WeightedSupply Maynard.WeightedPintz
open Maynard.WeightedRemoval Maynard.OutsiderReduction Maynard.OutsideMainBound
open Maynard.PintzInterval Maynard.PresieveMassLimit GPY.Bridge GPY.ScaleBounds
open GPY.SelbergBridge

/-- A logarithmic-width tuple is eventually contained in the ambient
scale, and its width plus one is uniformly bounded by a logarithmic scale. -/
theorem eventually_short_width_bounds (h : ℕ → Fin 10000 → ℕ) (η : ℝ)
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

/-- The full weighted-removal argument for an eventually short, admissible,
wheel-separated moving tuple.  The conclusion is for globally consecutive
primes, not merely a pair of prime tuple entries. -/
theorem eventually_consecutive_of_short_separated (η : ℝ)
    (hη : 0 < η) (hmargin : outsideMainConstant 10000 * η < pairFraction)
    (h : ℕ → Fin 10000 → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hinj : ∀ᶠ X : ℕ in atTop, Function.Injective (h X))
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X)))
    (hwidth : ∀ᶠ X : ℕ in atTop,
      (tupleWidth (h X) : ℝ) ≤ η * Real.log (X : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X),
      n ≡ movingResidue h X [MOD wheel X] ∧
      ∃ i j : Fin 10000, h X i < h X j ∧
        (n + h X i).Prime ∧ (n + h X j).Prime ∧
        ∀ r : ℕ, n + h X i < r → r < n + h X j → ¬ r.Prime := by
  let B := outsideMainConstant 10000
  let ε : ℝ := (pairFraction - B * η) / 2
  have hε : 0 < ε := by dsimp [ε, B]; linarith
  have hmargin' : B * η + ε < pairFraction := by dsimp [ε, B]; linarith
  have ⟨hwidthX, hwidthScale⟩ := eventually_short_width_bounds h η hη hwidth
  have hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X := by
    filter_upwards [hwidthX] with X hw i
    exact (tuple_le_width (h X) i).trans hw
  have hpair := eventually_sampledPairWeight_lower h hsep hshift hadm
  have herr := eventually_sampled_outside_error_small h (movingResidue h) (η + 1) ε
    (by linarith) hε hwidthScale hwidthX
  have hmain := eventually_sum_outsiderMain_le (k := 10000) (1 / 200 : ℝ) η
    (by norm_num) hη detectorProfile detectorProfile_spec.1
  filter_upwards [hpair, herr, hmain, hsep, hinj, hwidth,
    eventually_ge_atTop 2] with X hp he hm hs hi hw hX
  let v := movingResidue h X
  let S := massScale (1 / 200 : ℝ) 10000 X
  let T := Real.log (X : ℝ)
  let M := sampledOutsideMain X v (h X)
  let Θ := sampledOutsideTheta X v (h X)
  let P := sampledPairWeight X v (h X)
  let O := sampledOutsideWeight X v (h X)
  have hS : 0 < S := massScale_pos (by omega)
  have hT : 0 < T := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hM : M ≤ B * η * S * T := hm v (h X) hs hw
  have hE : |Θ - M| < ε * S * T := he
  have hΘ : Θ < (B * η + ε) * S * T := by
    have hh := (abs_lt.mp hE).2
    nlinarith
  have hOT : O * T ≤ Θ := by
    simpa only [mul_comm] using sampledOutsideWeight_mul_log_le_theta (h X) hX
  have hO : O < (B * η + ε) * S :=
    (mul_lt_mul_iff_of_pos_right hT).mp (hOT.trans_lt hΘ)
  have hP : pairFraction * S < P := hp
  have hbudget' : O < P := hO.trans
    ((mul_lt_mul_of_pos_right hmargin' hS).trans hP)
  let D := validVectors 10000 (level (1 / 200 : ℝ) X) (wheel X)
  let coeff := sampledCoefficient (level (1 / 200 : ℝ) X) (wheel X) detectorProfile
  have hbudget : outsideWeight (activeBases X v) (tupleWidth (h X)) D coeff (h X) <
      pairWeight (activeBases X v) D coeff (h X) := hbudget'
  obtain ⟨n, hn, i, j, hij, hpi, hpj, hvoid⟩ :=
    consecutive_of_weight_budget (activeBases X v) (tupleWidth (h X)) D coeff (h X)
      hi (tuple_le_width (h X)) hbudget
  have hn' : n ∈ Finset.Ioc X (2 * X) ∧ n ≡ v [MOD wheel X] := by
    simpa only [activeBases, Finset.mem_filter] using hn
  exact ⟨n, hn'.1, hn'.2, i, j, hij, hpi, hpj, hvoid⟩

/-- The preceding theorem with the explicitly constructed positive window. -/
theorem eventually_consecutive_of_pintz_window
    (h : ℕ → Fin 10000 → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hinj : ∀ᶠ X : ℕ in atTop, Function.Injective (h X))
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X)))
    (hwidth : ∀ᶠ X : ℕ in atTop,
      (tupleWidth (h X) : ℝ) ≤ pintzWindow * Real.log (X : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X),
      n ≡ movingResidue h X [MOD wheel X] ∧
      ∃ i j : Fin 10000, h X i < h X j ∧
        (n + h X i).Prime ∧ (n + h X j).Prime ∧
        ∀ r : ℕ, n + h X i < r → r < n + h X j → ¬ r.Prime :=
  eventually_consecutive_of_short_separated pintzWindow pintzWindow_pos
    pintzWindow_budget h hsep hinj hadm hwidth

#print axioms eventually_short_width_bounds
#print axioms eventually_consecutive_of_short_separated
#print axioms eventually_consecutive_of_pintz_window

end Maynard.MovingConsecutive
