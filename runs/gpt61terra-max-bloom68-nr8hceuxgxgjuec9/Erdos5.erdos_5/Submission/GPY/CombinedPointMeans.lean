import Submission.GPY.CombinedMoments
import Submission.GPY.UniformAveraging
import Submission.GPY.LocalGallagher

/-!
# Gallagher averaging for combined local weights

The proved uniform local evaluations for finite high-smoothing combinations,
together with the verified Gallagher singular-series theorem, give the three
normalized point-mean limits unconditionally.  In particular the
outside-shift contribution has the essential additional window factor.
-/

open Filter Real Finset
open scoped Topology BigOperators
set_option maxHeartbeats 8000000
namespace GPY.CombinedPointMeans
open GPY.Bridge GPY.MomentComponents GPY.ScaleBounds GPY.TupleShiftSets GPY.LocalScaling
open GPY.SingularConvergence GPY.GallagherLower GPY.GallagherAddShift GPY.UniformAveraging
open GPY.LogWindowBounds GPY.LocalUniformInput GPY.CombinedLocal GPY.MixedCombination
open GPY.RootDensity GPY.ScaledEulerPointwise GPY.HighSmoothTail GPY.MellinTails GPY.LocalGallagher

/-- The normalized local point means for the finite combination. -/
noncomputable def combinedPointMassMean (H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ S ∈ tupleWindow H k, combinedPoint R k k S (massDensity S) I degree c) / (H : ℝ) ^ k

noncomputable def combinedPointInsideMean (H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ sh ∈ insidePairs H k,
    combinedPoint R k (k - 1) sh.1 (primeDensity sh.1 sh.2) I degree c) / (H : ℝ) ^ k

noncomputable def combinedPointOutsideMean (H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ sh ∈ outsidePairs H k,
    combinedPoint R k k sh.1 (primeDensity sh.1 sh.2) I degree c) / (H : ℝ) ^ (k + 1)

/-- Generic ideal singular-series means for arbitrary real constants. -/
theorem combined_mass_ideal_mean_eq (H k : ℕ) (C : ℝ) :
    (∑ S ∈ tupleWindow H k, C * singularSeries S) / (H : ℝ) ^ k =
      C * singularSubsetMean H k := by
  unfold singularSubsetMean tupleWindow
  rw [← Finset.mul_sum]
  ring

theorem combined_inside_ideal_mean_eq (H k : ℕ) (C : ℝ) :
    (∑ sh ∈ insidePairs H k, C * singularSeries sh.1) / (H : ℝ) ^ k =
      ((k : ℝ) * C) * singularSubsetMean H k := by
  rw [sum_insidePairs_eq]
  have hsum : (∑ S ∈ tupleWindow H k, ∑ _h ∈ S, C * singularSeries S) =
      ((k : ℝ) * C) * ∑ S ∈ tupleWindow H k, singularSeries S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simp [hc, mul_assoc]
  rw [hsum]
  unfold singularSubsetMean tupleWindow
  ring

theorem combined_outside_ideal_mean_eq (H k : ℕ) (C : ℝ) :
    (∑ sh ∈ outsidePairs H k, C * singularSeries (insert sh.2 sh.1)) / (H : ℝ) ^ (k + 1) =
      C * outsideSingularMean H k := by
  rw [sum_outsidePairs_eq]
  unfold outsideSingularMean tupleWindow
  simp_rw [← Finset.mul_sum]
  ring

/-- The combined point-mass mean converges to its mixed constant divided by
`k!`. -/
theorem tendsto_combinedPointMassMean (eta δ : ℝ) (heta : 0 < eta) (hδq : δ < 1 / 4)
    (k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i) :
    Tendsto (fun X : ℕ => combinedPointMassMean (window eta X) (level δ X) k I degree c)
      atTop (𝓝 (combinedConstant k k I degree c / (k.factorial : ℝ))) := by
  classical
  let H : ℕ → ℕ := window eta
  let R : ℕ → ℕ := level δ
  let P : ℕ → Finset (Finset ℕ) := fun X => tupleWindow (H X) k
  let D : ℕ → ℝ := fun X => (H X : ℝ) ^ k
  let C : ℝ := combinedConstant k k I degree c
  let f : ℕ → Finset ℕ → ℝ := fun X S => combinedPoint (R X) k k S (massDensity S) I degree c
  let g : ℕ → Finset ℕ → ℝ := fun _ S => C * singularSeries S
  have hD : ∀ᶠ X : ℕ in atTop, 0 < D X := eventually_window_pow_pos eta heta k
  have hcard : ∀ᶠ X : ℕ in atTop, ((P X).card : ℝ) ≤ (1 : ℝ) * D X := by
    filter_upwards [] with X
    have h := GPY.MassRemainder.card_window_subsets_le (H X) k
    have h' : ((P X).card : ℝ) ≤ (H X : ℝ) ^ k := by exact_mod_cast h
    simpa [D] using h'
  have hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ S ∈ P X, |f X S - g X S| ≤ ε := by
    intro ε hε
    obtain ⟨A, hA, hwin⟩ := eventually_window_le_log_level eta δ heta hδq
    have hR := (tendsto_level_atTop δ hδq).eventually
      (combined_mass_evaluation k I degree c hdegree A hA.le ε hε)
    filter_upwards [hR, hwin] with X hRX hHX
    exact hRX (H X) hHX
  have herr := tendsto_normalized_uniform_difference P D f g 1 (by norm_num) hD hcard hpoint
  have hideal : Tendsto (fun X : ℕ => (∑ S ∈ P X, g X S) / D X)
      atTop (𝓝 (C / (k.factorial : ℝ))) := by
    have h := (tendsto_singularSubsetMean_window eta heta k).const_mul C
    have heq : ∀ X : ℕ, (∑ S ∈ P X, g X S) / D X = C * singularSubsetMean (H X) k := by
      intro X
      exact combined_mass_ideal_mean_eq (H X) k C
    simpa only [heq, H, div_eq_mul_inv, one_mul] using h
  have h := herr.add hideal
  simpa only [zero_add, sub_add_cancel, P, D, f, combinedPointMassMean, H, R] using h

/-- The inside-shift point mean converges to `k` times the mixed inside
constant divided by `k!`. -/
theorem tendsto_combinedPointInsideMean (eta δ : ℝ) (heta : 0 < eta) (hδq : δ < 1 / 4)
    (k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i) :
    Tendsto (fun X : ℕ => combinedPointInsideMean (window eta X) (level δ X) k I degree c)
      atTop (𝓝 (((k : ℝ) * combinedConstant k (k - 1) I degree c) / (k.factorial : ℝ))) := by
  classical
  let H : ℕ → ℕ := window eta
  let R : ℕ → ℕ := level δ
  let P : ℕ → Finset (Finset ℕ × ℕ) := fun X => insidePairs (H X) k
  let D : ℕ → ℝ := fun X => (H X : ℝ) ^ k
  let C : ℝ := combinedConstant k (k - 1) I degree c
  let f : ℕ → (Finset ℕ × ℕ) → ℝ := fun X sh =>
    combinedPoint (R X) k (k - 1) sh.1 (primeDensity sh.1 sh.2) I degree c
  let g : ℕ → (Finset ℕ × ℕ) → ℝ := fun _ sh => C * singularSeries sh.1
  have hD : ∀ᶠ X : ℕ in atTop, 0 < D X := eventually_window_pow_pos eta heta k
  have hcard : ∀ᶠ X : ℕ in atTop, ((P X).card : ℝ) ≤ (k : ℝ) * D X := by
    filter_upwards [] with X
    exact card_insidePairs_le (H X) k
  have hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ sh ∈ P X, |f X sh - g X sh| ≤ ε := by
    intro ε hε
    obtain ⟨A, hA, hwin⟩ := eventually_window_le_log_level eta δ heta hδq
    have hR := (tendsto_level_atTop δ hδq).eventually
      (combined_prime_evaluation k I degree c hdegree A hA.le ε hε)
    filter_upwards [hR, hwin] with X hRX hHX
    intro sh hsh
    have hpair := Finset.mem_filter.mp hsh
    have hprod := Finset.mem_product.mp hpair.1
    have hc : sh.1.card = k := (Finset.mem_powersetCard.mp hprod.1).2
    have hh : sh.2 ≤ H X := (Finset.mem_Icc.mp hprod.2).2
    have h := hRX (H X) hHX sh.1 hprod.1 sh.2 hh
    rw [degree_inside sh.1 hpair.2, hc, Finset.insert_eq_of_mem hpair.2] at h
    exact h
  have herr := tendsto_normalized_uniform_difference P D f g (k : ℝ)
    (Nat.cast_nonneg k) hD hcard hpoint
  have hideal : Tendsto (fun X : ℕ => (∑ sh ∈ P X, g X sh) / D X)
      atTop (𝓝 (((k : ℝ) * C) / (k.factorial : ℝ))) := by
    have h := (tendsto_singularSubsetMean_window eta heta k).const_mul ((k : ℝ) * C)
    have heq : ∀ X : ℕ, (∑ sh ∈ P X, g X sh) / D X =
        ((k : ℝ) * C) * singularSubsetMean (H X) k := by
      intro X
      exact combined_inside_ideal_mean_eq (H X) k C
    simpa only [heq, H, div_eq_mul_inv, one_mul] using h
  have h := herr.add hideal
  simpa only [zero_add, sub_add_cancel, P, D, f, combinedPointInsideMean, H, R] using h

/-- The outside-shift point mean converges to the mixed mass constant divided
by `k!`, including the essential outside-window factor. -/
theorem tendsto_combinedPointOutsideMean (eta δ : ℝ) (heta : 0 < eta) (hδq : δ < 1 / 4)
    (k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ)
    (hdegree : ∀ i ∈ I, smoothThreshold k ≤ degree i) :
    Tendsto (fun X : ℕ => combinedPointOutsideMean (window eta X) (level δ X) k I degree c)
      atTop (𝓝 (combinedConstant k k I degree c / (k.factorial : ℝ))) := by
  classical
  let H : ℕ → ℕ := window eta
  let R : ℕ → ℕ := level δ
  let P : ℕ → Finset (Finset ℕ × ℕ) := fun X => outsidePairs (H X) k
  let D : ℕ → ℝ := fun X => (H X : ℝ) ^ (k + 1)
  let C : ℝ := combinedConstant k k I degree c
  let f : ℕ → (Finset ℕ × ℕ) → ℝ := fun X sh =>
    combinedPoint (R X) k k sh.1 (primeDensity sh.1 sh.2) I degree c
  let g : ℕ → (Finset ℕ × ℕ) → ℝ := fun _ sh => C * singularSeries (insert sh.2 sh.1)
  have hD : ∀ᶠ X : ℕ in atTop, 0 < D X := eventually_window_pow_pos eta heta (k + 1)
  have hcard : ∀ᶠ X : ℕ in atTop, ((P X).card : ℝ) ≤ (1 : ℝ) * D X := by
    filter_upwards [] with X
    simpa [D] using card_outsidePairs_le (H X) k
  have hpoint : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ sh ∈ P X, |f X sh - g X sh| ≤ ε := by
    intro ε hε
    obtain ⟨A, hA, hwin⟩ := eventually_window_le_log_level eta δ heta hδq
    have hR := (tendsto_level_atTop δ hδq).eventually
      (combined_prime_evaluation k I degree c hdegree A hA.le ε hε)
    filter_upwards [hR, hwin] with X hRX hHX
    intro sh hsh
    have hpair := Finset.mem_filter.mp hsh
    have hprod := Finset.mem_product.mp hpair.1
    have hc : sh.1.card = k := (Finset.mem_powersetCard.mp hprod.1).2
    have hh : sh.2 ≤ H X := (Finset.mem_Icc.mp hprod.2).2
    have h := hRX (H X) hHX sh.1 hprod.1 sh.2 hh
    rw [degree_outside sh.1 hpair.2, hc] at h
    exact h
  have herr := tendsto_normalized_uniform_difference P D f g 1 (by norm_num) hD hcard hpoint
  have hideal : Tendsto (fun X : ℕ => (∑ sh ∈ P X, g X sh) / D X)
      atTop (𝓝 (C / (k.factorial : ℝ))) := by
    have h := (tendsto_outsideSingularMean_window eta heta k).const_mul C
    have heq : ∀ X : ℕ, (∑ sh ∈ P X, g X sh) / D X = C * outsideSingularMean (H X) k := by
      intro X
      exact combined_outside_ideal_mean_eq (H X) k C
    simpa only [heq, H, div_eq_mul_inv, one_mul] using h
  have h := herr.add hideal
  simpa only [zero_add, sub_add_cancel, P, D, f, combinedPointOutsideMean, H, R] using h

#print axioms combined_mass_ideal_mean_eq
#print axioms combined_inside_ideal_mean_eq
#print axioms combined_outside_ideal_mean_eq
#print axioms tendsto_combinedPointMassMean
#print axioms tendsto_combinedPointInsideMean
#print axioms tendsto_combinedPointOutsideMean
end GPY.CombinedPointMeans
