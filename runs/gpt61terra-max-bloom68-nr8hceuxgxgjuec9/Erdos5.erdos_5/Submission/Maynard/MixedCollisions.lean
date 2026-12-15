import Submission.Maynard.MixedWheelProductLimit
import Submission.Maynard.IndependentCollisions

/-!
# Squarefree collisions for heterogeneous divisor weights

A fixed collection of independent coordinates may carry either the
reciprocal-totient wheel weight or the effective prime-slice weight.  For
an even wheel, the latter dominates the former, and their total normalized
masses have the same limit.  Consequently the weight of vectors whose
coordinate product is not squarefree is negligible on the natural
multi-dimensional wheel scale.
-/

open Filter Finset Real Classical
open scoped BigOperators Topology

namespace Maynard.MixedCollisions

open Maynard.CollisionBudget Maynard.IndependentCollisions Maynard.PrimeEffectiveWeight
open Maynard.MixedWheelProductLimit Maynard.GrowingWheel Maynard.WheelRatio
open GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput GPY.DivisorHarmonic

/-- Product of the selected one-dimensional wheel weights. -/
noncomputable def vectorMixedWeight {k : ℕ} (kind : Fin k → Bool) (W : ℕ)
    (u : Fin k → ℕ) : ℝ := ∏ i : Fin k, mixedWeight kind W i (u i)

theorem vectorMixedWeight_nonneg {k : ℕ} (kind : Fin k → Bool) (W : ℕ)
    (u : Fin k → ℕ) : 0 ≤ vectorMixedWeight kind W u :=
  Finset.prod_nonneg (fun i _ => mixedWeight_nonneg kind W i (u i))

/-- Total mixed weight of box vectors with nonsquarefree product. -/
noncomputable def badMixedMass (k W R : ℕ) (kind : Fin k → Bool) : ℝ :=
  ∑ u ∈ boxTuples k R,
    if Squarefree (∏ i, u i) then 0 else vectorMixedWeight kind W u

theorem badMixedMass_nonneg (k W R : ℕ) (kind : Fin k → Bool) :
    0 ≤ badMixedMass k W R kind := by
  unfold badMixedMass
  apply Finset.sum_nonneg
  intro u hu
  split_ifs
  · norm_num
  · exact vectorMixedWeight_nonneg kind W u

theorem harmonicWeight_le_mixedWeight {k W : ℕ} (hW : 2 ∣ W)
    (kind : Fin k → Bool) (i : Fin k) (n : ℕ) :
    harmonicWeight W n ≤ mixedWeight kind W i n := by
  unfold mixedWeight
  split_ifs
  · exact harmonicWeight_le_effectiveWeight hW
  · rfl

theorem vectorHarmonicWeight_le_mixed {k W : ℕ} (hW : 2 ∣ W)
    (kind : Fin k → Bool) (u : Fin k → ℕ) :
    vectorHarmonicWeight W u ≤ vectorMixedWeight kind W u := by
  unfold vectorHarmonicWeight vectorMixedWeight
  apply Finset.prod_le_prod
  · intro i hi
    exact harmonicWeight_nonneg W (u i)
  · intro i hi
    exact harmonicWeight_le_mixedWeight hW kind i (u i)

/-- The unrestricted mixed box mass factors into scalar masses. -/
theorem sum_vectorMixedWeight (k W R : ℕ) (kind : Fin k → Bool) :
    (∑ u ∈ boxTuples k R, vectorMixedWeight kind W u) =
      ∏ i : Fin k, mixedSum kind W R i := by
  unfold vectorMixedWeight mixedSum boxTuples
  exact Finset.sum_prod_piFinset (Finset.Icc 1 R) (mixedWeight kind W)

theorem sum_vectorHarmonicWeight (k W R : ℕ) :
    (∑ u ∈ boxTuples k R, vectorHarmonicWeight W u) = harmonicSum W R ^ k := by
  unfold vectorHarmonicWeight harmonicSum boxTuples
  rw [Finset.sum_prod_piFinset]
  simp

/-- The mixed bad mass is bounded by the harmonic bad mass plus the
excess of the total mixed mass over the total harmonic mass. -/
theorem badMixedMass_le {k W R : ℕ} (hW : 2 ∣ W) (kind : Fin k → Bool) :
    badMixedMass k W R kind ≤ badSquarefreeMass k W R +
      ((∏ i : Fin k, mixedSum kind W R i) - harmonicSum W R ^ k) := by
  have hpoint (u : Fin k → ℕ) :
      (if Squarefree (∏ i, u i) then 0 else vectorMixedWeight kind W u) ≤
        (if Squarefree (∏ i, u i) then 0 else vectorHarmonicWeight W u) +
          (vectorMixedWeight kind W u - vectorHarmonicWeight W u) := by
    have hle := vectorHarmonicWeight_le_mixed hW kind u
    by_cases hs : Squarefree (∏ i, u i) <;> simp [hs] <;> linarith
  calc
    badMixedMass k W R kind ≤ ∑ u ∈ boxTuples k R,
        ((if Squarefree (∏ i, u i) then 0 else vectorHarmonicWeight W u) +
          (vectorMixedWeight kind W u - vectorHarmonicWeight W u)) :=
      Finset.sum_le_sum (fun u hu => hpoint u)
    _ = badSquarefreeMass k W R +
        ((∏ i : Fin k, mixedSum kind W R i) - harmonicSum W R ^ k) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_vectorMixedWeight, sum_vectorHarmonicWeight]
      rfl

/-- The normalized total mixed box mass tends to one. -/
theorem tendsto_mixed_total_relative (k : ℕ) (kind : Fin k → Bool)
    (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => (∏ i : Fin k, mixedSum kind (wheel X) (level δ X) i) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 1) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin k))
    (fun i hi => tendsto_mixedSum_density_normalized kind i δ hδ)
  have h' : Tendsto (fun X : ℕ => ∏ i : Fin k,
      mixedSum kind (wheel X) (level δ X) i /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)))
      atTop (𝓝 1) := by simpa using h
  apply h'.congr'
  filter_upwards [] with X
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

/-- The normalized weight of all nonsquarefree mixed box samples tends to
zero for the explicit growing wheel and every fixed-power level. -/
theorem tendsto_badMixedMass_relative (k : ℕ) (kind : Fin k → Bool)
    (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => badMixedMass k (wheel X) (level δ X) kind /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 0) := by
  let den : ℕ → ℝ := fun X =>
    (((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k
  have hden (X : ℕ) : 0 < den X := by
    have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
    have hφ : (0 : ℝ) < (wheel X).totient := by
      exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
    have hL : 0 < logScale (level δ X) := by have := logScale_ge_one (level δ X); linarith
    dsimp [den]
    positivity
  have hbad := tendsto_badSquarefreeMass_relative k (level δ)
  have hmix := tendsto_mixed_total_relative k kind δ hδ
  have hharm := tendsto_mixed_total_relative k (fun _ => false) δ hδ
  have hharm' : Tendsto (fun X : ℕ => harmonicSum (wheel X) (level δ X) ^ k / den X)
      atTop (𝓝 1) := by
    simpa [den, mixedSum, mixedWeight, harmonicSum] using hharm
  have hupper : Tendsto (fun X : ℕ => badSquarefreeMass k (wheel X) (level δ X) / den X +
      ((∏ i : Fin k, mixedSum kind (wheel X) (level δ X) i) / den X -
        harmonicSum (wheel X) (level δ X) ^ k / den X)) atTop (𝓝 0) := by
    have h := hbad.add (hmix.sub hharm')
    simpa [den] using h
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [] with X
    exact div_nonneg (badMixedMass_nonneg k (wheel X) (level δ X) kind) (hden X).le
  · filter_upwards [tendsto_wheelDepth.eventually_ge_atTop 2] with X hdepth
    have hW2 : 2 ∣ wheel X :=
      primorial_contains_small_primes (wheelDepth X) 2 (by norm_num) hdepth
    have hbound := badMixedMass_le (R := level δ X) hW2 kind
    have hdiv := div_le_div_of_nonneg_right hbound (hden X).le
    simpa only [add_div, sub_div, den] using hdiv

#print axioms badMixedMass_le
#print axioms tendsto_mixed_total_relative
#print axioms tendsto_badMixedMass_relative

end Maynard.MixedCollisions
