import Submission.Maynard.PrimeSliceComparison
import Submission.Maynard.SmoothIntegration

/-!
# Fubini identity for the principal prime slice

The mixed `(m+2)`-dimensional box integral arising from the squared
coordinate slice is exactly the usual Maynard `J` functional.  The proof
uses a measure-preserving coordinate permutation, Fubini, and the nullity
of interval endpoints; it applies to every bounded continuous test.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology ENNReal BoundedContinuousFunction

namespace Maynard.PrimeSliceIntegral

open Maynard.PrimeSliceBox Maynard.PrimeSliceComparison Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.SmoothIntegration Maynard.WheelEmpirical
open Maynard.WheelProductLimit Maynard.GrowingWheel
open GPY.Bridge GPY.DivisorHarmonic GPY.ScaleBounds

/-- Lebesgue measure on the closed unit interval. -/
noncomputable def intervalMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc 0 1)

/-- Lebesgue measure on a finite unit cube. -/
noncomputable def cubeMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  (volume : Measure (Fin m → ℝ)).restrict (cube m)

noncomputable instance intervalMeasure_probability : IsProbabilityMeasure intervalMeasure := by
  change IsProbabilityMeasure ((uniform01 : ProbabilityMeasure ℝ) : Measure ℝ)
  infer_instance

noncomputable instance cubeMeasure_finite (m : ℕ) : IsFiniteMeasure (cubeMeasure m) := by
  unfold cubeMeasure
  infer_instance

/-- Cube measure is the finite product of unit-interval measures. -/
theorem cubeMeasure_eq_pi (m : ℕ) :
    cubeMeasure m = Measure.pi (fun _ : Fin m => intervalMeasure) := by
  have h := uniform01_pi_eq_cube m
  rw [ProbabilityMeasure.toMeasure_pi] at h
  exact h.symm

/-- Inserting the first coordinate preserves the corresponding product
probability measures. -/
theorem measurePreserving_cons (m : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => Fin.cons p.1 p.2)
      (intervalMeasure.prod (cubeMeasure m)) (cubeMeasure (m + 1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => intervalMeasure) 0).symm e
  have h' : MeasurePreserving e.symm (intervalMeasure.prod (cubeMeasure m)) (cubeMeasure (m + 1)) := by
    rw [cubeMeasure_eq_pi, cubeMeasure_eq_pi]
    exact h
  have heq : (fun p : ℝ × (Fin m → ℝ) => Fin.cons p.1 p.2) = e.symm := by
    funext p j
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero]
  rw [heq]
  exact h'

/-- Coordinate permutation grouping the two selected coordinates after the
remaining vector. -/
noncomputable def sliceBoxEquiv (m : ℕ) :
    ((Fin m → ℝ) × (ℝ × ℝ)) ≃ᵐ (Fin (m + 2) → ℝ) :=
  ((MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0).symm

theorem sliceBoxEquiv_apply (m : ℕ) (p : (Fin m → ℝ) × (ℝ × ℝ)) :
    sliceBoxEquiv m p = Fin.cons p.2.1 (Fin.cons p.2.2 p.1) := by
  funext j
  change (0 : Fin (m + 2)).insertNth (α := fun _ => ℝ) p.2.1
      ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) p.2.2 p.1) j = _
  simp [Fin.insertNth_zero]

/-- Grouping the two selected coordinates is measure preserving. -/
theorem measurePreserving_sliceBoxEquiv (m : ℕ) :
    MeasurePreserving (sliceBoxEquiv m)
      ((cubeMeasure m).prod (intervalMeasure.prod intervalMeasure)) (cubeMeasure (m + 2)) := by
  let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0).symm
  have h₁ : MeasurePreserving e₁ (intervalMeasure.prod (cubeMeasure m)) (cubeMeasure (m + 1)) := by
    have h := measurePreserving_cons m
    have heq : (fun p : ℝ × (Fin m → ℝ) => Fin.cons p.1 p.2) = e₁ := by
      funext p j
      simp [e₁, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero]
    rw [heq] at h
    exact h
  have h₂ : MeasurePreserving e₂ (intervalMeasure.prod (cubeMeasure (m + 1)))
      (cubeMeasure (m + 2)) := by
    have h := measurePreserving_cons (m + 1)
    have heq : (fun p : ℝ × (Fin (m + 1) → ℝ) => Fin.cons p.1 p.2) = e₂ := by
      funext p j
      simp [e₂, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero]
    rw [heq] at h
    exact h
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm :
      ((Fin m → ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (Fin m → ℝ)))
      ((cubeMeasure m).prod (intervalMeasure.prod intervalMeasure))
      ((intervalMeasure.prod intervalMeasure).prod (cubeMeasure m)) :=
    Measure.measurePreserving_swap
  have hassoc := measurePreserving_prodAssoc intervalMeasure intervalMeasure (cubeMeasure m)
  have hprod := (MeasurePreserving.id intervalMeasure).prod h₁
  have hcomp := h₂.comp (hprod.comp (hassoc.comp hswap))
  change MeasurePreserving (sliceBoxEquiv m) _ _
  convert hcomp using 1
  funext p
  rfl

/-- The mixed cube integral is precisely the squared coordinate-slice
functional from the Maynard variational problem. -/
theorem integral_sliceTest_eq_unitSliceJ {m : ℕ} (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ) :
    (∫ z in cube (m + 2), sliceTest i F z) = unitSliceJ m F i := by
  let e := sliceBoxEquiv m
  let μ := cubeMeasure m
  let ν := intervalMeasure
  let H : (Fin m → ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    F (i.insertNth p.2.1 p.1) * F (i.insertNth p.2.2 p.1)
  have heq : (fun p => sliceTest i F (e p)) = H := by
    funext p
    simp [e, sliceBoxEquiv_apply, sliceTest, H]
  have hint : Integrable H (μ.prod (ν.prod ν)) := by
    have hbase : Integrable (sliceTest i F) (cubeMeasure (m + 2)) := by
      exact (sliceTestBCF i F).integrable _
    have h := ((measurePreserving_sliceBoxEquiv m).integrable_comp_emb e.measurableEmbedding).2 hbase
    simpa only [Function.comp_def, heq, μ, ν, e] using h
  calc
    _ = ∫ p, H p ∂(μ.prod (ν.prod ν)) := by
      have h := (measurePreserving_sliceBoxEquiv m).integral_comp' (sliceTest i F)
      rw [heq] at h
      exact h.symm
    _ = ∫ x, ∫ p : ℝ × ℝ,
        F (i.insertNth p.1 x) * F (i.insertNth p.2 x) ∂(ν.prod ν) ∂μ := by
      exact integral_prod H hint
    _ = ∫ x, (∫ t, F (i.insertNth t x) ∂ν) * (∫ t, F (i.insertNth t x) ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact integral_prod_mul (fun t : ℝ => F (i.insertNth t x))
        (fun t : ℝ => F (i.insertNth t x))
    _ = unitSliceJ m F i := by
      unfold unitSliceJ
      change (∫ x in cube m,
          (∫ t in Set.Icc (0 : ℝ) 1, F (i.insertNth t x)) *
            (∫ t in Set.Icc (0 : ℝ) 1, F (i.insertNth t x))) = _
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      ring

/-- The principal prime diagonal has the standard Maynard squared-slice
limit, with no unproved arithmetic hypothesis. -/
theorem tendsto_principalPrimeDiagonal (m : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ =>
      Maynard.PrimeSliceDiagonal.principalPrimeDiagonal (level δ X) (wheel X)
        (Maynard.CoefficientSupport.validVectors (m + 1) (level δ X) (wheel X))
        (Maynard.CoefficientSupport.sampledY (level δ X) F) i /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) *
        logScale (level δ X) ^ (m + 2))) atTop (𝓝 (unitSliceJ m F i)) := by
  rw [← integral_sliceTest_eq_unitSliceJ i F]
  exact tendsto_principalPrimeDiagonal_boxIntegral m δ hδ i F hF hsupp

#print axioms cubeMeasure_eq_pi
#print axioms measurePreserving_sliceBoxEquiv
#print axioms integral_sliceTest_eq_unitSliceJ
#print axioms tendsto_principalPrimeDiagonal

end Maynard.PrimeSliceIntegral
