import FormalConjecturesUtil

/-! Exact finite product-site expectation and weighted event formulas. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66

open MeasureTheory
open scoped BigOperators

section marginals

variable {H G : Type*} [Fintype H] [Fintype G]
variable {X : H → Type*} {Y : G → Type*}
variable [∀ h, Fintype (X h)] [∀ h, MeasurableSpace (X h)]
variable [∀ h, MeasurableSingletonClass (X h)]
variable (μ : ∀ h, Measure (X h)) [∀ h, IsProbabilityMeasure (μ h)]

theorem pair_cond_transpose (K : (h : H) → (g : G) → X h → Y g → ℝ) (y : ∀ g, Y g) :
    (∑ h, ∫ x, ∑ g, K h g x (y g) ∂μ h) = ∑ g, ∑ h, ∫ x, K h g x (y g) ∂μ h := by
  simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  exact Finset.sum_comm

theorem pair_cond_pi (K : (h : H) → (g : G) → X h → Y g → ℝ) (y : ∀ g, Y g) :
    (∫ x, ∑ h, ∑ g, K h g (x h) (y g) ∂Measure.pi μ) = ∑ g, ∑ h, ∫ x, K h g x (y g) ∂μ h := by
  rw [← pair_cond_transpose μ K y, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  exact Finset.sum_congr rfl fun h _ ↦
    integral_comp_eval (f := fun a ↦ ∑ g, K h g a (y g)) (measurable_of_finite _).aestronglyMeasurable

variable [∀ g, Fintype (Y g)] [∀ g, MeasurableSpace (Y g)]
variable [∀ g, MeasurableSingletonClass (Y g)]
variable (ν : ∀ g, Measure (Y g)) [∀ g, IsProbabilityMeasure (ν g)]

theorem pair_one_pi (h : H) (g : G) (f : X h → Y g → ℝ) :
    (∫ z : (∀ i, X i) × (∀ j, Y j), f (z.1 h) (z.2 g)
      ∂(Measure.pi μ).prod (Measure.pi ν)) = ∫ x, ∫ y, f x y ∂ν g ∂μ h := by
  rw [integral_prod _ Integrable.of_finite]
  trans ∫ x, ∫ y, f (x h) y ∂ν g ∂Measure.pi μ
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦
      integral_comp_eval (μ := ν) (f := f (x h)) (measurable_of_finite _).aestronglyMeasurable
  · exact integral_comp_eval (μ := μ) (f := fun x ↦ ∫ y, f x y ∂ν g)
      (measurable_of_finite _).aestronglyMeasurable

theorem pair_total_pi (K : (h : H) → (g : G) → X h → Y g → ℝ) :
    (∫ z : (∀ h, X h) × (∀ g, Y g), ∑ h, ∑ g, K h g (z.1 h) (z.2 g)
      ∂(Measure.pi μ).prod (Measure.pi ν)) = ∑ h, ∑ g, ∫ x, ∫ y, K h g x y ∂ν g ∂μ h := by
  simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun g _ ↦ pair_one_pi μ ν h g _

theorem pair_total_cond_pi (K : (h : H) → (g : G) → X h → Y g → ℝ) :
    (∫ z : (∀ h, X h) × (∀ g, Y g), ∑ h, ∑ g, K h g (z.1 h) (z.2 g)
      ∂(Measure.pi μ).prod (Measure.pi ν)) =
        ∫ y, ∑ g, ∑ h, ∫ x, K h g x (y g) ∂μ h ∂Measure.pi ν := by
  rw [integral_prod_symm _ Integrable.of_finite]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ pair_cond_pi μ K y

theorem pair_total_pi_masses (K : (h : H) → (g : G) → X h → Y g → ℝ) :
    (∫ z : (∀ h, X h) × (∀ g, Y g), ∑ h, ∑ g, K h g (z.1 h) (z.2 g)
      ∂(Measure.pi μ).prod (Measure.pi ν)) =
        ∑ h, ∑ g, ∑ x, ∑ y, (μ h).real {x} * (ν g).real {y} * K h g x y := by
  rw [pair_total_pi]
  simp_rw [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem pair_one_event (h : H) (g : G) (s : Set (X h)) (t : Set (Y g)) :
    (∫ z : (∀ i, X i) × (∀ j, Y j), s.indicator 1 (z.1 h) * t.indicator 1 (z.2 g)
      ∂(Measure.pi μ).prod (Measure.pi ν)) = (μ h).real s * (ν g).real t := by
  rw [pair_one_pi μ ν h g (fun a b ↦ s.indicator 1 a * t.indicator 1 b)]
  simp_rw [integral_const_mul, integral_indicator_one (Set.toFinite t).measurableSet,
    integral_mul_const, integral_indicator_one (Set.toFinite s).measurableSet]

theorem pair_total_events {I : H → G → Type*} [∀ h g, Fintype (I h g)]
    (w : (h : H) → (g : G) → I h g → ℝ)
    (s : (h : H) → (g : G) → I h g → Set (X h))
    (t : (h : H) → (g : G) → I h g → Set (Y g)) :
    (∫ z : (∀ h, X h) × (∀ g, Y g),
      ∑ h, ∑ g, ∑ i, w h g i * ((s h g i).indicator 1 (z.1 h) * (t h g i).indicator 1 (z.2 g))
      ∂(Measure.pi μ).prod (Measure.pi ν)) =
        ∑ h, ∑ g, ∑ i, w h g i * ((μ h).real (s h g i) * (ν g).real (t h g i)) := by
  simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun g _ ↦
    Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).trans <| congrArg (w h g i * ·)
      (pair_one_event μ ν h g _ _)

end marginals

end Erdos66
