import Submission.E101.Stationary.CrossGeometry

/-! # Change of variables from two free offsets to a crossing

For fixed speeds, first subtract `H`, then divide by `v-w`, swap the axes,
and translate the height by `v*t`. Only the division changes area. Tonelli
performs this calculation on the fibers; there is no density assumption on speeds.
-/

namespace E101.Stationary
open MeasureTheory Measure Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Lebesgue change of variables (including the absolute Jacobian). -/
theorem crossPoint_volume {v w : ℝ} (hne : v ≠ w) :
    MeasurePreserving (fun p : CrossPlane => crossPoint v w p.1 p.2) volume (ENNReal.ofReal |v-w| • volume) := by
  let c := ENNReal.ofReal |v-w|
  have divMp : MeasurePreserving (fun y : ℝ => y / (v-w)) volume (c • volume) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [div_eq_mul_inv, inv_inv, c] using Real.map_volume_mul_right (inv_ne_zero (sub_ne_zero.mpr hne))
  have first := (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun h h' : ℝ => (h'-h)/(v-w))
    (by fun_prop) (ae_of_all _ fun h => (divMp.comp (measurePreserving_sub_right volume h)).map_eq)
  have last := (MeasurePreserving.id (c • (volume : Measure ℝ))).skew_product (g := fun t h : ℝ => h + v*t)
    (by fun_prop) (ae_of_all _ fun t => (measurePreserving_add_right volume (v*t)).map_eq)
  have H := last.comp (measurePreserving_swap.comp first)
  rw [prod_smul_left] at H
  exact H

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {v : A → ℝ} {w : B → ℝ}

def crossJac (v : A → ℝ) (w : B → ℝ) (z : A × B) : ℝ≥0∞ := ENNReal.ofReal |v z.1 - w z.2|

@[fun_prop] theorem measurable_crossJac (hv : Measurable v) (hw : Measurable w) : Measurable (crossJac v w) := by
  unfold crossJac; fun_prop

/-- Mark law with its Jacobian, **not normalized**. -/
def crossIntensity (v : A → ℝ) (w : B → ℝ) (ρ : Measure A) (σ : Measure B) : Measure (A × B) :=
  (ρ.prod σ).withDensity (crossJac v w)

theorem finite_crossIntensity (hv : ∀ a, |v a| ≤ 1) (hw : ∀ b, |w b| ≤ 1)
    (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] : IsFiniteMeasure (crossIntensity v w ρ σ) := by
  constructor
  rw [crossIntensity, withDensity_apply _ MeasurableSet.univ, restrict_univ]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal 2) (fun p => ENNReal.ofReal_le_ofReal ?_)).trans_lt ?_
  · calc |v p.1 - w p.2| ≤ |v p.1| + |w p.2| := abs_sub ..
         _ ≤ 2 := by linarith [hv p.1, hw p.2]
  · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem split_wires (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ]
    {f : WirePairs A B → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂(volume.prod ρ).prod (volume.prod σ)) =
    ∫⁻ a, ∫⁻ b, ∫⁻ p : CrossPlane, f ((p.1,a),(p.2,b)) ∂volume ∂σ ∂ρ := by
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod_symm _ hf.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr; intro a
  have hi (u : ℝ) := lintegral_prod_symm' (μ := volume) (ν := σ) (fun z : ℝ × B => f ((u,a),z))
    (hf.comp measurable_prodMk_left)
  simp_rw [hi]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr; intro b
    exact (lintegral_prod _ (by fun_prop : AEMeasurable (fun p : CrossPlane => f ((p.1,a),(p.2,b))) _)).symm
  · apply Measurable.aemeasurable
    exact Measurable.lintegral_prod_right' (f := fun p : (ℝ × B) × ℝ => f ((p.1.1,a),(p.2,p.1.2))) (by fun_prop)

/-- Full marked identity for product offset limits, on the entire plane. -/
theorem crossing_lebesgue (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w)
    (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ] :
    crossing v w (volume.prod ρ) (volume.prod σ) = volume.prod (crossIntensity v w ρ σ) := by
  apply Measure.ext_of_lintegral; intro f hf
  rw [crossing, lintegral_map hf (measurable_crossMap hv hw), split_wires ρ σ (f := fun p => f (crossMap v w p)) (hf.comp (measurable_crossMap hv hw)),
    crossIntensity, lintegral_prod_symm _ hf.aemeasurable, lintegral_withDensity_eq_lintegral_mul _
      (measurable_crossJac hv hw) hf.lintegral_prod_left', lintegral_prod _ (by fun_prop)]
  apply lintegral_congr; intro a; apply lintegral_congr; intro b
  simpa only [lintegral_smul_measure, smul_eq_mul, Pi.mul_apply, Function.comp_apply, id_eq, crossJac, crossMap] using
    (crossPoint_volume (sep a b)).lintegral_comp (f := fun q => f (q,a,b)) (hf.comp (measurable_id.prodMk (measurable_const (a := (a,b)))))

end
end E101.Stationary
