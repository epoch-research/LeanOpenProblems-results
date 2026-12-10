import Submission.HN.P6Aux.CurveWeak

/-! Glue the moving-input estimate to any fixed-input cylinder limit. -/
noncomputable section
namespace HNCircleKernel
open MeasureTheory Filter Metric Set HNProfile HNPolarBound
open scoped Topology

theorem MassTest.integrable {R a} (h : MassTest R a) : Integrable a := by
  have hi : Integrable a (disk R) := Integrable.of_bound h.meas.aestronglyMeasurable 1
    (.of_forall h.diskTest.bdd)
  exact IntegrableOn.integrable_of_ae_notMem_eq_zero (s := closedBall (0 : ℂ) R) hi
    (.of_forall fun z hz ↦ h.vanishes z (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)))

private theorem int_output {R a} (h : MassTest R a) (ε L : ℝ) :
    Integrable (fun p ↦ circ ε a (q ε p)) (cylinder L) :=
  Integrable.of_bound ((measurable_circ ε h.meas).comp (measurable_q ε)).aestronglyMeasurable
    (‖ε⁻¹‖ * m.real univ) (.of_forall fun p ↦ h.diskTest.bdd_circ ε (q ε p))

/-- A fixed-input limit for `f` gives the same limit for a weakly convergent sequence `fn`. -/
theorem tendsto_output_of_fixed {R L : ℝ} (hL : 0 ≤ L) {fn : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝[>] 0)) (hfn : ∀ n, MassTest R (fn n))
    (hf : MassTest R f) (ht : Tests (disk R) fn f) {F : ℝ × ℝ → ℝ}
    (hi : Integrable F (cylinder L))
    (hlim : Tendsto (fun n ↦ ∫ p, |circ (e n) f (q (e n) p) - F p| ∂cylinder L) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p, |circ (e n) (fn n) (q (e n) p) - F p| ∂cylinder L) atTop (𝓝 0) := by
  have hsum := (tendsto_zero_error hL he hfn hf ht).add hlim
  rw [add_zero] at hsum
  apply squeeze_zero (fun n ↦ integral_nonneg fun p ↦ abs_nonneg _) _ hsum
  intro n
  let A := fun p ↦ circ (e n) (fn n) (q (e n) p)
  let B := fun p ↦ circ (e n) f (q (e n) p)
  have hA := int_output (hfn n) (e n) L
  have hB := int_output hf (e n) L
  have hAB : Integrable (fun p ↦ |A p - B p|) (cylinder L) := (hA.sub hB).abs
  have hBF : Integrable (fun p ↦ |B p - F p|) (cylinder L) := (hB.sub hi).abs
  calc
    _ ≤ ∫ p, |A p - B p| + |B p - F p| ∂cylinder L :=
      integral_mono (hA.sub hi).abs (hAB.add hBF) (fun p ↦ abs_sub_le (A p) (B p) (F p))
    _ = _ := integral_add hAB hBF

end HNCircleKernel
