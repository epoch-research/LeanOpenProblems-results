import Submission.E101.Stationary.CrossGeometry

/-! # Finite-window weak-convergence tools (zero mass allowed)

The strip restrictions are finite measures, not probabilities. Normalize only
in the nonzero case. A null-frontier restriction is handled by first weighting
with the continuous test and then applying the scalar portmanteau theorem.
-/

namespace E101.Stationary.CrossWeakTools
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace X] [TopologicalSpace Y]
  [OpensMeasurableSpace X] [OpensMeasurableSpace Y]

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
private theorem inhabited_of_mass {m : FiniteMeasure X} (hm : m ≠ 0) : Nonempty X :=
  ⟨(nonempty_of_measure_ne_zero ((m.null_iff_toMeasure_null univ).not.mp (m.mass_nonzero_iff.mpr hm))).choose⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y] in
private theorem prod_normalized [Nonempty X] [Nonempty Y] (m : FiniteMeasure X) (n : FiniteMeasure Y) :
    m.prod n = (m.mass*n.mass) • (m.normalize.prod n.normalize).toFiniteMeasure := by
  have he (p : FiniteMeasure X) : (p : Measure X) = p.mass • (p.normalize : Measure X) :=
    congrArg FiniteMeasure.toMeasure p.self_eq_mass_smul_normalize
  have he' : (n : Measure Y) = n.mass • (n.normalize : Measure Y) :=
    congrArg FiniteMeasure.toMeasure n.self_eq_mass_smul_normalize
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_prod, he m, he', Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]; rfl

/-- Continuity of products of finite measures, including a vanishing factor. -/
theorem tendsto_prod [SecondCountableTopology X] [SecondCountableTopology Y]
    [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y] {M : ℕ → FiniteMeasure X} {N : ℕ → FiniteMeasure Y}
    {m : FiniteMeasure X} {n : FiniteMeasure Y} (hm : Tendsto M atTop (𝓝 m)) (hn : Tendsto N atTop (𝓝 n)) :
    Tendsto (fun k => (M k).prod (N k)) atTop (𝓝 (m.prod n)) := by
  have hmass := hm.mass.mul hn.mass
  rcases eq_or_ne (m.prod n) 0 with hz | nz
  · rw [hz]; apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simpa only [FiniteMeasure.mass_prod, ← FiniteMeasure.mass_prod m n, hz, FiniteMeasure.zero_mass] using hmass
  have mx : m ≠ 0 := fun e => nz (by simp [e])
  have ny : n ≠ 0 := fun e => nz (by simp [e])
  let _ := inhabited_of_mass mx; let _ := inhabited_of_mass ny
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (m.normalize,n.normalize)).comp
    ((FiniteMeasure.tendsto_normalize_of_tendsto hm mx).prodMk_nhds (FiniteMeasure.tendsto_normalize_of_tendsto hn ny))
  have hh := hmass.smul ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hp)
  simpa only [Function.comp_apply, ← prod_normalized] using hh

variable {M : ℕ → FiniteMeasure X} {m : FiniteMeasure X}

private theorem tendsto_mass_set [HasOuterApproxClosed X] (hm : Tendsto M atTop (𝓝 m)) {s : Set X}
    (hs : (m : Measure X) (frontier s) = 0) : Tendsto (fun k => (M k : Measure X) s) atTop (𝓝 ((m : Measure X) s)) := by
  simp only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.tendsto_coe]
  rcases eq_or_ne m 0 with rfl | nz
  · simp only [FiniteMeasure.coeFn_zero, Pi.zero_apply]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm.mass (fun _ => zero_le) (fun k => (M k).apply_le_mass _)
  let _ := inhabited_of_mass nz
  have hs' : m.normalize (frontier s) = 0 := by
    rw [m.normalize_eq_of_nonzero nz, (m.null_iff_toMeasure_null _).mpr hs, mul_zero]
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using
    hm.mass.mul (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (FiniteMeasure.tendsto_normalize_of_tendsto hm nz) hs')

private def weighted (m : FiniteMeasure X) (f : X →ᵇ ℝ≥0) : FiniteMeasure X :=
  ⟨(m : Measure X).withDensity fun x => f x, isFiniteMeasure_withDensity (f.lintegral_lt_top_of_nnreal _).ne⟩

def cut (m : FiniteMeasure X) (s : Set X) : FiniteMeasure X := ⟨(m : Measure X).restrict s, inferInstance⟩

theorem tendsto_cut [HasOuterApproxClosed X] (hm : Tendsto M atTop (𝓝 m)) {s : Set X} (hs : MeasurableSet s)
    (hbd : (m : Measure X) (frontier s) = 0) : Tendsto (fun k => cut (M k) s) atTop (𝓝 (cut m s)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr; intro f
  have hw : Tendsto (fun k => weighted (M k) f) atTop (𝓝 (weighted m f)) := by
    apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr; intro g
    have H (u : X →ᵇ ℝ≥0) : Measurable fun x => (u x : ℝ≥0∞) := (ENNReal.continuous_coe.comp u.continuous).measurable
    simpa only [weighted, FiniteMeasure.toMeasure_mk, lintegral_withDensity_eq_lintegral_mul _
      (H f) (H g),
      BoundedContinuousFunction.mul_apply, ENNReal.coe_mul, Pi.mul_apply] using
      FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hm (f*g)
  simpa only [cut, weighted, FiniteMeasure.toMeasure_mk, withDensity_apply _ hs] using
    tendsto_mass_set hw (s := s) (withDensity_absolutelyContinuous _ _ hbd)

-- (The measurable structure on the target need not be the Borel structure.)
theorem tendsto_map (hm : Tendsto M atTop (𝓝 m)) {f : X → Y} (hf : Continuous f) (hfm : Measurable f) :
    Tendsto (fun k => (M k).map f) atTop (𝓝 (m.map f)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr; intro g
  have H : Measurable fun y => (g y : ℝ≥0∞) := (ENNReal.continuous_coe.comp g.continuous).measurable
  simpa only [FiniteMeasure.toMeasure_map, lintegral_map H hfm,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using
    FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hm (g.compContinuous ⟨f,hf⟩)

end
end E101.Stationary.CrossWeakTools
