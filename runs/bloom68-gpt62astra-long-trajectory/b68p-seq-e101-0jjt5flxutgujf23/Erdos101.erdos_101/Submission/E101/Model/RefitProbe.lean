import Submission.E101.Model.RefitMass
import Submission.E101.Model.RefitPoly
import Submission.E101.Model.GaugeChartEmbedding

/-! # A preassigned countable family of coefficient error tests

`gate` tests the *uncompactified* norm error, but is continuous all the way
to the radial boundary. At infinity it is one. Off the `k`-th Borel layer
the test is also one, so the cost of discarding the large chart matrices is
paid by the limit's base marginal. The argument uses no moment of that matrix.
-/
namespace E101.Model.Refit
open Process Stationary Scenery MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Radial
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def overrun (h : ℝ) (v : V) (x : Fiber V) := max 0 (‖x.val - height x • v‖ - h * height x)

def gate (h : ℝ) (v : V) (x : Fiber V) : ℝ := overrun h v x / max (overrun h v x) (h * height x)

private theorem denom_pos {h : ℝ} (hh : 0 < h) (v : V) (x : Fiber V) : 0 < max (overrun h v x) (h*height x) := by
  rcases finite_or_boundary x with ⟨u,rfl⟩ | ⟨e,rfl⟩
  · exact lt_max_of_lt_right (mul_pos hh (height_finite_pos u))
  · simp [overrun,norm_eq_of_mem_sphere e]

@[fun_prop] theorem continuous_gate {h : ℝ} (hh : 0 < h) : Continuous (fun a : V × Fiber V => gate h a.1 a.2) := by
  have c : Continuous (fun a : V × Fiber V => overrun h a.1 a.2) := by unfold overrun; fun_prop
  exact c.div (c.max (continuous_const.mul (continuous_height.comp continuous_snd))) (fun _ => (denom_pos hh ..).ne')

theorem gate_mem {h : ℝ} (hh : 0 < h) (v : V) (x : Fiber V) : gate h v x ∈ Icc 0 1 :=
  ⟨div_nonneg (le_max_left ..) (denom_pos hh ..).le, (div_le_one (denom_pos hh ..)).mpr (le_max_left ..)⟩

private theorem scaled_error (u v : V) : ‖(finite u).val - height (finite u) • v‖ = height (finite u) * ‖u-v‖ := by
  rw [finite_val,← height_finite]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (height_nonneg _)]

theorem gate_zero {h : ℝ} {u v : V} (hv : ‖u-v‖ ≤ h) : gate h v (finite u) = 0 := by
  have e : overrun h v (finite u) = 0 := by
    rw [overrun,scaled_error,max_eq_left]; nlinarith [mul_le_mul_of_nonneg_left hv (height_nonneg (finite u))]
  simp [gate,e]

theorem gate_one {h : ℝ} (hh : 0 < h) {u v : V} (hv : 2*h ≤ ‖u-v‖) : gate h v (finite u) = 1 := by
  have le : h * height (finite u) ≤ overrun h v (finite u) := by
    unfold overrun; rw [scaled_error]; apply le_max_of_le_right
    nlinarith [mul_le_mul_of_nonneg_left hv (height_nonneg (finite u))]
  rw [gate,max_eq_left le,div_self ((mul_pos hh (height_finite_pos u)).trans_le le).ne']

variable {Ω : Type*} [MeasurableSpace Ω] {b r : ℕ} {C : Set (ℝ × Coeff b)}
  (J : LinearChart Ω (Poly C) (Coeff r))

/-- Testing on a dense list makes the operator norm truncation visibly Borel. -/
def layer (k : ℕ) : Set Ω := {z | ∀ i, ‖J.map z (polyList C i)‖ ≤ k * ‖polyList C i‖}

theorem measurableSet_layer (k : ℕ) : MeasurableSet (layer J k) := by
  simp only [layer,ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (J.meas _).norm measurable_const)

theorem layer_le {k z} (hz : z ∈ layer J k) (P : Poly C) : ‖J.map z P‖ ≤ k * ‖P‖ :=
  (denseRange_denseSeq (Poly C)).induction_on P (isClosed_le (J.map z).continuous_of_finiteDimensional.norm (continuous_const.mul continuous_norm)) hz

theorem eventually_layer (z : Ω) : ∀ᶠ k : ℕ in atTop, z ∈ layer J k := by
  let f := LinearMap.toContinuousLinearMap (J.map z)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_ge_atTop ‖f‖] with k hk i
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

theorem tight_layers (μ : Measure Ω) [IsFiniteMeasure μ] : Tendsto (fun k => μ.real (layer J k)ᶜ) atTop (𝓝 0) := by
  let f k := (layer J k)ᶜ.indicator (1 : Ω → ℝ)
  have e : Tendsto (fun k => ∫ z, f k z ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun k => (measurable_one.indicator (measurableSet_layer J k).compl).aestronglyMeasurable) (integrable_const _)
    · intro k; apply ae_of_all; intro z; by_cases h : z ∈ layer J k <;> simp [h]
    · apply ae_of_all; intro z; apply tendsto_const_nhds.congr'; filter_upwards [eventually_layer J z] with k hk; simp [hk]
  simpa only [f,integral_indicator_one (measurableSet_layer J _).compl,integral_zero] using e

def tolerance (m : ℕ) : ℝ := 1/(m+1 : ℝ)

theorem tolerance_pos (m : ℕ) : 0 < tolerance m := by unfold tolerance; positivity

abbrev Index := ℕ × ℕ × ℕ

/-- Indices are (polynomial, truncation layer, tolerance). The spatial slot is compact. -/
def graphTest (i : Index) (z : Ω) : C(Tag × Probed r,ℝ) := by
  classical
  refine ⟨fun a => if z ∈ layer J i.2.1 then gate (tolerance i.2.2) (J.map z (target (polyList C i.1) (point a.1))) a.2.1 else 1,?_⟩
  by_cases hz : z ∈ layer J i.2.1
  · simp only [if_pos hz]; exact (continuous_gate (tolerance_pos _)).comp
      (((J.map z).continuous_of_finiteDimensional.comp (continuous_target.comp (continuous_const.prodMk (continuous_point.comp continuous_fst)))).prodMk continuous_snd.fst)
  · simp only [if_neg hz]; exact continuous_const

theorem graphTest_mem (i : Index) (z : Ω) (a : Tag × Probed r) : graphTest J i z a ∈ Icc 0 1 := by
  classical
  by_cases hz : z ∈ layer J i.2.1 <;> simp only [graphTest,ContinuousMap.coe_mk,hz,↓reduceIte]
  · exact gate_mem (tolerance_pos _) ..
  · exact ⟨zero_le_one,le_rfl⟩

theorem graphTest_borel (i : Index) (a : Tag × Probed r) : Measurable fun z => graphTest J i z a := by
  classical
  exact Measurable.ite (measurableSet_layer J _) ((continuous_gate (tolerance_pos _)).measurable.comp ((J.meas _).prodMk measurable_const)) measurable_const

theorem measurable_graph_reading (i : Index) : Measurable (reading (K := Probed r) tag (graphTest J i)) := by
  classical
  let t (q : Plane) := target (polyList C i.1) (point (tag q))
  have mt : Measurable t := (continuous_target.comp (continuous_const.prodMk (continuous_point.comp tag.continuous))).measurable
  let a (v : Sample Ω r) := J.map v.2.1 (t v.1)
  have ma : Measurable a := J.measurable_map.comp (measurable_snd.fst.prodMk (mt.comp measurable_fst))
  exact Measurable.ite ((measurableSet_layer J i.2.1).preimage measurable_snd.fst)
    ((continuous_gate (tolerance_pos i.2.2)).measurable.comp (ma.prodMk measurable_snd.snd.fst)) measurable_const

theorem integrable_graphTest (μ : Measure Ω) [IsFiniteMeasure μ] (i : Index) : Integrable (graphTest J i) μ := by
  have : Nonempty (Probed r) := ⟨(finite 0,fun _ => (finite 0,finite 0))⟩
  apply integrable_test_of_envelope _ (graphTest_borel J i) (integrable_const 1)
  exact ae_of_all _ fun z a => by rw [Real.norm_of_nonneg (graphTest_mem J i z a).1]; exact (graphTest_mem J i z a).2

/-- Separate base-only truncations allow the slow-lab estimate even without identifying a graph. -/
def tailTest (k : ℕ) (z : Ω) : C(Tag × Probed r,ℝ) := .const _ ((layer J k)ᶜ.indicator (1 : Ω → ℝ) z)

theorem integrable_tailTest (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℕ) : Integrable (tailTest J k) μ := by
  have : Nonempty (Probed r) := ⟨(finite 0,fun _ => (finite 0,finite 0))⟩
  apply integrable_test_of_envelope _ (fun _ => measurable_one.indicator (measurableSet_layer J k).compl) (integrable_const 1)
  apply ae_of_all; intro z _; by_cases h : z ∈ layer J k <;> simp [tailTest,h]

/-- Complete deterministic list to supply to `exists_sceneSample`, before picking a sample. -/
def tests : ℕ ⊕ ℕ ⊕ Index → Ω → C(Tag × Probed r,ℝ) := Sum.elim closedTest (Sum.elim (tailTest J) (graphTest J))

theorem integrable_tests (μ : Measure Ω) [IsProbabilityMeasure μ] : ∀ i, Integrable (tests J i) μ
  | .inl _ => integrable_closedTest _
  | .inr (.inl k) => integrable_tailTest J μ k
  | .inr (.inr i) => integrable_graphTest J μ i

end
end E101.Model.Refit
