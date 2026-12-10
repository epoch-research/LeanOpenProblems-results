import Submission.E101.Model.RefitChoice
import Submission.E101.Model.CompareKernel

/-! # The closed majority test in the actual probed scenery

`‖v‖ < 1` implies `height (finite v) ≥ 1/2`. The latter inequality is
closed, even in the presence of escape. It implies strict positivity of
height, the event whose probability is read in the constant chart.
-/
namespace E101.Model.Refit
open Process Stationary Scenery MeasureTheory ProbabilityTheory Set Filter Radial E101.Bundle
open scoped Topology ENNReal ProbabilityTheory
noncomputable section
variable {Ω E B : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [TopologicalSpace B]
  {r b : ℕ} {F : ProfileFrame Ω r} {X : Ω → Code} {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Sample (Ω : Type*) (r : ℕ) := Plane × (Ω × Probed r)

def score (v : Sample Ω r) : ℝ := - height v.2.2.1

omit [AddAction Cell Ω] in
@[fun_prop] theorem measurable_score : Measurable (score (Ω := Ω) (r := r)) :=
  (continuous_height.measurable.comp measurable_snd.snd.fst).neg

def closedTest (m : ℕ) (_ : Ω) : C(B × Probed r,ℝ) :=
  ⟨fun a => closedProbe (-(1/2)) m (-height a.2.1), (continuous_closedProbe ..).comp (continuous_height.comp continuous_snd.fst).neg⟩

omit [AddAction Cell Ω] in
theorem integrable_closedTest (m : ℕ) [CompactSpace B] : Integrable (closedTest (B := B) (r := r) m) μ :=
  integrable_const _

abbrev record (F : ProfileFrame Ω r) (X : Ω → Code) (z : Ω) (N : ℕ) (c : Coeff r) := observe N (frozenAt F X z c)

@[simp] theorem record_fst (z : Ω) (N : ℕ) (c : Coeff r) (q : Plane) :
    (record F X z N c q).2.2.1 = finite (F.T (root N q) z c) := transport_actualSeed_fst ..

theorem initial_mass [AddCommGroup E] [Module ℝ E] {N : ℕ} (hN : 0 < N) {z : Ω} {u : Coeff r} {J : E →ₗ[ℝ] Coeff r}
    (c : Choice F z u J N) : 3/4 ≤ (jointLaw unitWindow N 0 (frozenAt F X z c.coeff)).real {v | score v ≤ -(1/2)} := by
  rw [← map_observe hN,measureReal_def,Measure.map_apply (measurable_observe ..) (measurableSet_le measurable_score measurable_const)]
  apply c.majority.le.trans (measureReal_mono ?_); intro q h
  change -height (record F X z N c.coeff q).2.2.1 ≤ -(1/2); rw [record_fst,height_finite]
  have hpos : 0 < 1 + ‖F.T (root N q) z c.coeff‖ := by positivity
  change ‖F.T (root N q) z c.coeff‖ < 1 at h
  rw [neg_le_neg_iff,← one_div]; exact one_div_le_one_div_of_le hpos (by linarith)

variable {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {M : StaticMarks μ X A} {φ : ∀ i, A i → Coeff b}
  (C : ConstantChart M φ F) {κ : Kernel Plane (Ω × Probed r)} {K : Kernel Plane (Fiber (Coeff b))}

theorem projected_finite_mass [IsMarkovKernel K] (marg : HasConstantMarginal C κ K) :
    ∀ᵐ q ∂volume, (κ q).real {u | 0 < height u.2.1} = FitLaw.eventMass K JetSample.finitePart q := by
  let H : Set (Ω × Fiber (Coeff r)) := Prod.snd ⁻¹' JetSample.finitePart
  have mH : MeasurableSet H := JetSample.measurableSet_finitePart.preimage measurable_snd
  have mproj : Measurable (localPair (Ω := Ω) (r := r)) := measurable_fst.prodMk measurable_snd.fst
  let put (t : Ω × Fiber (Coeff b)) := (t.1,C.put t.1 t.2)
  have mput : Measurable put := measurable_fst.prodMk C.measurable_put
  filter_upwards [marg] with q hq
  have e := congrArg (fun ν : Measure (Ω × Fiber (Coeff r)) => ν H) hq
  change ((κ q).map localPair) H = ((μ.prod (K q)).map put) H at e
  rw [Measure.map_apply mproj mH,Measure.map_apply mput mH] at e
  have he : put ⁻¹' H =ᵐ[μ.prod (K q)] univ ×ˢ JetSample.finitePart := by
    filter_upwards [Measure.quasiMeasurePreserving_fst (ν := K q) |>.ae C.finite_height] with t ht
    apply propext; exact (ht t.2).trans (and_iff_right trivial).symm
  rw [measure_congr he,Measure.prod_prod,measure_univ,one_mul] at e
  exact congrArg ENNReal.toReal e

/-- From the named probes alone, at the unchanged kernel used by identification. -/
theorem finite_mass [IsMarkovKernel κ] [IsMarkovKernel K] (marg : HasConstantMarginal C κ K)
    [AddCommGroup E] [Module ℝ E] {z : Ω} {u : Coeff r} {J : E →ₗ[ℝ] Coeff r}
    {N : ℕ → ℕ} (pos : ∀ n, 0 < N n) (c : ∀ n, Choice F z u J (N n)) {s : ℕ → ℕ} {tag : Plane → B}
    (pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n).coeff) s κ tag closedTest) :
    3/4 ≤ ∫ q in FitLaw.unitSquare, FitLaw.eventMass K JetSample.finitePart q := by
  let law := localLaw κ unitWindow
  have h := closed_mass_of_probes _ law score measurable_score (-(1/2)) (pass unitWindow)
    (.of_forall fun n => initial_mass (X := X) (pos (s n)) (c (s n)))
  let U := {u : Ω × Probed r | 0 < height u.2.1}
  have mU : MeasurableSet U := measurableSet_lt measurable_const (continuous_height.measurable.comp measurable_snd.fst)
  have hm : 3/4 ≤ law.real (Prod.snd ⁻¹' U) := h.trans (measureReal_mono (fun v hv => by
    change -height v.2.2.1 ≤ -(1/2) at hv; change 0 < height v.2.2.1; linarith))
  rw [← integral_indicator_one (mU.preimage measurable_snd)] at hm
  have hi : Integrable ((Prod.snd ⁻¹' U).indicator (1 : Sample Ω r → ℝ)) law := (integrable_const _).indicator (mU.preimage measurable_snd)
  rw [show law = area ⊗ₘ κ from rfl,Measure.integral_compProd (μ := area) (κ := κ) hi] at hm
  change 3/4 ≤ ∫ q, ∫ u, U.indicator (1 : Ω × Probed r → ℝ) u ∂κ q ∂area at hm
  simp_rw [integral_indicator_one mU] at hm
  rw [area_eq_open] at hm
  exact hm.trans_eq (integral_congr_ae (ae_restrict_of_ae (projected_finite_mass C marg)))

end
end E101.Model.Refit
