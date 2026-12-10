import Submission.Scratch.FrozenClip20
/-!
# Random finite rosters: construction and test-level transfer
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.FrozenPair
open SitePalm PairCross
section Empirical
variable {Ω I X : Type*} [MeasurableSpace Ω] [Countable I] [MeasurableSpace X]
theorem measurable_pointLaw {s : Ω → Finset I} (hs : Measurable s) {a : Ω → ℝ≥0} (ha : Measurable a)
    {z : Ω → I → X} (hz : ∀ i, Measurable fun ω ↦ z ω i) :
    Measurable fun ω ↦ (pointLaw (s ω) (a ω) (z ω) : Measure X) := by
  let f (y : Ω × Finset I) := (pointLaw y.2 (a y.1) (z y.1) : Measure X)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left; intro t
    apply Measure.measurable_of_measurable_coe; intro U hU
    simp only [f,pointLaw, FiniteMeasure.toMeasure_mk, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.finsetSum_apply]
    exact ha.coe_nnreal_ennreal.mul (Finset.measurable_fun_sum _ fun i _ ↦
      (Measure.measurable_coe hU).comp (Measure.measurable_dirac.comp (hz i)))
  exact hf.comp (measurable_id.prodMk hs)
variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
def empirical (s : Finset I) (a : ℝ≥0) (z : I → X) {C : ℝ≥0} (hC : a * s.card ≤ C) : Capped X C :=
  Capped.mk (pointLaw s a z) (by rwa [pointLaw_mass])
theorem measurable_empirical {s : Ω → Finset I} (hs : Measurable s) {a : Ω → ℝ≥0} (ha : Measurable a)
    {z : Ω → I → X} (hz : ∀ i, Measurable fun ω ↦ z ω i) {C : ℝ≥0} (hC : ∀ ω, a ω * (s ω).card ≤ C) :
    Measurable fun ω ↦ empirical (s ω) (a ω) (z ω) (hC ω) :=
  Capped.measurable_of_toMeasure (measurable_pointLaw hs ha hz)
def project {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] (g : C(X,Y)) {C : ℝ≥0} :
    C(Capped X C, FiniteMeasure Y) := ⟨fun h ↦ h.val.map g, (FiniteMeasure.continuous_map g.continuous).comp Capped.unary.continuous⟩
omit [Countable I] [CompactSpace X] [MetrizableSpace X] [Nonempty X] in
theorem project_empirical {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] (g : C(X,Y))
    (s : Finset I) (a : ℝ≥0) (z : I → X) {C : ℝ≥0} (hC : a * s.card ≤ C) :
    project g (empirical s a z hC) = pointLaw s a (fun i ↦ g (z i)) :=
  map_pointLaw _ _ _ g g.continuous.measurable
end Empirical
section Assembly
variable {H A B U V : Type*} [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H] [CompactSpace H]
  [PseudoMetrizableSpace H] [SecondCountableTopology H] [Nonempty H]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace U] [TopologicalSpace V]
  [PseudoMetrizableSpace A] [PseudoMetrizableSpace B] [PseudoMetrizableSpace U] [PseudoMetrizableSpace V]
  [SecondCountableTopology A] [SecondCountableTopology B] [SecondCountableTopology U] [SecondCountableTopology V]
  [BorelSpace A] [BorelSpace B] [BorelSpace U] [BorelSpace V] [Nonempty A] [Nonempty B] [Nonempty U] [Nonempty V]
theorem tendsto_visible_rosters {ι : Type*} {F : Filter ι} {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
    {I J : (n : ι) → Ω n → Type*} (P : ∀ n, FiniteMeasure (Ω n)) {v : (n : ι) → Ω n → H} (hv : ∀ n, Measurable (v n))
    (S : ∀ n ω, Roster (I n ω) A U) (T : ∀ n ω, Roster (J n ω) B V)
    {τ : FiniteMeasure H} (hτ : Tendsto (fun n ↦ (P n).map (v n)) F (𝓝 τ)) {R : ι → ℝ} (hR : Tendsto R F atTop)
    (M : C(H, FiniteMeasure ((A × ℝ) × U))) (N : C(H, FiniteMeasure ((B × ℝ) × V)))
    (m : C(A,ℝ)) (k : C(B,ℝ)) (sep : ∀ a b, m a ≠ k b)
    (hM : ∀ n, ∀ᵐ ω ∂(P n).toMeasure, M (v n ω) = (S n ω).scaled (R n) (lineWeight (R n)))
    (hN : ∀ n, ∀ᵐ ω ∂(P n).toMeasure, N (v n ω) = (T n ω).scaled (R n) (lineWeight (R n)))
    {D : Set Plane} (hD : MeasurableSet D) (hpos : volume D ≠ 0) (hfin : volume D ≠ ∞)
    (hbd : (joint τ (crossings M N m k sep)).toMeasure (aperture (frontier D)) = 0)
    (g : (H × (Plane × ((A × B) × (U × V)))) →ᵇ ℝ≥0) :
    Tendsto (fun n ↦ ∫⁻ ω, ∫⁻ X : Plane,
      let c := (S n ω).cloud (T n ω) m k
      ∑ i ∈ c.visible unitWindow (R n • X), (g (v n ω, X, c.tag i) : ℝ≥0∞) ∂(ProbabilityTheory.cond volume D) ∂(P n)) F
      (𝓝 (∫⁻ z, g z ∂(boxLaw D (joint τ (crossings M N m k sep))))) := by
  have h := tendsto_boxLaw (tendsto_seen_crossings hτ hR M N m k sep) hD hbd
  apply (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 h g).congr'
  filter_upwards [hR.eventually_gt_atTop 0] with n hn
  exact lintegral_box_visible (P n) (hv n) (crossings M N m k sep) (fun ω ↦ (S n ω).cloud (T n ω) m k)
    hn.ne' ((hM n).and (hN n) |>.mono fun ω hh ↦ crossings_eq_cloud M N m k sep _ _ _ _ hh.1 hh.2)
    hD hpos hfin g.continuous.measurable.coe_nnreal_ennreal
end Assembly
end Erdos101.FrozenPair
