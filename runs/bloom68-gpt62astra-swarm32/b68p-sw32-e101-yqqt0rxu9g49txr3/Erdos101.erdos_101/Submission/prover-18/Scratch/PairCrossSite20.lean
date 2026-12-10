import Submission.Scratch.PairCross20
import Submission.Scratch.SitePalm20
/-! Empirical and spatial adapters for `PairCross20` and `SitePalm20`. -/
noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal
namespace Erdos101.PairCross
open SitePalm
section Finite
variable {I J A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
theorem pointLaw_prod (s : Finset I) (t : Finset J) (a b : ℝ≥0) (x : I → A) (y : J → B) :
    (pointLaw s a x).prod (pointLaw t b y) = pointLaw (s ×ˢ t) (a*b) (fun ij ↦ (x ij.1,y ij.2)) := by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_lintegral; intro f hf
  rw [FiniteMeasure.toMeasure_prod, lintegral_prod _ hf.aemeasurable,
    lintegral_pointLaw _ _ _ (by fun_prop), lintegral_pointLaw _ _ _ hf, Finset.sum_product]
  have hy (i : I) : (∫⁻ u, f (x i,u) ∂(pointLaw t b y)) = b * ∑ j ∈ t, f (x i,y j) :=
    lintegral_pointLaw _ _ _ (f:=fun u ↦ f (x i,u)) (by fun_prop)
  simp_rw [hy]
  rw [← Finset.mul_sum]; push_cast; ring
theorem map_pointLaw (s : Finset I) (a : ℝ≥0) (x : I → A) (f : A → E) (hf : Measurable f) :
    (pointLaw s a x).map f = pointLaw s a (fun i ↦ f (x i)) := by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_lintegral; intro g hg
  rw [FiniteMeasure.toMeasure_map, lintegral_map hg hf, lintegral_pointLaw _ _ _ (f:=fun u ↦ g (f u)) (by fun_prop),
    lintegral_pointLaw _ _ _ hg]
end Finite
structure Roster (I A P : Type*) where
  ids : Finset I
  label : I → A
  intercept : I → ℝ
  mark : I → P
namespace Roster
variable {I J A B P Q : Type*}
def cloud (S : Roster I A P) (T : Roster J B Q) (m : A → ℝ) (k : B → ℝ) :
    Crossings (I × J) ((A × B) × (P × Q)) :=
  ⟨S.ids ×ˢ T.ids, fun z ↦ cross (m (S.label z.1)) (k (T.label z.2)) (S.intercept z.1) (T.intercept z.2),
    fun z ↦ ((S.label z.1,T.label z.2),S.mark z.1,T.mark z.2)⟩
variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace P] [MeasurableSpace Q]
def scaled (S : Roster I A P) (R : ℝ) (a : ℝ≥0) : FiniteMeasure ((A × ℝ) × P) :=
  pointLaw S.ids a (fun i ↦ ((S.label i,R⁻¹*S.intercept i),S.mark i))
theorem exactLaw_cloud (S : Roster I A P) (T : Roster J B Q) (m : A → ℝ) (k : B → ℝ)
    (hm : Measurable m) (hk : Measurable k) (R : ℝ) (a b : ℝ≥0) :
    (S.cloud T m k).exactLaw R (a*b) = ((S.scaled R a).prod (T.scaled R b)).map (readout m k) := by
  simp only [scaled, pointLaw_prod, map_pointLaw _ _ _ _ (measurable_readout _ _ hm hk),
    readout, cross_scale, Crossings.exactLaw, cloud]
  rfl
end Roster
def lineWeight (R : ℝ) : ℝ≥0 := Real.toNNReal |R⁻¹|
@[simp] theorem lineWeight_mul_self (R : ℝ) : lineWeight R * lineWeight R = areaWeight R := by
  ext; simp [lineWeight,areaWeight,← sq,sq_abs]; rfl
section Empirical
variable {A B P Q : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace P] [MeasurableSpace Q]
  [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace P] [PseudoMetricSpace Q]
  [SecondCountableTopology A] [SecondCountableTopology B] [SecondCountableTopology P] [SecondCountableTopology Q]
  [BorelSpace A] [BorelSpace B] [BorelSpace P] [BorelSpace Q] [Nonempty A] [Nonempty B] [Nonempty P] [Nonempty Q]
theorem tendsto_observed_product {N : Type*} {F : Filter N} [F.IsCountablyGenerated]
    {I J : N → Type*} (S : ∀ n, Roster (I n) A P) (T : ∀ n, Roster (J n) B Q)
    (m : A → ℝ) (k : B → ℝ) (hm : Continuous m) (hk : Continuous k) (hsep : ∀ a b, m a ≠ k b)
    {R : N → ℝ} (hR : Tendsto R F atTop)
    {M : FiniteMeasure ((A × ℝ) × P)} {N' : FiniteMeasure ((B × ℝ) × Q)}
    (hS : Tendsto (fun n ↦ (S n).scaled (R n) (lineWeight (R n))) F (𝓝 M))
    (hT : Tendsto (fun n ↦ (T n).scaled (R n) (lineWeight (R n))) F (𝓝 N')) :
    Tendsto (fun n ↦ ((S n).cloud (T n) m k).observed (R n) (areaWeight (R n)) unitNoise) F
      (𝓝 ((M.prod N').map (readout m k))) := by
  apply tendsto_observed_of_exact (c:=fun n ↦ (S n).cloud (T n) m k) (κ:=fun _ ↦ unitNoise) hR
    (.of_forall fun _ ↦ ae_norm_le_unitNoise)
  have hx := tendsto_pair_map hS hT _ (continuous_readout hm hk hsep)
  simpa only [← Roster.exactLaw_cloud _ _ m k hm.measurable hk.measurable, lineWeight_mul_self] using hx
theorem observed_limit_on {N : Type*} {F : Filter N} [F.IsCountablyGenerated]
    {I J : N → Type*} (S : ∀ n, Roster (I n) A P) (T : ∀ n, Roster (J n) B Q)
    (m : A → ℝ) (k : B → ℝ) (hm : Continuous m) (hk : Continuous k) (hsep : ∀ a b, m a ≠ k b)
    {R : N → ℝ} (hR : Tendsto R F atTop) (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {U V : Set ℝ} {D : Set (ℝ × ℝ)} (hU : MeasurableSet U) (hV : MeasurableSet V) (hD : MeasurableSet D)
    (hDU : ∀ x ∈ D, ∀ a, offset (m a) x ∈ U) (hDV : ∀ x ∈ D, ∀ b, offset (k b) x ∈ V)
    {M : FiniteMeasure ((A × ℝ) × P)} {N' : FiniteMeasure ((B × ℝ) × Q)}
    (hM : (M : Measure _) = markedStrip μ κ U) (hN : (N' : Measure _) = markedStrip ν η V)
    (hS : Tendsto (fun n ↦ (S n).scaled (R n) (lineWeight (R n))) F (𝓝 M))
    (hT : Tendsto (fun n ↦ (T n).scaled (R n) (lineWeight (R n))) F (𝓝 N')) :
    ∃ σ : FiniteMeasure ((ℝ × ℝ) × ((A × B) × (P × Q))),
      Tendsto (fun n ↦ ((S n).cloud (T n) m k).observed (R n) (areaWeight (R n)) unitNoise) F (𝓝 σ) ∧
      (σ : Measure _).restrict (D ×ˢ univ) =
        (volume.restrict D).compProd (crossKernel μ ν m k hm.measurable hk.measurable κ η) := by
  refine ⟨_,tendsto_observed_product S T m k hm hk hsep hR hS hT,?_⟩
  rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_prod, hM, hN]
  exact map_readout_strip μ ν m k hm.measurable hk.measurable hsep κ η hU hV hD hDU hDV
end Empirical
end Erdos101.PairCross
