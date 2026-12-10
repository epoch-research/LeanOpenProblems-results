import Submission.Scratch.FrozenPair20
import Submission.Scratch.PairCrossSite20
/-!
# Frozen parameters and the actual site-first all-crossing sample
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.FrozenPair
open SitePalm PairCross
section Move
variable {H T : Type*} [MeasurableSpace H] [MeasurableSpace T]
def move (r : ℝ) (z : (H × (Plane × T)) × Plane) : H × (Plane × T) :=
  (z.1.1, z.1.2.1 - r • z.2, z.1.2.2)
@[fun_prop] theorem measurable_move (r : ℝ) : Measurable (move (H := H) (T := T) r) := by
  unfold move; fun_prop
def noise : FiniteMeasure Plane := ⟨unitNoise, inferInstance⟩
def seen (r : ℝ) (σ : FiniteMeasure (H × (Plane × T))) : FiniteMeasure (H × (Plane × T)) :=
  (σ.prod noise).map (move r)
@[simp] theorem seen_zero (σ : FiniteMeasure (H × (Plane × T))) : seen 0 σ = σ := by
  have hf : (move 0 : (H × (Plane × T)) × Plane → _) = Prod.fst := by ext z <;> simp [move]
  apply FiniteMeasure.toMeasure_injective
  simp only [seen, hf, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_prod, Measure.map_fst_prod]
  change unitNoise univ • _ = _
  rw [measure_univ, one_smul]
omit [MeasurableSpace H] [MeasurableSpace T] in
theorem move_dist (r : ℝ) (z : H × (Plane × T)) :
    ∀ᵐ u ∂unitNoise, dist (move r (z,u)).2.1 z.2.1 ≤ |r| := by
  filter_upwards [ae_norm_le_unitNoise] with u hu
  simpa [move, dist_eq_norm, norm_smul, Real.norm_eq_abs] using
    (mul_le_mul_of_nonneg_left hu (abs_nonneg r))
variable [TopologicalSpace H] [PseudoMetrizableSpace H] [SecondCountableTopology H] [BorelSpace H]
  [TopologicalSpace T] [PseudoMetrizableSpace T] [SecondCountableTopology T] [BorelSpace T] [Nonempty H] [Nonempty T]
theorem tendsto_seen {ι : Type*} {F : Filter ι} {rs : ι → ℝ} {r : ℝ}
    {σs : ι → FiniteMeasure (H × (Plane × T))} {σ : FiniteMeasure (H × (Plane × T))}
    (hr : Tendsto rs F (𝓝 r)) (hσ : Tendsto σs F (𝓝 σ)) :
    Tendsto (fun i ↦ seen (rs i) (σs i)) F (𝓝 (seen r σ)) := by
  let f (z : ℝ × ((H × (Plane × T)) × Plane)) := move z.1 z.2
  have hf : Continuous f := by unfold f move; fun_prop
  have eqn (t : ℝ) (s : FiniteMeasure (H × (Plane × T))) :
      ((diracProba t).toFiniteMeasure.prod (s.prod noise)).map f = seen t s := by
    apply FiniteMeasure.toMeasure_injective
    change Measure.map f ((Measure.dirac t).prod ((s : Measure _).prod unitNoise)) = _
    rw [Measure.dirac_prod, Measure.map_map hf.measurable measurable_prodMk_left]; rfl
  simpa only [Function.comp_apply,eqn] using tendsto_pair_map
    (((ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_diracProba).tendsto r).comp hr)
    (tendsto_cross_prod hσ (tendsto_const_nhds (x := noise))) f hf
end Move
section Finite
variable {H T Ω : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [CompactSpace H]
  [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [PseudoMetrizableSpace T] [SecondCountableTopology T]
  [MeasurableSpace Ω] {I : Ω → Type*}
theorem lintegral_seen_visible (P : FiniteMeasure Ω) {v : Ω → H} (hv : Measurable v)
    (p : C(H, FiniteMeasure (Plane × T))) (c : ∀ ω, Crossings (I ω) T) {R : ℝ} (hR : R ≠ 0)
    (hex : ∀ᵐ ω ∂(P : Measure Ω), p (v ω) = (c ω).exactLaw R (areaWeight R))
    {g : H × (Plane × T) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(seen R⁻¹ (joint (P.map v) p)) =
      ∫⁻ ω, ∫⁻ X : Plane, ∑ i ∈ (c ω).visible unitWindow (R • X), g (v ω, X, (c ω).tag i) ∂volume ∂P := by
  let m := move (H := H) (T := T) R⁻¹
  have hm : Measurable m := measurable_move _
  let F (z : H × (Plane × T)) := ∫⁻ u, g (m (z,u)) ∂unitNoise
  have hF : Measurable F := (hg.comp hm).lintegral_prod_right'
  have hG : Measurable (fun h ↦ ∫⁻ z, F (h,z) ∂(p h)) :=
    hF.lintegral_kernel_prod_right' (κ := familyKernel p)
  change (∫⁻ z, g z ∂Measure.map m ((joint (P.map v) p : Measure _).prod unitNoise)) = _
  rw [lintegral_map hg hm, lintegral_prod (fun z ↦ g (m z)) (hg.comp hm).aemeasurable]
  change (∫⁻ z, F z ∂(joint (P.map v) p)) = _
  rw [lintegral_joint _ _ hF, FiniteMeasure.toMeasure_map, lintegral_map hG hv]
  apply lintegral_congr_ae
  filter_upwards [hex] with ω hω
  let q := c ω
  let G (z : Plane × T) := g (v ω,z)
  have hG' : Measurable G := hg.comp measurable_prodMk_left
  rw [hω, ← q.lintegral_visible hR measurableSet_unitWindow hG']
  rw [Crossings.exactLaw, lintegral_pointLaw _ _ _ (f := fun z ↦ F (v ω,z)) (hF.comp measurable_prodMk_left), Crossings.observed,
    lintegral_sampleLaw _ _ _ _ (q.measurable_site R) hG']
  congr 1; apply Finset.sum_congr rfl; intro i _
  apply lintegral_congr; intro u; simp [m,move,q,G,Crossings.point,Crossings.site,smul_sub]
end Finite
section Roster
variable {H A B P Q : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [CompactSpace H]
  [PseudoMetrizableSpace H] [SecondCountableTopology H] [Nonempty H]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace Q]
  [PseudoMetrizableSpace A] [PseudoMetrizableSpace B] [PseudoMetrizableSpace P] [PseudoMetrizableSpace Q]
  [SecondCountableTopology A] [SecondCountableTopology B] [SecondCountableTopology P] [SecondCountableTopology Q]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace P] [MeasurableSpace Q]
  [BorelSpace A] [BorelSpace B] [BorelSpace P] [BorelSpace Q] [Nonempty A] [Nonempty B] [Nonempty P] [Nonempty Q]
def crossings (μ : C(H,FiniteMeasure ((A × ℝ) × P))) (ν : C(H,FiniteMeasure ((B × ℝ) × Q)))
    (m : C(A,ℝ)) (k : C(B,ℝ)) (sep : ∀ a b, m a ≠ k b) :
    C(H,FiniteMeasure (Plane × ((A × B) × (P × Q)))) :=
  pairs μ ν ⟨readout m k, continuous_readout m.continuous k.continuous sep⟩
omit [MeasurableSpace H] [BorelSpace H] [CompactSpace H] [PseudoMetrizableSpace H] [SecondCountableTopology H] [Nonempty H] in
theorem crossings_eq_cloud (μ : C(H,FiniteMeasure ((A × ℝ) × P))) (ν : C(H,FiniteMeasure ((B × ℝ) × Q)))
    (m : C(A,ℝ)) (k : C(B,ℝ)) (sep : ∀ a b, m a ≠ k b) (h : H) {I J : Type*}
    (S : Roster I A P) (T : Roster J B Q) (R : ℝ)
    (hμ : μ h = S.scaled R (lineWeight R)) (hν : ν h = T.scaled R (lineWeight R)) :
    crossings μ ν m k sep h = (S.cloud T m k).exactLaw R (areaWeight R) := by
  change ((μ h).prod (ν h)).map (readout m k) = _
  rw [hμ,hν, ← Roster.exactLaw_cloud _ _ _ _ m.continuous.measurable k.continuous.measurable,
    lineWeight_mul_self]
theorem tendsto_seen_crossings {ι : Type*} {F : Filter ι} {τs : ι → FiniteMeasure H} {τ : FiniteMeasure H}
    (hτ : Tendsto τs F (𝓝 τ)) {R : ι → ℝ} (hR : Tendsto R F atTop)
    (μ : C(H,FiniteMeasure ((A × ℝ) × P))) (ν : C(H,FiniteMeasure ((B × ℝ) × Q)))
    (m : C(A,ℝ)) (k : C(B,ℝ)) (sep : ∀ a b, m a ≠ k b) :
    Tendsto (fun i ↦ seen (R i)⁻¹ (joint (τs i) (crossings μ ν m k sep))) F
      (𝓝 (joint τ (crossings μ ν m k sep))) := by
  simpa only [Function.comp_apply,seen_zero] using tendsto_seen (tendsto_inv_atTop_zero.comp hR)
    (((continuous_joint (crossings μ ν m k sep)).tendsto _).comp hτ)
end Roster
end Erdos101.FrozenPair
