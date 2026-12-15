import Submission.HN.RegularizeFactorBands

/-!
# The real-site soft lists

Every finite weighted orbit has a uniformly continuous extension in `L²`.
The weights are indexed by the band at the **placed site** `g(x)`, so their
sums are ordinary frame indicators and no boundary continuity of the
pointwise band cutoffs is needed. Closed list constraints pass to the
limit, and properness passes along exact algebraic unit edges.
-/

namespace HN.Regularize

open Set Filter Function MeasureTheory Topology
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

/-- The algebraic sites are dense as a subset of the ordinary plane. -/
theorem dense_algPlane_set : Dense (AlgPlane : Set ℂ) := by
  have h : Dense (range ((↑) : ↥(AlgPlane : Set ℂ) → ℂ)) := dense_algPlane
  rwa [Subtype.range_coe] at h

/-- The ordinary frame with displacement `x` and multiplier one. -/
def ordinaryTranslate (x : ℂ) : Frames := frameCoords.symm (x, 1)

@[fun_prop] theorem continuous_ordinaryTranslate : Continuous ordinaryTranslate :=
  frameCoords.symm.continuous.comp (continuous_id.prodMk continuous_const)

@[simp] theorem ordinaryTranslate_alg (a : AlgPlane) :
    ordinaryTranslate (a : ℂ) = (algTranslate a : Frames) := rfl

@[simp] theorem frameApply_ordinaryTranslate_zero (x : ℂ) : frameApply (ordinaryTranslate x) 0 = x := by
  change x + (1 : ℂ) * 0 = x
  simp

namespace InvariantLift

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable {ρ : AlgFrames →* (X ≃ₜ X)} {x₀ : X}
variable (L : InvariantLift ρ algebraicFrames.subtype x₀ frameHaar)

/-- Isometric translation orbits continuous at zero are uniformly continuous. -/
theorem uniformContinuous_translationOrbit {v : Lp ℝ 2 L.measure}
    (hv : v ∈ L.translationAction.continuousSubmodule) :
    UniformContinuous (fun a : AlgPlane => L.translationAction.T a v) := by
  change Tendsto (fun a : AlgPlane => L.translationAction.T a v) (𝓝 0) (𝓝 v) at hv
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.mp hv ε hε
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  have hd : dist (a - b) 0 < δ := by
    change dist ((a : ℂ) - (b : ℂ)) 0 < δ
    rw [dist_zero_right, ← dist_eq_norm]
    exact hab
  have he := h hd
  rw [← (L.translationAction.T b).isometry.dist_eq, ← L.translationAction.add_apply,
    add_sub_cancel] at he
  exact he

/-- Uniform `L²` extension of a projected translation orbit to the real plane. -/
def realOrbit (v : Lp ℝ 2 L.measure) : ℂ → Lp ℝ 2 L.measure :=
  dense_algPlane_set.extend (fun a => L.translationAction.T a v)

theorem uniformContinuous_realOrbit {v : Lp ℝ 2 L.measure}
    (hv : v ∈ L.translationAction.continuousSubmodule) : UniformContinuous (L.realOrbit v) :=
  dense_algPlane_set.uniformContinuous_extend (L.uniformContinuous_translationOrbit hv)

@[simp] theorem realOrbit_alg {v : Lp ℝ 2 L.measure}
    (hv : v ∈ L.translationAction.continuousSubmodule) (a : AlgPlane) :
    L.realOrbit v (a : ℂ) = L.translationAction.T a v :=
  dense_algPlane_set.extend_of_ind (L.uniformContinuous_translationOrbit hv) a

/-- Ordinary frame-band vector translated to an ordinary site, in the frame subspace. -/
def placedBandVector (r : ℝ) (x : ℂ) : Lp ℝ 2 L.measure :=
  L.ordinaryFrameOrbit (𝕜 := ℝ)
    (indicatorConstLp 2 (isCompact_frameBand r).measurableSet
      (isCompact_frameBand r).measure_lt_top.ne 1) (ordinaryTranslate x)

omit [BorelSpace X] in
@[fun_prop] theorem continuous_placedBandVector (r : ℝ) : Continuous (L.placedBandVector r) :=
  (L.continuous_ordinaryFrameOrbit (𝕜 := ℝ) (by simp) _).comp continuous_ordinaryTranslate

omit [BorelSpace X] in
theorem placedBandVector_ae (r : ℝ) (x : ℂ) :
    (L.placedBandVector r x : X × Frames → ℝ) =ᵐ[L.measure]
      (Prod.snd ⁻¹' siteBand r x).indicator (fun _ => 1) := by
  let f : Lp ℝ 2 frameHaar := indicatorConstLp 2 (isCompact_frameBand r).measurableSet
    (isCompact_frameBand r).measure_lt_top.ne 1
  let h := ordinaryTranslate x
  let mp := measurePreserving_mul_right frameHaar h
  let u := Lp.compMeasurePreserving (· * h) mp f
  refine (Lp.coeFn_compMeasurePreserving u L.measurePreserving_snd).trans ?_
  have hf : (f : Frames → ℝ) =ᵐ[frameHaar] (frameBand r).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  filter_upwards [L.measurePreserving_snd.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f mp),
    (mp.comp L.measurePreserving_snd).quasiMeasurePreserving.ae hf] with z hz hzf
  change u z.2 = _
  rw [hz, Function.comp_apply]
  rw [show f (z.2 * h) = _ from hzf]
  simp only [Function.comp_apply]
  have he : z.2 * h ∈ frameBand r ↔ z ∈ Prod.snd ⁻¹' siteBand r x := by
    change ‖frameApply (z.2 * h) 0‖ ≤ r ↔ ‖frameApply z.2 x‖ ≤ r
    simp [h]
  by_cases hp : z.2 * h ∈ frameBand r
  · rw [indicator_of_mem hp, indicator_of_mem (he.mp hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (fun h' => hp (he.mpr h'))]

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
variable {c : AlgebraicPattern I}
variable (P : InvariantLift (algPatternAction I) algebraicFrames.subtype c frameHaar)

/-- The weight at an ordinary real site (not an evaluation of the original pattern). -/
def realWeight (r : ℝ) (i : I) : ℂ → Lp ℝ 2 P.measure :=
  P.realOrbit (P.originWeight r i)

theorem uniformContinuous_realWeight (r : ℝ) (i : I) : UniformContinuous (P.realWeight r i) :=
  P.uniformContinuous_realOrbit ((P.translationAction.continuousSubmodule :
    Submodule ℝ (Lp ℝ 2 P.measure)).starProjection_apply_mem _)

@[simp] theorem realWeight_alg (r : ℝ) (i : I) (a : AlgPlane) :
    P.realWeight r i (a : ℂ) = P.algWeight r i a :=
  P.realOrbit_alg ((P.translationAction.continuousSubmodule :
    Submodule ℝ (Lp ℝ 2 P.measure)).starProjection_apply_mem _) a

theorem realWeight_nonneg (r : ℝ) (i : I) (x : ℂ) : 0 ≤ P.realWeight r i x := by
  refine dense_algPlane.induction_on x
    (isClosed_le continuous_const (P.uniformContinuous_realWeight r i).continuous) fun a => ?_
  rw [P.realWeight_alg]
  exact P.algWeight_nonneg r i a

theorem realWeight_mono {r s : ℝ} (hrs : r ≤ s) (i : I) (x : ℂ) :
    P.realWeight r i x ≤ P.realWeight s i x := by
  refine dense_algPlane.induction_on x
    (isClosed_le (P.uniformContinuous_realWeight r i).continuous
      (P.uniformContinuous_realWeight s i).continuous) fun a => ?_
  simpa only [P.realWeight_alg] using P.algWeight_mono hrs i a

/-- The partition of unity survives the ordinary extension at every placed band. -/
theorem sum_realWeight [Fintype I] (r : ℝ) (x : ℂ) :
    ∑ i : I, P.realWeight r i x = P.placedBandVector r x := by
  refine dense_algPlane.induction_on x
    (isClosed_eq (continuous_finsetSum _ fun i _ => (P.uniformContinuous_realWeight r i).continuous)
      (P.continuous_placedBandVector r)) fun a => ?_
  simp only [P.realWeight_alg, P.sum_algWeight, placedBandVector, ordinaryTranslate_alg]
  exact (P.ordinaryFrameOrbit_eq_shift (𝕜 := ℝ) _ (algTranslate a)).symm

theorem sum_realWeight_ae [Fintype I] (r : ℝ) (x : ℂ) :
    ∀ᵐ z ∂P.measure, z.2 ∈ siteBand r x → ∑ i : I, P.realWeight r i x z = 1 := by
  have h := Lp.coeFn_finsetSum Finset.univ (fun i => P.realWeight r i x)
  rw [P.sum_realWeight] at h
  filter_upwards [h, P.placedBandVector_ae r x] with z hz hw hzs
  rw [← Finset.sum_apply, ← hz, hw, indicator_of_mem (show z ∈ Prod.snd ⁻¹' siteBand r x from hzs)]

/-- A real site outside its closed list eventually lies outside along algebraic
approximants. Use a pointwise a.e. subsequence of the `L²` convergence. -/
theorem realWeight_ae_list {F : I → Set ℂ} (hF : ∀ i, IsClosed (F i))
    (hlist : ∀ᵐ z ∂P.measure, ∀ a : AlgPlane, frameApply z.2 (a : ℂ) ∈ F (z.1.label a))
    (r : ℝ) (i : I) (x : ℂ) :
    ∀ᵐ z ∂P.measure, frameApply z.2 x ∉ F i → P.realWeight r i x z = 0 := by
  obtain ⟨b, hb, hbt⟩ := mem_closure_iff_seq_limit.mp (dense_algPlane x)
  choose a ha using hb
  have ht : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 x) := by
    simpa only [ha] using hbt
  have hw : Tendsto (P.algWeight r i ∘ a) atTop (𝓝 (P.realWeight r i x)) := by
    simpa only [Function.comp_def, P.realWeight_alg] using
      ((P.uniformContinuous_realWeight r i).continuous.tendsto x).comp ht
  obtain ⟨ns, hns, hl⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  filter_upwards [hl, eventually_countable_forall.mpr (fun n => P.algWeight_ae_list hF hlist r i (a (ns n)))]
    with z hz hza hzx
  have ht' : Tendsto (fun n => frameApply z.2 ((a (ns n) : AlgPlane) : ℂ)) atTop
      (𝓝 (frameApply z.2 x)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto x).comp (ht.comp hns.tendsto_atTop)
  have hstay := ht'.eventually ((hF i).isOpen_compl.mem_nhds hzx)
  apply tendsto_nhds_unique hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hstay] with n hn
  exact (hza n hn).symm

/-- Approximation of an ordinary unit pair by **exact** algebraic unit pairs:
approximate the first site and its unit multiplier independently. -/
theorem inner_realWeight_unit (hcoef : Factor.UnitCoefficientIdentity P.frameRep) (r : ℝ) (i : I)
    (x y : ℂ) (hxy : dist x y = 1) : ⟪P.realWeight r i y, P.realWeight r i x⟫_ℝ = 0 := by
  have hyx : ‖y - x‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hxy
  let u : Circle := ⟨y - x, mem_sphere_zero_iff_norm.mpr hyx⟩
  let G (p : ℂ × Circle) := ⟪P.realWeight r i (p.1 + (p.2 : ℂ)), P.realWeight r i p.1⟫_ℝ
  have hco : Continuous G :=
    ((P.uniformContinuous_realWeight r i).continuous.comp
      (continuous_fst.add (continuous_subtype_val.comp continuous_snd))).inner
      ((P.uniformContinuous_realWeight r i).continuous.comp continuous_fst)
  have hd := dense_algPlane.prodMap dense_algebraicRotations
  have he : G (x, u) = 0 := hd.induction_on (x, u) (isClosed_eq hco continuous_const) (by
    rintro ⟨a, v⟩
    change ⟪P.realWeight r i ((a : ℂ) + (v.val : ℂ)), P.realWeight r i (a : ℂ)⟫_ℝ = 0
    change ⟪P.realWeight r i ((a + algMultiplier v : AlgPlane) : ℂ), P.realWeight r i (a : ℂ)⟫_ℝ = 0
    rw [P.realWeight_alg, P.realWeight_alg]
    apply P.inner_algWeight_unit hcoef
    change dist (a : ℂ) ((a : ℂ) + (v.val : ℂ)) = 1
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact Circle.norm_coe v.val)
  change ⟪P.realWeight r i (x + (y - x)), P.realWeight r i x⟫_ℝ = 0 at he
  rwa [add_sub_cancel] at he

/-- Disjoint positive support at any fixed ordinary unit edge, even between different bands. -/
theorem realWeight_ae_disjoint (hcoef : Factor.UnitCoefficientIdentity P.frameRep) (r s : ℝ) (i : I)
    (x y : ℂ) (hxy : dist x y = 1) :
    ∀ᵐ z ∂P.measure, P.realWeight s i y z * P.realWeight r i x z = 0 := by
  let t := max r s
  filter_upwards [Factor.ae_mul_eq_zero_of_inner_eq_zero (P.realWeight_nonneg t i y)
      (P.realWeight_nonneg t i x) (P.inner_realWeight_unit hcoef t i x y hxy),
    (Lp.coeFn_le _ _).mpr (P.realWeight_mono (le_max_right r s) i y),
    (Lp.coeFn_le _ _).mpr (P.realWeight_mono (le_max_left r s) i x),
    (Lp.coeFn_nonneg _).mpr (P.realWeight_nonneg s i y),
    (Lp.coeFn_nonneg _).mpr (P.realWeight_nonneg r i x)] with z hz hy hx hny hnx
  exact le_antisymm ((mul_le_mul hy hx hnx (hny.trans hy)).trans_eq hz) (mul_nonneg hny hnx)

end InvariantLift

end

end HN.Regularize
