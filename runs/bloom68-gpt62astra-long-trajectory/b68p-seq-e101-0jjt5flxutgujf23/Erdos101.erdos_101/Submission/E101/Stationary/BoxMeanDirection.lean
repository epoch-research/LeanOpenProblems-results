import Mathlib
import Submission.E101.Stationary.BoxMeanBasic
import Submission.E101.Stationary.ErgComponentFactor

/-!
# The one-direction mean ergodic theorem in L¹

On a probability space the inclusion `L² → L¹` is continuous, has dense
range, and intertwines the averages. Thus Hilbert mean convergence and the
uniform contraction bound give Cauchy convergence on **all** of `L¹`. The
limit is fixed by the generator and has the input mean. No ergodicity of a
single coordinate is assumed.
-/

namespace E101.Stationary

open MeasureTheory Function Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T t y : X → X} {f : X → ℝ}

private noncomputable def lower (u : Lp ℝ 2 μ) : Lp ℝ 1 μ :=
  ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp u

private theorem lower_ae (u : Lp ℝ 2 μ) : ⇑(lower u) =ᵐ[μ] u := MemLp.coeFn_toLp _

private theorem lower_lipschitz : LipschitzWith 1 (lower (μ := μ)) := by
  intro u v
  rw [ENNReal.coe_one, one_mul, lower, lower, Lp.edist_toLp_toLp, Lp.edist_def]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) ((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable v))

private theorem lower_dense : DenseRange (lower (μ := μ)) := by
  apply (Lp.simpleFunc.dense (E := ℝ) (p := 1) (μ := μ) (by norm_num)).mono
  intro u hu
  let s : Lp.simpleFunc ℝ 1 μ := ⟨u, hu⟩
  let hs := (Lp.simpleFunc.toSimpleFunc s).memLp_of_isFiniteMeasure 2 μ
  exact ⟨hs.toLp _, Lp.ext ((lower_ae _).trans (hs.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun s)))⟩

private theorem lower_mean (hT : MeasurePreserving T μ μ) (n : ℕ) (v : Lp ℝ 2 μ) :
    lower (lpOrbitMean hT n v) = lpOrbitMean hT n (lower v) :=
  Lp.ext <| (lower_ae _).trans ((coeFn_lpOrbitMean hT n v).trans (coeFn_lpOrbitMean_of_ae hT n (lower_ae v)).symm)

/-- The only Hilbert-space step. -/
private theorem cauchy_mean_lower (hT : MeasurePreserving T μ μ) (v : Lp ℝ 2 μ) :
    CauchySeq (fun n => lpOrbitMean hT n (lower v)) := by
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ T hT
  have hv := U.toContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection U.norm_toContinuousLinearMap_le v
  have hl := lower_lipschitz.continuous.continuousAt.tendsto.comp hv
  change Tendsto (fun n => lower (lpOrbitMean hT n v)) atTop _ at hl
  simpa only [lower_mean] using hl.cauchySeq

private theorem cauchy_lpOrbitMean (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) :
    CauchySeq (fun n => lpOrbitMean hT n u) := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨v, hv⟩ := lower_dense.exists_dist_lt u (show 0 < ε / 3 by linarith)
  let w := lower v
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (cauchy_mean_lower hT v) (ε / 3) (by linarith)
  refine ⟨N, fun m hm n hn => ?_⟩
  calc
    _ ≤ dist (lpOrbitMean hT m u) (lpOrbitMean hT m w) + dist (lpOrbitMean hT m w) (lpOrbitMean hT n w) +
        dist (lpOrbitMean hT n w) (lpOrbitMean hT n u) := dist_triangle4 ..
    _ ≤ dist u w + dist (lpOrbitMean hT m w) (lpOrbitMean hT n w) + dist w u := by
      gcongr <;> exact dist_lpOrbitMean_le ..
    _ < ε := by rw [dist_comm w u]; linarith [hN m hm n hn, show dist u w < ε / 3 from hv]

/-- The mean-ergodic projection of an integrable label for **one** generator.
In general this is not constant. -/
noncomputable def lpOrbitLimit (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) : Lp ℝ 1 μ :=
  limUnder atTop (fun n => lpOrbitMean hT n u)

theorem tendsto_lpOrbitMean (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) :
    Tendsto (fun n => lpOrbitMean hT n u) atTop (𝓝 (lpOrbitLimit hT u)) :=
  (cauchy_lpOrbitMean hT u).tendsto_limUnder

omit [IsProbabilityMeasure μ] in
/-- If the shift error vanishes in L¹, the limit is fixed by that shift. -/
theorem pullback_eq_of_tendsto_shift_error {ι : Type*} {l : Filter ι} [l.NeBot]
    (hT : MeasurePreserving T μ μ) {U : ι → Lp ℝ 1 μ} {u : Lp ℝ 1 μ} (hu : Tendsto U l (𝓝 u))
    (he : Tendsto (fun i => dist (Lp.compMeasurePreserving T hT (U i)) (U i)) l (𝓝 0)) :
    Lp.compMeasurePreserving T hT u = u := by
  apply dist_eq_zero.mp
  exact tendsto_nhds_unique (((Lp.isometry_compMeasurePreserving hT).continuous.continuousAt.tendsto.comp hu).dist hu) he

omit [IsProbabilityMeasure μ] in
/-- Endpoint cancellation in the averaging direction, with no boundedness of
individual observations. -/
theorem dist_pullback_lpOrbitMean_le (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) (n : ℕ) :
    dist (Lp.compMeasurePreserving T hT (lpOrbitMean hT n u)) (lpOrbitMean hT n u) ≤ (2 * ‖u‖) / n := by
  rw [pullback_lpOrbitMean hT hT (Function.Commute.refl T)]
  unfold lpOrbitMean
  rw [dist_birkhoffAverage_apply_birkhoffAverage, Lp.compMeasurePreserving_iterate]
  gcongr
  simpa only [id_eq, Lp.norm_compMeasurePreserving, two_mul] using
    dist_le_norm_add_norm (Lp.compMeasurePreserving T^[n] (hT.iterate n) u) u

theorem pullback_lpOrbitLimit (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) :
    Lp.compMeasurePreserving T hT (lpOrbitLimit hT u) = lpOrbitLimit hT u := by
  apply pullback_eq_of_tendsto_shift_error hT (tendsto_lpOrbitMean hT u)
  exact squeeze_zero (fun _ => dist_nonneg) (dist_pullback_lpOrbitMean_le hT u)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

theorem integral_lpOrbitLimit (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) :
    (∫ x, lpOrbitLimit hT u x ∂μ) = ∫ x, u x ∂μ := by
  apply tendsto_nhds_unique (continuous_integral.continuousAt.tendsto.comp (tendsto_lpOrbitMean hT u))
  refine tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun n hn => ?_
  exact ((integral_congr_ae (coeFn_lpOrbitMean hT n u)).trans (integral_orbitMean hT (L1.integrable_coeFn u) hn)).symm

omit [IsProbabilityMeasure μ] in
theorem ae_comp_eq_of_pullback_eq (hT : MeasurePreserving T μ μ) {u : Lp ℝ 1 μ}
    (hu : Lp.compMeasurePreserving T hT u = u) : ⇑u ∘ T =ᵐ[μ] u :=
  (Lp.coeFn_compMeasurePreserving u hT).symm.trans (by rw [hu])

/-- Function-level one-direction theorem, including invariance and preservation
of the integral. The input needs only a first moment. -/
theorem exists_orbitMean_limit (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    ∃ g : X → ℝ, Measurable g ∧ Integrable g μ ∧ g ∘ T =ᵐ[μ] g ∧ (∫ x, g x ∂μ) = (∫ x, f x ∂μ) ∧
      Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x - g x| ∂μ) atTop (𝓝 0) := by
  let u := hf.toL1 f
  let v := lpOrbitLimit hT u
  exact ⟨v, (Lp.stronglyMeasurable v).measurable, L1.integrable_coeFn v,
    ae_comp_eq_of_pullback_eq hT (pullback_lpOrbitLimit hT u),
    (integral_lpOrbitLimit hT u).trans (integral_congr_ae hf.coeFn_toL1),
    (tendsto_L1_iff_integral_abs_sub (fun n => coeFn_lpOrbitMean_of_ae hT n hf.coeFn_toL1) (ae_eq_rfl (f := ⇑v))).1
      (tendsto_lpOrbitMean hT u)⟩

/-- Identification of a common fixed point in L¹ by **joint** ergodicity. -/
theorem PairErgodic.ae_eq_integral_of_pullbacks (h : PairErgodic t y μ) {u : Lp ℝ 1 μ}
    (ht : Lp.compMeasurePreserving t h.time u = u) (hy : Lp.compMeasurePreserving y h.space u = u) :
    ⇑u =ᵐ[μ] fun _ => ∫ x, u x ∂μ := by
  obtain ⟨c, hc⟩ := h.ae_eq_const (Lp.stronglyMeasurable u).measurable
    (ae_comp_eq_of_pullback_eq h.time ht) (ae_comp_eq_of_pullback_eq h.space hy)
  change ⇑u =ᵐ[μ] (fun _ => c) at hc
  have hm : (∫ x, u x ∂μ) = c := (integral_congr_ae hc).trans (by simp)
  rw [hm]
  exact hc

/-- A strip endpoint estimate need only make the horizontal shift error of the
vertical averages `o(1)` in L¹. The vertical invariant limit is then a.e. the
original mean. No horizontal invariance of the input label is required. -/
theorem PairErgodic.verticalLimit_ae_eq_of_shift (h : PairErgodic t y μ) (hf : Integrable f μ)
    (hs : Tendsto (fun n => ∫ x, |birkhoffAverage ℝ y f n (t x) - birkhoffAverage ℝ y f n x| ∂μ) atTop (𝓝 0)) :
    ⇑(lpOrbitLimit h.space (hf.toL1 f)) =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  let u := hf.toL1 f
  have ha n := coeFn_lpOrbitMean_of_ae h.space n hf.coeFn_toL1
  have ht := pullback_eq_of_tendsto_shift_error h.time (tendsto_lpOrbitMean h.space u) (by
    simpa only [fun n => integral_abs_sub_eq_dist ((Lp.coeFn_compMeasurePreserving _ h.time).trans
      (h.time.quasiMeasurePreserving.tendsto_ae (ha n))) (ha n)] using hs)
  simpa only [integral_lpOrbitLimit, show (∫ x, u x ∂μ) = _ from integral_congr_ae hf.coeFn_toL1] using
    h.ae_eq_integral_of_pullbacks ht (pullback_lpOrbitLimit h.space u)

theorem PairErgodic.tendsto_verticalMean_of_shift (h : PairErgodic t y μ) (hf : Integrable f μ)
    (hs : Tendsto (fun n => ∫ x, |birkhoffAverage ℝ y f n (t x) - birkhoffAverage ℝ y f n x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ y f n x - (∫ z, f z ∂μ)| ∂μ) atTop (𝓝 0) :=
  (tendsto_L1_iff_integral_abs_sub (fun n => coeFn_lpOrbitMean_of_ae h.space n hf.coeFn_toL1)
    (h.verticalLimit_ae_eq_of_shift hf hs)).1 (tendsto_lpOrbitMean h.space _)

/-- Typical strip squeeze: the two endpoint charges may be unbounded and may
be evaluated at different heights. Stationarity pays their first moments
only, so after division by `n` the shift error vanishes. -/
theorem PairErgodic.tendsto_verticalMean_of_endpoints (h : PairErgodic t y μ) (hf : Integrable f μ)
    {b : X → ℝ} (hb : Integrable b μ)
    (he : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ,
      |birkhoffAverage ℝ y f n (t x) - birkhoffAverage ℝ y f n x| ≤ (|b (y^[n] x)| + |b x|) / n) :
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ y f n x - (∫ z, f z ∂μ)| ∂μ) atTop (𝓝 0) := by
  apply h.tendsto_verticalMean_of_shift hf
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_natCast_atTop_atTop.const_div_atTop (2 * ∫ x, |b x| ∂μ))
  filter_upwards [he] with n hn
  have ha := integrable_orbitMean h.space hf n
  have hb' : Integrable (fun x => |b (y^[n] x)|) μ := (h.space.iterate n).integrable_comp_of_integrable hb.abs
  calc
    _ ≤ ∫ x, (|b (y^[n] x)| + |b x|) / n ∂μ := integral_mono_ae
      ((h.time.integrable_comp_of_integrable ha).sub ha).abs ((hb'.add hb.abs).div_const _) hn
    _ = _ := by
      rw [integral_div, integral_add hb' hb.abs,
        integral_observation_comp (f := fun x => |b x|) (h.space.iterate n) hb.abs.aestronglyMeasurable, two_mul]

end E101.Stationary
