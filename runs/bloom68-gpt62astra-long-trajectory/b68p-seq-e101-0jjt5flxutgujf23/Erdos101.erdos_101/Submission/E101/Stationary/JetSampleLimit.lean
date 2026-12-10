import Submission.E101.Stationary.JetSampleWeak
import Submission.E101.Stationary.JetSampleKernel

/-! # The evaluated whole-wire limit

The crossing map is continuous on transverse roles but the following readout
is not globally continuous. Apply the finite-measure mapping theorem on the
actual area window, using `ae_good_pair` for the limiting law.
-/
namespace E101.Stationary.JetSample
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Function
open scoped ProbabilityTheory ENNReal BoundedContinuousFunction
noncomputable section

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {v : A → ℝ} {w : B → ℝ}

/-- Whole ordered pair experiment including position, codes and compact scalar readings. -/
def sample (v : A → ℝ) (w : B → ℝ) (M : Measure (Wire A Jet)) (N : Measure (Wire B Jet)) :
    Measure (Observation A B Scalar Scalar) := (meetLaw v w M N).map readPair

/-- The limiting measure without reference to a sequence. -/
theorem sample_wireLaw (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w)
    (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ]
    (L : Kernel (ℝ × A) Jet) (G : Kernel (ℝ × B) Jet) [IsMarkovKernel L] [IsMarkovKernel G] :
    sample v w (wireLaw ρ L) (wireLaw σ G) = baseLaw v w ρ σ ⊗ₘ scalarKernel hv hw L G := by
  have : SFinite (baseLaw v w ρ σ) := by rw [baseLaw, ← crossing_lebesgue hv hw sep, crossing]; infer_instance
  rw [sample, meetLaw, map_meet_wireLaw hv hw sep, map_readPair]

variable [TopologicalSpace A] [TopologicalSpace B]

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem continuousAt_readPair {p : Observation A B Jet Jet} (hl : Good p.1.1.1 p.2.1) (hr : Good p.1.1.1 p.2.2) :
    ContinuousAt readPair p := by
  have h (k : Observation A B Jet Jet → Jet) (hk : Continuous k) (hg : Good p.1.1.1 (k p)) :
      ContinuousAt (fun x => eval x.1.1.1 (k x)) p :=
    ContinuousAt.comp (f := fun x : Observation A B Jet Jet => (x.1.1.1,k x)) (x := p)
      (continuousAt_eval (x := (p.1.1.1,k p)) hg) ((continuous_fst.fst.fst.prodMk hk).continuousAt)
  exact continuousAt_fst.prodMk ((h _ continuous_snd.fst hl).prodMk (h _ continuous_snd.snd hr))

variable [PolishSpace A] [PolishSpace B] [BorelSpace A] [BorelSpace B]

/-- Convergence *after* evaluation, without extracting an additional subsequence
for signs, infinity, the tests, or the observation window. -/
theorem weak_sample (hv : Continuous v) (hw : Continuous w) (cv : ∀ a, |v a| ≤ 1) (cw : ∀ b, |w b| ≤ 1)
    (sep : Transverse v w) (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (L : Kernel (ℝ × A) Jet) (G : Kernel (ℝ × B) Jet) [IsMarkovKernel L] [IsMarkovKernel G]
    (M : ℕ → Measure (Wire A Jet)) (N : ℕ → Measure (Wire B Jet))
    (hm : ∀ n a b, M n (slab a b) < ∞) (hn : ∀ n a b, N n (slab a b) < ∞)
    (hM : LocalWeak M (wireLaw ρ L)) (hN : LocalWeak N (wireLaw σ G)) {U : Set CrossPlane} (hu : CrossWindow U) :
    WeakFinite (fun n => (sample v w (M n) (N n)).restrict (region U))
      ((baseLaw v w ρ σ ⊗ₘ scalarKernel hv.measurable hw.measurable L G).restrict (region U)) := by
  have hj := weak_meet hv hw cv cw sep ρ σ L G M N hm hn hM hN hu
  have h := ae_good_pair hv.measurable hw.measurable ρ σ L G
  have hh := hj.map measurable_readPair (ae_restrict_of_ae (h.mono fun _ hp => continuousAt_readPair hp.1 hp.2))
  have := finite_crossIntensity cv cw ρ σ
  have : SFinite (baseLaw v w ρ σ) := inferInstanceAs (SFinite (volume.prod (crossIntensity v w ρ σ)))
  have e (m : Measure (Observation A B Jet Jet)) : (m.restrict (region U)).map readPair = (m.map readPair).restrict (region U) :=
    (Measure.restrict_map measurable_readPair (measurableSet_region hu.measurableSet)).symm
  simpa only [e, map_readPair, sample] using hh

/-- Comparison interface for two samplers of the same windowed data. Weak
uniqueness identifies the finite joint measures, then cancellation gives
**unweighted** a.e. equality of the conditional laws (no indicator passage
through the sequence of measures). -/
theorem identify_scalar_on_window (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w)
    (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (cv : ∀ a, |v a| ≤ 1) (cw : ∀ b, |w b| ≤ 1) {U : Set CrossPlane} (hu : MeasurableSet U)
    (F : Kernel (MarkedCross A B) (Scalar × Scalar)) [IsFiniteKernel F]
    (L : Kernel (ℝ × A) Jet) (G : Kernel (ℝ × B) Jet) [IsMarkovKernel L] [IsMarkovKernel G]
    (P : ℕ → Measure (Observation A B Scalar Scalar))
    (hF : WeakFinite P ((baseLaw v w ρ σ ⊗ₘ F).restrict (region U)))
    (hG : WeakFinite P ((baseLaw v w ρ σ ⊗ₘ scalarKernel hv hw L G).restrict (region U))) :
    ∀ᵐ q ∂(volume : Measure CrossPlane).restrict U, ∀ᵐ ab ∂ρ.prod σ,
      F (q,ab) = (scalarAt hv L (q,ab.1)).prod (scalarAt hw G (q,ab.2)) := by
  have := finite_crossIntensity cv cw ρ σ
  let μ := ((volume : Measure CrossPlane).restrict U).prod (crossIntensity v w ρ σ)
  have : SigmaFinite μ := inferInstanceAs (SigmaFinite (((volume : Measure CrossPlane).restrict U).prod (crossIntensity v w ρ σ)))
  have : SFinite (baseLaw v w ρ σ) := inferInstanceAs (SFinite (volume.prod (crossIntensity v w ρ σ)))
  have eq (K : Kernel (MarkedCross A B) (Scalar × Scalar)) [IsFiniteKernel K] :
      (baseLaw v w ρ σ ⊗ₘ K).restrict (region U) = μ ⊗ₘ K := by
    change (baseLaw v w ρ σ ⊗ₘ K).restrict (Prod.fst ⁻¹' (Prod.fst ⁻¹' U)) = _
    rw [restrict_compProd_base _ _ (measurable_fst hu), baseLaw, ← prod_univ, ← Measure.restrict_prod_eq_prod_univ]
  have he := ae_eq_of_compProd_eq_sigmaFinite μ F (scalarKernel hv hw L G)
    ((eq F).symm.trans ((hF.unique hG).trans (eq _)))
  have ac : ((volume : Measure CrossPlane).restrict U).prod (ρ.prod σ) ≪ μ :=
    Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous' (measurable_crossJac hv hw).aemeasurable
      (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (sep z.1 z.2)))).ne'))
  have hh : ∀ᵐ x ∂((volume : Measure CrossPlane).restrict U).prod (ρ.prod σ), F x = scalarKernel hv hw L G x := ac.ae_le he
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with q hq
  filter_upwards [hq] with ab hab using hab.trans (scalarKernel_apply ..)

end
end E101.Stationary.JetSample
