import Submission.E101.Stationary.CrossJacobian
import Submission.E101.Stationary.JetSampleExtract

/-! # Change of variables with offset-dependent whole-wire kernels

Do the independent draws on the two observed lists **before** intersecting.
The invertible static crossing map changes the base intensity, not the
conditional product. No uniform lower bound on the transverse angle is used.
-/
namespace E101.Stationary.JetSample
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {A B K T : Type*}

/-- In the time-first chart, the offset at the time origin is `η - v τ`. -/
def offsetAt (v : ℝ) (q : CrossPlane) := q.2 - v*q.1

def uncross (v : A → ℝ) (w : B → ℝ) (x : MarkedCross A B) : WirePairs A B :=
  ((offsetAt (v x.2.1) x.1, x.2.1), (offsetAt (w x.2.2) x.1, x.2.2))

abbrev Observation (A B K T : Type*) := MarkedCross A B × (K × T)

def meet (v : A → ℝ) (w : B → ℝ) (p : Wire A K × Wire B T) : Observation A B K T :=
  (crossMap v w (p.1.1,p.2.1), p.1.2, p.2.2)

variable {v : A → ℝ} {w : B → ℝ}

theorem uncross_crossMap (sep : Transverse v w) (x : WirePairs A B) : uncross v w (crossMap v w x) = x := by
  obtain ⟨h,h'⟩ := crossPoint_solves (sep x.1.2 x.2.2) x.1.1 x.2.1
  exact Prod.ext (Prod.ext (sub_eq_iff_eq_add.mpr h) rfl) (Prod.ext (sub_eq_iff_eq_add.mpr h') rfl)

theorem continuous_meet [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace T]
    (hv : Continuous v) (hw : Continuous w) (sep : Transverse v w) : Continuous (meet (K := K) (T := T) v w) :=
  ((continuous_crossMap hv hw sep).comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
    (continuous_fst.snd.prodMk continuous_snd.snd)

variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace K] [MeasurableSpace T]

@[fun_prop] theorem measurable_uncross (hv : Measurable v) (hw : Measurable w) : Measurable (uncross v w) := by
  unfold uncross offsetAt; fun_prop

@[fun_prop] theorem measurable_meet (hv : Measurable v) (hw : Measurable w) : Measurable (meet (K := K) (T := T) v w) := by
  unfold meet; fun_prop

/-- Conditioning variables are *only* `(q,(a,b))`. The coefficients are not
re-sampled at a microscopic designated row. -/
def coeffKernel (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) K) (N : Kernel (ℝ × B) T) :=
  (L ∥ₖ N).comap (uncross v w) (measurable_uncross hv hw)

instance (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) K) (N : Kernel (ℝ × B) T)
    [IsMarkovKernel L] [IsMarkovKernel N] : IsMarkovKernel (coeffKernel hv hw L N) := by
  unfold coeffKernel; infer_instance

theorem coeffKernel_apply (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) K) (N : Kernel (ℝ × B) T)
    [IsSFiniteKernel L] [IsSFiniteKernel N] (x : MarkedCross A B) : coeffKernel hv hw L N x =
      (L (offsetAt (v x.2.1) x.1, x.2.1)).prod (N (offsetAt (w x.2.2) x.1, x.2.2)) := Kernel.parallelComp_apply ..

def baseLaw (v : A → ℝ) (w : B → ℝ) (ρ : Measure A) (σ : Measure B) : Measure (MarkedCross A B) :=
  volume.prod (crossIntensity v w ρ σ)

private theorem prod_compProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (L : Kernel X K) (N : Kernel Y T)
    [IsMarkovKernel L] [IsMarkovKernel N] : (μ ⊗ₘ L).prod (ν ⊗ₘ N) =
      ((Kernel.id ×ₖ L) ∥ₖ (Kernel.id ×ₖ N)) ∘ₘ (μ.prod ν) := by
  rw [Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod, Measure.prod_comp_left,
    Measure.prod_comp_right, Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp, Kernel.comp_id, Kernel.id_comp]

/-- Full (locally finite in the bounded-speed case) joint measure identity,
prior to any possibly discontinuous scalar evaluation. -/
theorem map_meet_wireLaw (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w)
    (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ]
    (L : Kernel (ℝ × A) K) (N : Kernel (ℝ × B) T) [IsMarkovKernel L] [IsMarkovKernel N] :
    ((wireLaw ρ L).prod (wireLaw σ N)).map (meet v w) = baseLaw v w ρ σ ⊗ₘ coeffKernel hv hw L N := by
  have hsf : SFinite (baseLaw v w ρ σ) := by
    rw [baseLaw, ← crossing_lebesgue hv hw sep, crossing]; infer_instance
  apply Measure.ext_of_lintegral; intro f hf
  have hm := measurable_meet (K := K) (T := T) hv hw
  have hg := hf.lintegral_kernel_prod_right' (κ := coeffKernel hv hw L N)
  rw [lintegral_map hf hm, wireLaw, wireLaw, prod_compProd, Measure.lintegral_bind (Kernel.aemeasurable ((Kernel.id ×ₖ L) ∥ₖ (Kernel.id ×ₖ N))) (show AEMeasurable (fun p => f (meet v w p)) _ from (hf.comp hm).aemeasurable),
    Measure.lintegral_compProd hf, baseLaw, ← crossing_lebesgue hv hw sep, crossing, lintegral_map hg (measurable_crossMap hv hw)]
  apply lintegral_congr; intro z
  rw [coeffKernel, Kernel.comap_apply, uncross_crossMap sep, Kernel.parallelComp_apply, Kernel.parallelComp_apply,
    Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.id_apply, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left,
    lintegral_map (show Measurable (fun p => f (meet v w p)) from hf.comp hm) (measurable_prodMk_left.prodMap measurable_prodMk_left)]
  rfl

/-- Positivity of the Jacobian permits cancellation even without an angle
gap. The direction here is the nontrivial one. -/
theorem cancel_crossJac (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w)
    (ρ : Measure A) (σ : Measure B) [SFinite (crossIntensity v w ρ σ)] :
    (volume : Measure CrossPlane).prod (ρ.prod σ) ≪ baseLaw v w ρ σ :=
  Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous' (measurable_crossJac hv hw).aemeasurable
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (sep z.1 z.2)))).ne'))

/-- Disintegration uniqueness on the entire sigma-finite macroscopic base,
by finite restrictions. No normalization of the crossing experiment. -/
theorem ae_eq_of_compProd_eq_sigmaFinite {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] (μ : Measure X) [SigmaFinite μ] (F G : Kernel X Y)
    [IsFiniteKernel F] [IsFiniteKernel G] (he : μ ⊗ₘ F = μ ⊗ₘ G) : F =ᵐ[μ] G := by
  have eqs (i : ℕ) : ∀ᵐ x ∂μ, x ∈ spanningSets μ i → F x = G x := by
    have hS := measurableSet_spanningSets μ i
    rw [← ae_restrict_iff' hS]
    have := isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top μ i).ne
    apply Kernel.ae_eq_of_compProd_eq
    simpa only [← restrict_compProd_base μ _ hS] using congrArg (fun m : Measure (X × Y) =>
      m.restrict (Prod.fst ⁻¹' spanningSets μ i)) he
  exact (ae_all_iff.mpr eqs).mono fun x hx => hx _ (mem_spanningSetsIndex μ x)

/-- A competing disintegration of the same intensity agrees with the given
kernel on the *unweighted* product-a.e. base. In particular it can be compared
a.e. in `q`, product-a.e. in codes, not just at positive-count sites. -/
theorem conditional_eq_of_joint_eq {Y : Type*} [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w) (ρ : Measure A) (σ : Measure B)
    [SFinite ρ] [SFinite σ] [IsFiniteMeasure (crossIntensity v w ρ σ)] (F G : Kernel (MarkedCross A B) Y)
    [IsFiniteKernel F] [IsFiniteKernel G] (he : baseLaw v w ρ σ ⊗ₘ F = baseLaw v w ρ σ ⊗ₘ G) :
    ∀ᵐ q ∂(volume : Measure CrossPlane), ∀ᵐ ab ∂ρ.prod σ, F (q,ab) = G (q,ab) := by
  let μ := baseLaw v w ρ σ
  have : SigmaFinite μ := inferInstanceAs (SigmaFinite (volume.prod (crossIntensity v w ρ σ)))
  have eq := ae_eq_of_compProd_eq_sigmaFinite μ F G he
  exact Measure.ae_ae_of_ae_prod ((cancel_crossJac hv hw sep ρ σ).ae_le eq)

end
end E101.Stationary.JetSample
