import Submission.HN.HNDraft.Flat

/-! Real-valued bounded disk profiles and their contact scores. -/
namespace HNFlat
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal Real
noncomputable section

def B : Set ℂ := closedBall 0 1

def Bμ : Measure ℂ := volume.restrict B

instance : IsFiniteMeasure Bμ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

@[measurability] theorem meas_B : MeasurableSet B := isClosed_closedBall.measurableSet

def J : Set ℝ := Icc (-1) 1

def Jμ : Measure ℝ := volume.restrict J

instance : IsFiniteMeasure Jμ := isFiniteMeasure_restrict.mpr (by unfold J; simp)

@[simp] theorem Jμ_real : Jμ.real univ = 2 := by norm_num [Jμ,J,measureReal_def]

def Ωμ : Measure (ℝ × ℝ) := ang.prod Jμ

instance : IsFiniteMeasure Ωμ := by unfold Ωμ; infer_instance

structure BddDisk (f : ℂ → ℝ) : Prop where
  meas : Measurable f
  range : ∀ z, f z ∈ Icc 0 1
  zero : ∀ z ∉ B, f z = 0

variable {f g : ℂ → ℝ}

def rad (f : ℂ → ℝ) (t r : ℝ) := ∫ s, f (point t r s)

def rfun (f : ℂ → ℝ) (p : ℝ × ℝ) : ℝ := rad f p.1 p.2

theorem point_coords {t r s : ℝ} (hp : point t r s ∈ B) : r ∈ J ∧ s ∈ J := by
  have hnorm : ‖Complex.mk r s‖ ≤ 1 := by simpa [B, mem_closedBall, point, ←Complex.mk_eq_add_mul_I] using hp
  exact ⟨abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm), abs_le.mp ((Complex.abs_im_le_norm _).trans hnorm)⟩

theorem BddDisk.slice_zero (hf : BddDisk f) (t r s : ℝ) (h : s ∉ J) : f (point t r s) = 0 :=
  hf.zero _ (fun h' ↦ h (point_coords h').2)

theorem BddDisk.rad_zero (hf : BddDisk f) (t r : ℝ) (h : r ∉ J) : rad f t r = 0 := by
  have hh (s : ℝ) : f (point t r s) = 0 := hf.zero _ (fun h' ↦ h (point_coords h').1)
  simp [rad,hh]

theorem BddDisk.radJ (hf : BddDisk f) (t r : ℝ) : rad f t r = ∫ s, f (point t r s) ∂Jμ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (fun s hs ↦ hf.slice_zero t r s hs)).symm

theorem BddDisk.slice_int (hf : BddDisk f) (t r : ℝ) : Integrable (fun s ↦ f (point t r s)) := by
  have hJ : Integrable (fun s ↦ f (point t r s)) Jμ :=
    Integrable.of_bound ((hf.meas.comp (by fun_prop)).aestronglyMeasurable) 1 (ae_of_all _ fun s ↦
      (abs_of_nonneg (hf.range _).1).trans_le (hf.range _).2)
  exact IntegrableOn.integrable_of_ae_notMem_eq_zero (s := J) hJ (ae_of_all _ (fun s hs ↦ hf.slice_zero t r s hs))

theorem BddDisk.rad_nonneg (hf : BddDisk f) (t r : ℝ) : 0 ≤ rad f t r := integral_nonneg fun _ ↦ (hf.range _).1

theorem BddDisk.rad_le (hf : BddDisk f) (t r : ℝ) : rad f t r ≤ 2 := by
  rw [hf.radJ]
  have hu : Integrable (fun s ↦ f (point t r s)) Jμ := (hf.slice_int t r).restrict
  simpa using integral_mono hu (integrable_const (μ := Jμ) (1:ℝ)) (fun s ↦ (hf.range _).2)

theorem BddDisk.radE_eq (hf : BddDisk f) (t r : ℝ) :
    radE (ENNReal.ofReal ∘ f) t r = ENNReal.ofReal (rad f t r) :=
  (ofReal_integral_eq_lintegral_ofReal (hf.slice_int t r) (ae_of_all _ fun _ ↦ (hf.range _).1)).symm

@[fun_prop] theorem measurable_rad {X : Type*} [MeasurableSpace X] (hf : Measurable f)
    {t r : X → ℝ} (ht : Measurable t) (hr : Measurable r) : Measurable fun x ↦ rad f (t x) (r x) := by
  unfold rad
  exact (StronglyMeasurable.integral_prod_right (by fun_prop)).measurable

@[fun_prop] theorem measurable_rfun (hf : Measurable f) : Measurable (rfun f) := measurable_rad hf measurable_fst measurable_snd

def kernel (v : ℂ × ℂ) := 2 * ‖v.2 - v.1‖⁻¹

@[fun_prop] theorem measurable_kernel : Measurable kernel := by unfold kernel; fun_prop

@[simp] theorem kernel_nonneg (v : ℂ × ℂ) : 0 ≤ kernel v := by unfold kernel; positivity

/-- The disk kernel identity with its measures already localized to the
bounded profile domains. -/
theorem bilinear_enn (hf : BddDisk f) (hg : BddDisk g) :
    (∫⁻ p, ENNReal.ofReal (rfun f p * rfun g p) ∂Ωμ) =
    ∫⁻ v, ENNReal.ofReal ((f v.1 * g v.2) * kernel v) ∂(Bμ.prod Bμ) := by
  have h := radE_bilinear (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ g)
    (ENNReal.measurable_ofReal.comp hf.meas) (ENNReal.measurable_ofReal.comp hg.meas)
  simp only [hf.radE_eq,hg.radE_eq,Function.comp_apply] at h
  have hme (x y : ℂ) : ENNReal.ofReal ((f x * g y) * kernel (x,y)) =
      ENNReal.ofReal (f x) * ENNReal.ofReal (g y) * (2 * invN (y-x)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (hf.range _).1 (hg.range _).1), ENNReal.ofReal_mul (hf.range _).1,
        kernel, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)), invN]; norm_num
  have mf := hf.meas
  have mg := hg.meas
  rw [Ωμ, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp only [rfun, ENNReal.ofReal_mul (hf.rad_nonneg _ _), hme]
  have h₁ (t : ℝ) : Function.support (fun r ↦ ENNReal.ofReal (rad f t r) * ENNReal.ofReal (rad g t r)) ⊆ J := by
    intro r; contrapose!; intro hr; simp [hf.rad_zero t r hr]
  have h₂ (z : ℂ) : Function.support (fun w ↦ ENNReal.ofReal (f z) * ENNReal.ofReal (g w) * (2*invN (w-z))) ⊆ B := by
    intro w; contrapose!; intro hw; simp [hg.zero w hw]
  have h₃ : Function.support (fun z ↦ ∫⁻ w, ENNReal.ofReal (f z) * ENNReal.ofReal (g w) * (2*invN (w-z))) ⊆ B := by
    intro z; contrapose!; intro hz; simp [hf.zero z hz]
  simp_rw [Jμ, Bμ, setLIntegral_eq_of_support_subset (h₁ _), setLIntegral_eq_of_support_subset (h₂ _),
    setLIntegral_eq_of_support_subset h₃]
  exact h

theorem rprod_int (hf : BddDisk f) (hg : BddDisk g) :
    Integrable (fun p ↦ rfun f p * rfun g p) Ωμ := by
  have mf := hf.meas; have mg := hg.meas
  apply Integrable.of_bound (by fun_prop) 4
  apply ae_of_all; intro p
  change |rad f _ _ * rad g _ _| ≤ 4
  rw [abs_of_nonneg (mul_nonneg (hf.rad_nonneg ..) (hg.rad_nonneg ..))]
  exact (mul_le_mul (hf.rad_le ..) (hg.rad_le ..) (hg.rad_nonneg ..) (by norm_num)).trans (by norm_num)

theorem kernel_int : Integrable kernel (Bμ.prod Bμ) := by
  classical
  let u := B.indicator (fun _ ↦ (1:ℝ))
  have hu : BddDisk u :=
    ⟨measurable_const.indicator meas_B,fun x ↦ by by_cases h : x ∈ B <;> simp [u,h],
      fun x h ↦ by simp [u,h]⟩
  have hxy : ∀ᵐ v ∂Bμ.prod Bμ, v ∈ B ×ˢ B := by
    rw [Bμ,Measure.prod_restrict]; exact ae_restrict_mem (meas_B.prod meas_B)
  have heq : (∫⁻ v, ENNReal.ofReal (kernel v) ∂Bμ.prod Bμ) =
      ∫⁻ v, ENNReal.ofReal ((u v.1 * u v.2)*kernel v) ∂Bμ.prod Bμ := by
    apply lintegral_congr_ae
    filter_upwards [hxy] with v hv
    simp [u,hv.1,hv.2]
  refine ⟨measurable_kernel.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ kernel_nonneg)).mpr ?_⟩
  rw [heq,← bilinear_enn hu hu]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ mul_nonneg (hu.rad_nonneg ..) (hu.rad_nonneg ..))).mp
    (rprod_int hu hu).hasFiniteIntegral

/-- Covariance expressed as an integral on the independent variables `(z,w)`
against one fixed `L¹` kernel. -/
theorem bilinear_real (hf : BddDisk f) (hg : BddDisk g) :
    (∫ p, rfun f p * rfun g p ∂Ωμ) = ∫ v, (f v.1*g v.2)*kernel v ∂Bμ.prod Bμ := by
  have mf := hf.meas; have mg := hg.meas
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p ↦ rfun f p * rfun g p) (ae_of_all _ (fun _ ↦ mul_nonneg (hf.rad_nonneg ..) (hg.rad_nonneg ..)))
    (show AEStronglyMeasurable (fun p ↦ rfun f p * rfun g p) Ωμ by fun_prop), bilinear_enn hf hg]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := Bμ.prod Bμ) (ae_of_all _ (fun v ↦ mul_nonneg
    (mul_nonneg (hf.range v.1).1 (hg.range v.2).1) (kernel_nonneg v))) (by fun_prop)).symm

end
end HNFlat
