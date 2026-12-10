import Mathlib
import Submission.HN12.CycleShapes

/-! The unnormalized flat Radon normal operator in the complex plane, directly
from Fubini and polar coordinates. -/
namespace HNFlat
open MeasureTheory Set ENNReal Complex
open scoped Topology ENNReal Real

noncomputable section

def cis (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

def angles : Set ℝ := Ioo (-Real.pi) Real.pi

def ang : Measure ℝ := volume.restrict angles

instance : IsFiniteMeasure ang := isFiniteMeasure_restrict.mpr <| by unfold angles; simp

@[fun_prop] theorem cont_cis : Continuous cis := by unfold cis; fun_prop

@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by simp [cis, Complex.norm_exp]

def invN (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal ‖z‖⁻¹

@[fun_prop] theorem measurable_invN : Measurable invN := by unfold invN; fun_prop

@[simp] theorem invN_rotate (u : ℂ) (h : ‖u‖ = 1) (z : ℂ) : invN (u*z) = invN z := by
  simp [invN,h]

theorem rotate (u : ℂ) (hu : ‖u‖ = 1) : MeasurePreserving (fun z : ℂ ↦ u*z) := by
  let a : Circle := ⟨u, (by simpa [Submonoid.unitSphere] using hu)⟩
  exact (_root_.rotation a).measurePreserving

theorem polar_positive (h : ℂ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ t, ∫⁻ s in Ioi (0:ℝ), h (s * cis t) ∂volume ∂ang) = ∫⁻ z, invN z * h z := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hm : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  change _ = ∫⁻ p in (Ioi (0:ℝ) ×ˢ angles), _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod_symm _ (by fun_prop)]
  apply lintegral_congr
  intro t
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have h0 : 0 < s := hs
  simp only [Complex.norm_polarCoord_symm, invN, abs_of_pos h0, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul h0.le, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one, one_mul]
  congr 1
  simp [cis, Complex.exp_mul_I]

/-- Splitting a signed real radius into its two half-lines. -/
theorem lintegral_full_axis (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ s, H s) = (∫⁻ s in Ioi (0:ℝ), H (-s)) + ∫⁻ s in Ioi (0:ℝ), H s := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Iio (a := (0:ℝ)))).lintegral_comp hH
  have hN : (fun s : ℝ ↦ -s) ⁻¹' Iio 0 = Ioi 0 := by ext; simp
  rw [hN, restrict_Iio_eq_restrict_Iic] at h
  rw [h, ← lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl), Iic_union_Ioi, setLIntegral_univ]

theorem polar_positive_rotate (u : ℂ) (hu : ‖u‖ = 1) (h : ℂ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ t, ∫⁻ s in Ioi (0:ℝ), h (u*(s * cis t)) ∂volume ∂ang) = ∫⁻ z, invN z * h z := by
  rw [polar_positive (fun z ↦ h (u*z)) (by fun_prop)]
  simpa only [invN_rotate _ hu] using (rotate u hu).lintegral_comp
    (show Measurable fun z ↦ invN z * h z by fun_prop)

/-- A signed line through the origin averaged over a full turn gives the
planar density `2/‖z‖`. A fixed unit rotation factor is harmless. -/
theorem polar_axis (u : ℂ) (hu : ‖u‖ = 1) (h : ℂ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ t, ∫⁻ s : ℝ, h (u*(s * cis t)) ∂volume ∂ang) = 2 * ∫⁻ z, invN z * h z := by
  have spl (t : ℝ) : (∫⁻ s : ℝ, h (u*(s*cis t))) =
      (∫⁻ s : ℝ in Ioi 0, h ((-u)*(s*cis t))) + (∫⁻ s : ℝ in Ioi 0, h (u*(s*cis t))) := by
    simpa only [Complex.ofReal_neg, neg_mul, mul_neg] using
      lintegral_full_axis (fun s : ℝ ↦ h (u*((s:ℂ)*cis t))) (by fun_prop)
  simp_rw [spl]
  rw [lintegral_add_left (by fun_prop)]
  rw [polar_positive_rotate (-u) (by simpa using hu) h hh, polar_positive_rotate u hu h hh, two_mul]

def point (t r s : ℝ) : ℂ := cis t * (r + s * Complex.I)

@[fun_prop] lemma point_cont {X : Type*} [TopologicalSpace X] {t r s : X → ℝ}
    (ht : Continuous t) (hr : Continuous r) (hs : Continuous s) :
    Continuous (fun x ↦ point (t x) (r x) (s x)) := by unfold point; fun_prop

@[fun_prop] lemma point_mble {X : Type*} [MeasurableSpace X] {t r s : X → ℝ}
    (ht : Measurable t) (hr : Measurable r) (hs : Measurable s) :
    Measurable (fun x ↦ point (t x) (r x) (s x)) := by unfold point; fun_prop

theorem plane_line (t : ℝ) : MeasurePreserving (fun p : ℝ × ℝ ↦ point t p.1 p.2) := by
  have h := (rotate _ (norm_cis t)).comp Complex.volume_preserving_equiv_real_prod.symm
  convert h using 1
  funext p
  simp [Function.comp_apply,point,Complex.mk_eq_add_mul_I]

def radE (f : ℂ → ℝ≥0∞) (t r : ℝ) := ∫⁻ s, f (point t r s)

@[fun_prop] theorem measurable_radE {f : ℂ → ℝ≥0∞} (hf : Measurable f)
    {X : Type*} [MeasurableSpace X] {t r : X → ℝ} (ht : Measurable t) (hr : Measurable r) :
    Measurable (fun x ↦ radE f (t x) (r x)) := by
  unfold radE
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

lemma point_shift (t r s d : ℝ) : point t r (s+d) = point t r s + Complex.I * (d*cis t) := by
  unfold point
  rw [Complex.ofReal_add]
  ring

/-- The unrestricted flat two-function Radon identity. A lower integral is used
to avoid any decay or integrability assumptions on the two functions. -/
theorem radE_bilinear (f g : ℂ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ t, ∫⁻ r, radE f t r * radE g t r ∂volume ∂ang) =
      ∫⁻ z, ∫⁻ w, f z * g w * (2 * invN (w-z)) := by
  let A (z : ℂ) (t : ℝ) := ∫⁻ d : ℝ, f z * g (z + Complex.I*(d*cis t))
  have AP {X : Type} [MeasurableSpace X] {z : X → ℂ} {t : X → ℝ}
      (hz : Measurable z) (ht : Measurable t) : Measurable fun x ↦ A (z x) (t x) := by
    dsimp only [A]
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop
  have eq1 (t r : ℝ) : radE f t r * radE g t r = ∫⁻ s, A (point t r s) t := by
    rw [radE, ← lintegral_mul_const _ (by fun_prop)]
    apply lintegral_congr; intro s
    have hs := lintegral_add_left_eq_self (μ := volume) (fun d : ℝ ↦ g (point t r d)) s
    dsimp [A,radE]
    rw [← hs, ← lintegral_const_mul _ (by fun_prop)]
    simp_rw [point_shift]
  have eq2 (t : ℝ) : (∫⁻ r, ∫⁻ s, A (point t r s) t) = ∫⁻ z, A z t := by
    calc _ = ∫⁻ p : ℝ × ℝ, A (point t p.1 p.2) t :=
            (lintegral_prod _ (AP (by fun_prop) measurable_const).aemeasurable).symm
         _ = _ := (plane_line t).lintegral_comp (show Measurable fun z : ℂ ↦ A z t from
            AP (z := id) (t := fun _ ↦ t) measurable_id measurable_const)
  simp_rw [eq1, eq2]
  rw [lintegral_lintegral_swap (AP measurable_snd measurable_fst).aemeasurable]
  apply lintegral_congr; intro z
  dsimp only [A]
  have fac (t : ℝ) : (∫⁻ d : ℝ, f z * g (z + Complex.I*(d*cis t))) =
      f z * ∫⁻ d : ℝ, g (z + Complex.I*(d*cis t)) := lintegral_const_mul _ (by fun_prop)
  simp_rw [fac]
  rw [lintegral_const_mul _ (by fun_prop), polar_axis Complex.I Complex.norm_I (fun v ↦ g (z+v)) (by fun_prop)]
  have hz := lintegral_add_left_eq_self (μ := volume) (fun w ↦ invN (w-z) * g w) z
  simp only [add_sub_cancel_left] at hz
  rw [hz, ← mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr; intro w; ring

end
end HNFlat
