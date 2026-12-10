import Submission.PrimeDistribution.RectangleIntegral
import Submission.PrimeDistribution.Laplace
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Rectangular contours for Newman's Tauberian theorem

We use the kernel `1 / z + z / R^2`, which vanishes at `±R * I`.
Each of the right and left three-edge contours contributes at most `12 * M / R`
under the corresponding Laplace estimate. The continued function's left-hand
contour tends to zero by dominated convergence.
-/

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace Erdos241.PrimeDistribution

lemma re_add_im_ne_zero_of_im {x y : ℝ} (hy : y ≠ 0) : (x : ℂ) + y * I ≠ 0 := by
  intro h
  exact hy (by simpa using congrArg Complex.im h)

lemma re_add_im_ne_zero_of_re {x y : ℝ} (hx : x ≠ 0) : (x : ℂ) + y * I ≠ 0 := by
  intro h
  exact hx (by simpa using congrArg Complex.re h)

noncomputable def rightContour (f : ℂ → ℂ) (R : ℝ) : ℂ :=
  (∫ x in (0 : ℝ)..R, f (x - R * I)) -
  (∫ x in (0 : ℝ)..R, f (x + R * I)) +
  I * ∫ y in -R..R, f (R + y * I)

noncomputable def leftContour (f : ℂ → ℂ) (a R : ℝ) : ℂ :=
  (∫ x in a..0, f (x - R * I)) -
  (∫ x in a..0, f (x + R * I)) -
  I * ∫ y in -R..R, f (a + y * I)

lemma borderIntegrable_div {f : ℂ → ℂ} {a R : ℝ} (ha : a < 0) (hR : 0 < R)
    (hf : ContinuousOn f (Icc a R ×ℂ Icc (-R) R)) :
    RectangleBorderIntegrable (fun z => f z / z) ⟨a, -R⟩ ⟨R, R⟩ := by
  have haR : a ≤ R := ha.le.trans hR.le
  have hRR : -R ≤ R := by linarith
  have hmem (x y : ℝ) (hx : x ∈ Icc a R) (hy : y ∈ Icc (-R) R) :
      (x : ℂ) + y * I ∈ Icc a R ×ℂ Icc (-R) R := by simpa [mem_reProdIm] using And.intro hx hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable
  · apply ContinuousOn.div (hf.comp (by fun_prop) ?_) (by fun_prop)
    · intro x hx
      simpa using (re_add_im_ne_zero_of_im (x := x) (neg_ne_zero.mpr hR.ne'))
    · intro x hx
      exact hmem x (-R) (by simpa [uIcc_of_le haR] using hx) ⟨le_rfl, hRR⟩
  · apply ContinuousOn.div (hf.comp (by fun_prop) ?_) (by fun_prop)
    · intro x hx
      exact re_add_im_ne_zero_of_im hR.ne'
    · intro x hx
      exact hmem x R (by simpa [uIcc_of_le haR] using hx) ⟨hRR, le_rfl⟩
  · apply ContinuousOn.div (hf.comp (by fun_prop) ?_) (by fun_prop)
    · intro y hy
      exact re_add_im_ne_zero_of_re hR.ne'
    · intro y hy
      exact hmem R y ⟨haR, le_rfl⟩ (by simpa [uIcc_of_le hRR] using hy)
  · apply ContinuousOn.div (hf.comp (by fun_prop) ?_) (by fun_prop)
    · intro y hy
      exact re_add_im_ne_zero_of_re ha.ne
    · intro y hy
      exact hmem a y ⟨le_rfl, haR⟩ (by simpa [uIcc_of_le hRR] using hy)

lemma rectangle_cauchy {f : ℂ → ℂ} {a R : ℝ} (ha : a < 0) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Icc a R ×ℂ Icc (-R) R)) :
    rectangleIntegral (fun z => f z / z) ⟨a, -R⟩ ⟨R, R⟩ =
      2 * Real.pi * I * f 0 := by
  have haR : a ≤ R := ha.le.trans hR.le
  have hRR : -R ≤ R := by linarith
  have hnhds : (Icc a R ×ℂ Icc (-R) R) ∈ 𝓝 (0 : ℂ) := by
    apply mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      (show (0 : ℂ) ∈ Ioo a R ×ℂ Ioo (-R) R by
        simp only [mem_reProdIm, zero_re, zero_im, mem_Ioo]
        exact ⟨⟨ha, hR⟩, ⟨neg_neg_of_pos hR, hR⟩⟩))
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hd : DifferentiableOn ℂ (dslope f 0) (Icc a R ×ℂ Icc (-R) R) :=
    (Complex.differentiableOn_dslope hnhds).mpr hf
  have hd' : DifferentiableOn ℂ (dslope f 0)
      (uIcc a R ×ℂ uIcc (-R) R) := by simpa [uIcc_of_le haR, uIcc_of_le hRR] using hd
  have hz : rectangleIntegral (dslope f 0) ⟨a, -R⟩ ⟨R, R⟩ = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ _ _ hd'
  have hfint := borderIntegrable_div ha hR hf.continuousOn
  have hcint := borderIntegrable_div ha hR (continuousOn_const (c := f 0))
  have heq : rectangleIntegral (fun z => f z / z - f 0 / z) ⟨a, -R⟩ ⟨R, R⟩ = 0 := by
    refine Eq.trans ?_ hz
    have he (z : ℂ) (hz : z ≠ 0) : f z / z - f 0 / z = dslope f 0 z := by
      rw [dslope_of_ne f hz, slope_def_field, sub_zero, sub_div]
    apply rectangleIntegral_congr
    · intro t ht
      apply he
      simpa using re_add_im_ne_zero_of_im (x := t) (neg_ne_zero.mpr hR.ne')
    · intro t ht
      exact he _ (re_add_im_ne_zero_of_im hR.ne')
    · intro t ht
      exact he _ (re_add_im_ne_zero_of_re hR.ne')
    · intro t ht
      exact he _ (re_add_im_ne_zero_of_re ha.ne)

  rw [hfint.sub hcint, rectangleIntegral_const_div_id ha (neg_neg_of_pos hR) hR hR] at heq
  have hcomm : 2 * I * (Real.pi : ℂ) * f 0 = 2 * Real.pi * I * f 0 := by ring
  exact sub_eq_zero.mp heq |>.trans hcomm

noncomputable def newmanKernel (R : ℝ) (z : ℂ) : ℂ := z⁻¹ + z / (R : ℂ)^2

lemma newmanKernel_eq {R : ℝ} {z : ℂ} :
    newmanKernel R z = (1 + z^2 / (R : ℂ)^2) / z := by
  by_cases hz : z = 0
  · simp [hz, newmanKernel]
  · unfold newmanKernel
    field_simp

lemma norm_newmanKernel_vertical {R x y : ℝ} (hR : 0 < R)
    (hx : |x| = R) (hy : |y| ≤ R) :
    ‖newmanKernel R ((x : ℂ) + y * I)‖ ≤ 3 / R := by
  have hlow : R ≤ ‖(x : ℂ) + y * I‖ := by
    simpa [hx] using abs_re_le_norm ((x : ℂ) + y * I)
  have hupp : ‖(x : ℂ) + y * I‖ ≤ 2 * R := by
    calc
      _ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |y| := by simp
      _ ≤ 2 * R := by rw [hx]; linarith
  calc
    _ ≤ ‖((x : ℂ) + y * I)⁻¹‖ + ‖((x : ℂ) + y * I) / (R : ℂ)^2‖ := norm_add_le _ _
    _ = 1 / ‖(x : ℂ) + y * I‖ + ‖(x : ℂ) + y * I‖ / R^2 := by
      simp [norm_pow, abs_of_pos hR, one_div]
    _ ≤ 1 / R + (2 * R) / R^2 := by gcongr
    _ = 3 / R := by field_simp; ring

lemma norm_newmanKernel_horizontal {R x y : ℝ} (hR : 0 < R)
    (hx : |x| ≤ R) (hy : |y| = R) :
    ‖newmanKernel R ((x : ℂ) + y * I)‖ ≤ 3 * |x| / R^2 := by
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hz0 : (x : ℂ) + y * I ≠ 0 := re_add_im_ne_zero_of_im (by
    intro h; simp [h] at hy; linarith)
  have hy2 : (y : ℂ)^2 = (R : ℂ)^2 := by
    exact_mod_cast (show y^2 = R^2 by nlinarith [sq_abs y])
  have heq : newmanKernel R ((x : ℂ) + y * I) =
      ((x : ℂ) * ((x : ℂ) + 2 * y * I)) /
        ((R : ℂ)^2 * ((x : ℂ) + y * I)) := by
    unfold newmanKernel
    field_simp
    ring_nf
    simp only [I_sq]
    linear_combination -hy2
  have hlow : R ≤ ‖(x : ℂ) + y * I‖ := by
    simpa [hy] using abs_im_le_norm ((x : ℂ) + y * I)
  have hupp : ‖(x : ℂ) + 2 * y * I‖ ≤ 3 * R := by
    calc
      _ ≤ ‖(x : ℂ)‖ + ‖2 * (y : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * |y| := by simp
      _ ≤ 3 * R := by rw [hy]; linarith
  rw [heq, norm_div, norm_mul, norm_mul, norm_pow, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
  calc
    _ ≤ (|x| * (3 * R)) / (R^2 * R) := by gcongr
    _ = 3 * |x| / R^2 := by field_simp

lemma norm_rightContour_le {f : ℂ → ℂ} {R C : ℝ} (hR : 0 < R)
    (hb : ∀ x ∈ Ioc 0 R, ‖f ((x : ℂ) - R * I)‖ ≤ C)
    (ht : ∀ x ∈ Ioc 0 R, ‖f ((x : ℂ) + R * I)‖ ≤ C)
    (hv : ∀ y ∈ Ioc (-R) R, ‖f ((R : ℂ) + y * I)‖ ≤ C) :
    ‖rightContour f R‖ ≤ 4 * R * C := by
  have hb' := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := R) (C := C) (f := fun x => f ((x : ℂ) - R * I))
    (by simpa [uIoc_of_le hR.le] using hb)
  have ht' := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := R) (C := C) (f := fun x => f ((x : ℂ) + R * I))
    (by simpa [uIoc_of_le hR.le] using ht)
  have hv' := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -R) (b := R) (C := C) (f := fun y => f ((R : ℂ) + y * I))
    (by simpa [uIoc_of_le (show -R ≤ R by linarith)] using hv)
  simp only [sub_zero, abs_of_pos hR, sub_neg_eq_add,
    ← two_mul, abs_of_pos (mul_pos two_pos hR)] at hb' ht' hv'
  unfold rightContour
  have hn := (norm_add_le
    ((∫ x in (0 : ℝ)..R, f (x - R * I)) - ∫ x in (0 : ℝ)..R, f (x + R * I))
    (I * ∫ y in -R..R, f (R + y * I)))
  have hn2 := norm_sub_le (∫ x in (0 : ℝ)..R, f (x - R * I))
    (∫ x in (0 : ℝ)..R, f (x + R * I))
  simp only [norm_mul, norm_I, one_mul] at hn
  linarith

lemma norm_leftContour_le {f : ℂ → ℂ} {R C : ℝ} (hR : 0 < R)
    (hb : ∀ x ∈ Ioc (-R) 0, ‖f ((x : ℂ) - R * I)‖ ≤ C)
    (ht : ∀ x ∈ Ioc (-R) 0, ‖f ((x : ℂ) + R * I)‖ ≤ C)
    (hv : ∀ y ∈ Ioc (-R) R, ‖f ((-R : ℝ) + y * I)‖ ≤ C) :
    ‖leftContour f (-R) R‖ ≤ 4 * R * C := by
  have hb' := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -R) (b := 0) (C := C) (f := fun x => f ((x : ℂ) - R * I))
    (by simpa [uIoc_of_le (show -R ≤ 0 by linarith)] using hb)
  have ht' := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -R) (b := 0) (C := C) (f := fun x => f ((x : ℂ) + R * I))
    (by simpa [uIoc_of_le (show -R ≤ 0 by linarith)] using ht)
  have hv' := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -R) (b := R) (C := C) (f := fun y => f ((-R : ℝ) + y * I))
    (by simpa [uIoc_of_le (show -R ≤ R by linarith)] using hv)
  simp only [zero_add, abs_of_pos hR, sub_neg_eq_add,
    ← two_mul, abs_of_pos (mul_pos two_pos hR)] at hb' ht' hv'
  unfold leftContour
  have hn := (norm_sub_le
    ((∫ x in (-R : ℝ)..0, f (x - R * I)) - ∫ x in (-R : ℝ)..0, f (x + R * I))
    (I * ∫ y in -R..R, f (-R + y * I)))
  have hn2 := norm_sub_le (∫ x in (-R : ℝ)..0, f (x - R * I))
    (∫ x in (-R : ℝ)..0, f (x + R * I))
  simp only [norm_mul, norm_I, one_mul] at hn
  simp only [ofReal_neg] at hv' ⊢
  linarith

lemma norm_mul_newmanKernel_horizontal {H : ℂ → ℂ} {M R x y : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) (hx : |x| ≤ R) (hy : |y| = R)
    (hH : x ≠ 0 → ‖H ((x : ℂ) + y * I)‖ ≤ M / |x|) :
    ‖H ((x : ℂ) + y * I) * newmanKernel R ((x : ℂ) + y * I)‖ ≤ 3 * M / R^2 := by
  have hk := norm_newmanKernel_horizontal hR hx hy
  by_cases hx0 : x = 0
  · simp only [hx0, abs_zero, mul_zero, zero_div] at hk
    have hk0 := norm_le_zero_iff.mp hk
    simp only [hx0] at ⊢ hk0
    rw [hk0, mul_zero, norm_zero]
    positivity
  · have ha : |x| ≠ 0 := abs_ne_zero.mpr hx0
    rw [norm_mul]
    calc
      _ ≤ (M / |x|) * (3 * |x| / R^2) :=
        mul_le_mul (hH hx0) hk (norm_nonneg _) (div_nonneg hM (abs_nonneg _))
      _ = _ := by field_simp

lemma norm_mul_newmanKernel_vertical {H : ℂ → ℂ} {M R x y : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) (hx : |x| = R) (hy : |y| ≤ R)
    (hH : ‖H ((x : ℂ) + y * I)‖ ≤ M / R) :
    ‖H ((x : ℂ) + y * I) * newmanKernel R ((x : ℂ) + y * I)‖ ≤ 3 * M / R^2 := by
  rw [norm_mul]
  calc
    _ ≤ (M / R) * (3 / R) :=
      mul_le_mul hH (norm_newmanKernel_vertical hR hx hy) (norm_nonneg _) (div_nonneg hM hR.le)
    _ = _ := by ring

lemma norm_rightContour_mul_newmanKernel {H : ℂ → ℂ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R)
    (hH : ∀ z : ℂ, 0 < z.re → ‖H z‖ ≤ M / z.re) :
    ‖rightContour (fun z => H z * newmanKernel R z) R‖ ≤ 12 * M / R := by
  have hh (x y : ℝ) (hx : x ∈ Ioc 0 R) (hy : |y| = R) :
      ‖H ((x : ℂ) + y * I) * newmanKernel R ((x : ℂ) + y * I)‖ ≤ 3 * M / R^2 := by
    apply norm_mul_newmanKernel_horizontal hM hR (by rw [abs_of_pos hx.1]; exact hx.2) hy
    intro _
    simpa [abs_of_pos hx.1] using hH ((x : ℂ) + y * I) (by simpa using hx.1)
  have hb := norm_rightContour_le (f := fun z => H z * newmanKernel R z) hR
    (fun x hx => by simpa [ofReal_neg, sub_eq_add_neg] using hh x (-R) hx (by simp [hR.le]))
    (fun x hx => hh x R hx (abs_of_pos hR))
    (fun y hy => norm_mul_newmanKernel_vertical hM hR (abs_of_pos hR)
      (abs_le.mpr ⟨hy.1.le, hy.2⟩) (by simpa using hH ((R : ℂ) + y * I) (by simpa using hR)))
  convert hb using 1
  field_simp
  ring

lemma norm_leftContour_mul_newmanKernel {H : ℂ → ℂ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R)
    (hH : ∀ z : ℂ, z.re < 0 → ‖H z‖ ≤ M / (-z.re)) :
    ‖leftContour (fun z => H z * newmanKernel R z) (-R) R‖ ≤ 12 * M / R := by
  have hh (x y : ℝ) (hx : x ∈ Ioc (-R) 0) (hy : |y| = R) :
      ‖H ((x : ℂ) + y * I) * newmanKernel R ((x : ℂ) + y * I)‖ ≤ 3 * M / R^2 := by
    apply norm_mul_newmanKernel_horizontal hM hR (by rw [abs_of_nonpos hx.2]; linarith [hx.1]) hy
    intro hx0
    have hxn : x < 0 := lt_of_le_of_ne hx.2 hx0
    simpa [abs_of_neg hxn] using hH ((x : ℂ) + y * I) (by simpa using hxn)
  have hb := norm_leftContour_le (f := fun z => H z * newmanKernel R z) hR
    (fun x hx => by simpa [ofReal_neg, sub_eq_add_neg] using hh x (-R) hx (by simp [hR.le]))
    (fun x hx => hh x R hx (abs_of_pos hR))
    (fun y hy => norm_mul_newmanKernel_vertical hM hR (by simp [hR.le] : |(-R : ℝ)| = R)
      (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      (by simpa using hH ((-R : ℝ) + y * I) (by simpa using neg_neg_of_pos hR)))
  convert hb using 1
  field_simp
  ring

/-- Dominated convergence along a path in the open left half-plane, allowing
measure-zero contact with its boundary. -/
lemma tendsto_intervalIntegral_exp_mul {z H : ℝ → ℂ} {a b : ℝ}
    (hz : ContinuousOn z (uIcc a b)) (hH : ContinuousOn H (uIcc a b))
    (hneg : ∀ᵐ x : ℝ, x ∈ uIoc a b → (z x).re < 0) :
    Tendsto (fun T : ℝ => ∫ x in a..b, Complex.exp (T * z x) * H x) atTop (𝓝 0) := by
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := a) (b := b) (f := fun _ => (0 : ℂ)) (fun x => ‖H x‖)
    (Eventually.of_forall fun T =>
      (((continuousOn_const.mul hz).cexp.mul hH).intervalIntegrable.aestronglyMeasurable_restrict_uIoc))
    (show ∀ᶠ T : ℝ in atTop, ∀ᵐ x : ℝ,
        x ∈ uIoc a b → ‖Complex.exp (T * z x) * H x‖ ≤ ‖H x‖ from by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      filter_upwards [hneg] with x hx
      intro hmem
      rw [norm_mul, norm_exp]
      have he : (↑T * z x).re ≤ 0 := by simpa using mul_nonpos_of_nonneg_of_nonpos hT (hx hmem).le
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr he) (norm_nonneg _)).trans_eq
        (one_mul _))
    hH.norm.intervalIntegrable
    (by
      filter_upwards [hneg] with x hx
      intro hmem
      have he : Tendsto (fun T : ℝ => Complex.exp (T * z x)) atTop (𝓝 0) := by
        apply Complex.tendsto_exp_nhds_zero_iff.mpr
        simpa [Complex.mul_re, mul_comm] using
          (tendsto_id.const_mul_atTop_of_neg (hx hmem) :
            Tendsto (fun T : ℝ => (z x).re * T) atTop atBot)
      simpa using he.mul_const (H x))
  simpa using hlim

lemma tendsto_leftContour_exp_mul {H : ℂ → ℂ} {a R : ℝ} (ha : a < 0) (hR : 0 < R)
    (hb : ContinuousOn (fun x : ℝ => H ((x : ℂ) - R * I)) (Icc a 0))
    (ht : ContinuousOn (fun x : ℝ => H ((x : ℂ) + R * I)) (Icc a 0))
    (hv : ContinuousOn (fun y : ℝ => H ((a : ℂ) + y * I)) (Icc (-R) R)) :
    Tendsto (fun T : ℝ => leftContour (fun z => Complex.exp (T * z) * H z) a R)
      atTop (𝓝 0) := by
  have hneg (y : ℝ) : ∀ᵐ x : ℝ, x ∈ uIoc a 0 → ((x : ℂ) + y * I).re < 0 := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    intro hmem
    have hle : x ≤ 0 := (by simpa [uIoc_of_le ha.le] using hmem : x ∈ Ioc a 0).2
    simpa using lt_of_le_of_ne hle hx
  have hb' := tendsto_intervalIntegral_exp_mul (a := a) (b := 0)
    (H := fun x : ℝ => H ((x : ℂ) - R * I))
    (z := fun x : ℝ => (x : ℂ) - R * I) (by fun_prop)
    (by simpa [uIcc_of_le ha.le] using hb)
    (by simpa [ofReal_neg, sub_eq_add_neg] using hneg (-R))
  have ht' := tendsto_intervalIntegral_exp_mul (a := a) (b := 0)
    (H := fun x : ℝ => H ((x : ℂ) + R * I))
    (z := fun x : ℝ => (x : ℂ) + R * I) (by fun_prop)
    (by simpa [uIcc_of_le ha.le] using ht) (hneg R)
  have hv' := tendsto_intervalIntegral_exp_mul (a := -R) (b := R)
    (H := fun y : ℝ => H ((a : ℂ) + y * I))
    (z := fun y : ℝ => (a : ℂ) + y * I) (by fun_prop)
    (by simpa [uIcc_of_le (show -R ≤ R by linarith)] using hv)
    (Eventually.of_forall fun y _ => by simpa using ha)
  simpa [leftContour] using (hb'.sub ht').sub (hv'.const_mul I)

def RightContourIntegrable (f : ℂ → ℂ) (R : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) - R * I)) volume 0 R ∧
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + R * I)) volume 0 R ∧
  IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R

lemma rightContourIntegrable_of_border {f : ℂ → ℂ} {a R : ℝ}
    (ha : a ≤ 0) (hR : 0 ≤ R) (hf : RectangleBorderIntegrable f ⟨a, -R⟩ ⟨R, R⟩) :
    RightContourIntegrable f R := by
  have hsub : uIcc (0 : ℝ) R ⊆ uIcc a R := by
    simp only [uIcc_of_le hR, uIcc_of_le (ha.trans hR)]
    exact Icc_subset_Icc_left ha
  refine ⟨?_, ?_, hf.2.2.1⟩
  · simpa [ofReal_neg, sub_eq_add_neg] using hf.1.mono_set hsub
  · exact hf.2.1.mono_set hsub

lemma rightContour_sub {f g : ℂ → ℂ} {R : ℝ}
    (hf : RightContourIntegrable f R) (hg : RightContourIntegrable g R) :
    rightContour (fun z => f z - g z) R = rightContour f R - rightContour g R := by
  unfold rightContour
  rw [intervalIntegral.integral_sub hf.1 hg.1,
    intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2 hg.2.2]
  ring

lemma rectangleIntegral_eq_left_add_right {f : ℂ → ℂ} {a R : ℝ}
    (ha : a ≤ 0) (hR : 0 ≤ R) (hf : RectangleBorderIntegrable f ⟨a, -R⟩ ⟨R, R⟩) :
    rectangleIntegral f ⟨a, -R⟩ ⟨R, R⟩ = leftContour f a R + rightContour f R := by
  have hright := rightContourIntegrable_of_border ha hR hf
  have hsub : uIcc a (0 : ℝ) ⊆ uIcc a R := by
    simp only [uIcc_of_le ha, uIcc_of_le (ha.trans hR)]
    exact Icc_subset_Icc_right hR
  have hleftB : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) - R * I)) volume a 0 := by
    simpa [ofReal_neg, sub_eq_add_neg] using hf.1.mono_set hsub
  have hleftT : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + R * I)) volume a 0 :=
    hf.2.1.mono_set hsub
  have hb := intervalIntegral.integral_add_adjacent_intervals hleftB hright.1
  have ht := intervalIntegral.integral_add_adjacent_intervals hleftT hright.2.1
  simp only [rectangleIntegral, horizontalIntegral, verticalSegmentIntegral,
    ofReal_neg, neg_mul, ← sub_eq_add_neg, smul_eq_mul]
  change (∫ x in a..R, f (x - R * I)) - (∫ x in a..R, f (x + R * I)) +
    I * (∫ y in -R..R, f (R + y * I)) - I * (∫ y in -R..R, f (a + y * I)) = _
  rw [← hb, ← ht]
  simp only [leftContour, rightContour]
  ring

end Erdos241.PrimeDistribution
