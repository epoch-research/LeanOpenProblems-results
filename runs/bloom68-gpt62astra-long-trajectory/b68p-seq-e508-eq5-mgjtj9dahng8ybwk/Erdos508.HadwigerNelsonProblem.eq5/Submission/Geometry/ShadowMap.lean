import Submission.Geometry.Targets

/-! # The transverse shadow of a circular arc

The two angular parameters have tangent columns `I*p` and `I*v`.
At a transverse contact the inverse function theorem therefore gives a full
plane neighborhood, not just points on the target circle.
-/

namespace Erdos508.Geometry
open Set Filter Topology Complex

private theorem deriv_angular_step (p : ℂ) :
    HasStrictDerivAt (fun t : ℝ => (Circle.exp t : ℂ) * p) (I*p) 0 := by
  have h : HasStrictDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa only [ofRealCLM_apply, ofReal_one] using! (ofRealCLM.hasStrictDerivAt (x := 0))
  simpa using ((h.mul_const I).cexp.mul_const p)

private theorem map_angular_sum (x p v : ℂ) (ht : (star p*v).im ≠ 0) :
    map (fun t : ℂ => x + (Circle.exp t.re : ℂ)*p + (Circle.exp t.im : ℂ)*v) (𝓝 0) =
      𝓝 (x+p+v) := by
  let A := reCLM.smulRight (I*p) + imCLM.smulRight (I*v)
  have hf : HasStrictFDerivAt
      (fun t : ℂ => x + (Circle.exp t.re : ℂ)*p + (Circle.exp t.im : ℂ)*v) A 0 :=
    (((deriv_angular_step p).hasStrictFDerivAt.comp 0 reCLM.hasStrictFDerivAt).const_add x).fun_add
      ((deriv_angular_step v).hasStrictFDerivAt.comp 0 imCLM.hasStrictFDerivAt)
  have hd : p.re*v.im - p.im*v.re ≠ 0 := by
    simpa [star_def, mul_im, sub_eq_add_neg] using ht
  have hker : (A : ℂ →ₗ[ℝ] ℂ).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro t h
    change t.re • (I*p) + t.im • (I*v) = 0 at h
    have hr := congrArg re h
    have hi := congrArg im h
    simp only [add_re, smul_re, I_mul_re, smul_eq_mul, zero_re] at hr
    simp only [add_im, smul_im, I_mul_im, smul_eq_mul, zero_im] at hi
    apply Complex.ext
    · apply (mul_eq_zero.mp (_ : t.re * (p.re*v.im - p.im*v.re) = 0)).resolve_right hd
      linear_combination v.re*hr + v.im*hi
    · apply (mul_eq_zero.mp (_ : t.im * (p.re*v.im - p.im*v.re) = 0)).resolve_right hd
      linear_combination -p.re*hr - p.im*hi
  simpa using hf.map_nhds_eq_of_surj (LinearMap.ker_eq_bot_iff_range_eq_top.mp hker)

/-- A name holding on a source arc cannot occur at a transverse unit offset,
not even as a closure incidence. -/
theorem Cover.shadows (C : Cover) : C.Shadows := by
  intro x p v i ha hv ht hmem
  have hmiss : ∀ᶠ y in 𝓝 (x+p+v), y ∉ C.U i := by
    rw [← map_angular_sum x p v ht, eventually_map]
    have hturn : Tendsto (fun t : ℂ => Circle.exp t.re) (𝓝 0) (𝓝 1) := by
      simpa only [Function.comp_def, zero_re, Circle.exp_zero] using
        ((Circle.exp.continuous.comp continuous_re).continuousAt (x := (0 : ℂ))).tendsto
    filter_upwards [hturn.eventually ha] with t hsrc hopen
    apply C.no_open_closure hopen (C.mem_L.mp hsrc)
    simp only [dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, hv, one_mul]
  exact (mem_closure_iff_frequently.mp (C.mem_L.mp hmem)) hmiss

end Erdos508.Geometry
