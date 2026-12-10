import Submission.HNLocal.TraceSum

/-! A continuous local choice of one inverse phase near a specified summand.
The choice is made in the frame of the stencil, *before* a common rotation. -/
namespace HNLocal.Stencil
open Set MeasureTheory Filter Metric Complex HNLocal.Trace
open scoped ENNReal Topology

theorem phase_arg_unit (u : ℂ) (hu : ‖u‖ = 1) : phase u.arg = u := by
  simpa [hu,phase] using Complex.norm_mul_exp_arg_mul_I u

private lemma circle_slice (w : ℂ) {a : ℝ} (ha : Real.cos a = ‖w‖/2) :
    ‖w - phase (w.arg + a)‖ = 1 := by
  have hpol : phase w.arg * (‖w‖:ℂ) = w := by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I w
  rw [phase_add,show w - phase w.arg * phase a = phase w.arg * ((‖w‖:ℂ) - phase a) by rw [mul_sub,hpol],
    norm_mul,norm_phase,one_mul]
  have hsq : ‖(‖w‖:ℂ) - phase a‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w),norm_phase]
    simp [phase,ha]; ring
  nlinarith [norm_nonneg ((‖w‖:ℂ) - phase a)]

/-- For `u` a prescribed unit summand of `z`, a small planar displacement `w`
changes its phase by an angular translation tending to zero. No global branch of
`arg` on the unit circle is used. -/
theorem local_summand {u z : ℂ} (hu : ‖u‖ = 1) (hz : 0 < ‖z‖ ∧ ‖z‖ < 2)
    (he : ‖z-u‖ = 1) : ∃ d : ℂ → ℝ, Tendsto d (𝓝 0) (𝓝 0) ∧
      ∀ᶠ w : ℂ in 𝓝 0, ∃ s : ℝ, phase (u.arg + d w) + phase s = z+w := by
  let q := z/u
  let r (w : ℂ) := (z+w)/u
  have hu' : u ≠ 0 := norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
  have hr0 : r 0 = q := by simp [r,q]
  have hn : ‖q‖ = ‖z‖ := by simp [q,hu]
  have hpos := hn.symm ▸ hz.1
  have hsmall := hn.symm ▸ hz.2
  have hch : ‖q-1‖ = 1 := by
    rw [show q-1 = (z-u)/u by dsimp [q]; field_simp, norm_div,he,hu,div_one]
  have hre : q.re * 2 = ‖q‖^2 := by
    have H : ‖q-1‖^2 = 1 := by simp [hch]
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm] at H
    simp at H; linarith
  have hsl : q ∈ Complex.slitPlane := Or.inl (by nlinarith [sq_pos_of_pos hpos])
  have hcos : Real.cos q.arg = ‖q‖ / 2 := by
    rw [Complex.cos_arg (norm_pos_iff.1 hpos)]
    apply (div_eq_iff hpos.ne').2; linarith
  let b (w : ℂ) := if 0 ≤ q.arg then -Real.arccos (‖r w‖/2) else Real.arccos (‖r w‖/2)
  let d (w : ℂ) := (r w).arg + b w
  have hfix : d 0 = 0 := by
    simp only [d,b,hr0,← hcos]
    split <;> rename_i ha
    · rw [Real.arccos_cos ha (Complex.arg_le_pi _)]; ring
    · rw [← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [Complex.neg_pi_lt_arg q])]; ring
  have hr : Continuous r := by dsimp [r]; fun_prop
  have hd : ContinuousAt d 0 := by
    apply ContinuousAt.add
    · exact (Complex.continuousAt_arg (hr0 ▸ hsl)).comp hr.continuousAt
    · dsimp only [b]; split <;> fun_prop
  refine ⟨d,hfix ▸ hd.tendsto,?_⟩
  have hnear : ∀ᶠ w in 𝓝 (0:ℂ), ‖r w‖ < 2 := hr.continuousAt.norm.eventually_lt continuousAt_const (by rwa [hr0])
  filter_upwards [hnear] with w hw
  have hθ : Real.cos (b w) = ‖r w‖ / 2 := by
    let H := Real.cos_arccos (show -1 ≤ ‖r w‖ / 2 by linarith [norm_nonneg (r w)]) (show ‖r w‖ / 2 ≤ 1 by linarith)
    dsimp only [b]; split <;> simpa using H
  have hup : z+w - phase (u.arg+d w) = u*(r w-phase (d w)) := by
    rw [phase_add,phase_arg_unit u hu,mul_sub]; dsimp only [r]; field_simp
  have hother : ‖z+w - phase (u.arg+d w)‖ = 1 := by
    rw [hup,norm_mul,hu,one_mul]; exact circle_slice _ hθ
  refine ⟨(z+w - phase (u.arg+d w)).arg,?_⟩
  rw [phase_arg_unit _ hother]; ring

end HNLocal.Stencil
