import Submission.Proof.VelocityReflectBase

/-! # Reading actual derivatives on a real clock -/
namespace Audit104.VelocityReflect
open scoped ComplexConjugate Topology

/-- A locally unit bar along real differentiable trajectories gives the
algebraic first jet used in this development. No complex-time conjugacy. -/
theorem bar_of_real_time {z s : ℝ → ℂ} {v a : ℂ} {t : ℝ} (hz : HasDerivAt z v t)
    (hs : HasDerivAt s a t) (hu : ∀ᶠ r in 𝓝 t, ‖z r - s r‖ = 1) : Bar (s t) a (z t) v := by
  have hzero : HasDerivAt (fun r ↦ ‖z r - s r‖ ^ 2) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (hu.mono fun _ h ↦ by simp [h])
  have h := (hz.sub hs).norm_sq.unique hzero
  change 2 * ((v-a) * conj (z t - s t)).re = 0 at h
  exact ⟨Filter.EventuallyEq.eq_of_nhds (f := fun r ↦ ‖z r - s r‖) (g := fun _ ↦ 1) hu, by linarith⟩

end Audit104.VelocityReflect
