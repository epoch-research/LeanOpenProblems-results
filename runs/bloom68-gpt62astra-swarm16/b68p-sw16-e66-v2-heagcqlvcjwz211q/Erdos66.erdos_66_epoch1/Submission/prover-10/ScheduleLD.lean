import Submission.ScheduleEnvelope

/-! # The rare-event base is far above the density of near sums. -/

namespace Erdos66.Sliding.Chain
open Filter Topology
noncomputable section
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)
variable (hF : ∀ k : ℕ, ((k:ℝ)+1)^2 ≤ F k)
include hF

theorem ld_arg_large (i : ℕ) : (s.r i:ℝ)+1 ≤ s.X i / (s.r i + 1) := by
  apply (le_div_iff₀ (by positivity)).mpr
  simpa [pow_two,X,L] using (hF (s.r i)).trans (s.dom i)

theorem ld_arg_tendsto : Tendsto (fun i ↦ s.X i / (s.r i+1)) atTop atTop := by
  refine tendsto_atTop_mono (fun i ↦ (le_add_of_nonneg_right zero_le_one).trans (s.ld_arg_large hF i)) ?_
  exact tendsto_natCast_atTop_atTop.comp s.rank_tendsto

theorem ldRoot_tendsto : Tendsto s.ldRoot atTop atTop := Real.tendsto_exp_atTop.comp (s.ld_arg_tendsto hF)

theorem ldRoot_dominates (c : ℝ) (hc : 0 ≤ c) : ∀ᶠ j : ℕ in atTop, c * s.L (j+1) ≤ s.ldRoot j := by
  let z (j : ℕ) := s.X j / (s.r j + 1)
  have hz : Tendsto z atTop atTop := s.ld_arg_tendsto hF
  filter_upwards [((Real.tendsto_exp_div_pow_atTop 4).comp hz).eventually_ge_atTop (65*c)] with j h
  change 65*c ≤ Real.exp (z j)/(z j)^4 at h
  have hz1 : 1 ≤ z j := (by linarith only [s.rpos j] : (1:ℝ) ≤ (s.r j:ℝ)+1).trans (s.ld_arg_large hF j)
  have hr := s.rpos j
  have he : z j * (s.r j+1) = s.X j := div_mul_cancel₀ _ (by positivity)
  have hx : s.X j ≤ (z j)^2 := by
    have hp := mul_le_mul_of_nonneg_left (s.ld_arg_large hF j) (zero_le_one.trans hz1)
    change z j * (s.r j + 1) ≤ z j * z j at hp
    linarith only [he, hp]
  have hl : s.L j ≤ (z j)^4 := calc
    _ ≤ s.X j ^ 2 := s.L_le_Xsq j
    _ ≤ ((z j)^2)^2 := by gcongr; exact (s.Xpos j).le
    _ = _ := by ring
  have h2 : (z j)^2 ≤ (z j)^4 := pow_le_pow_right₀ hz1 (by omega)
  have hb : Real.log (s.B j) ≤ 64*s.X j := (s.bound j).2
  have hcj : s.L (j+1) ≤ 65*(z j)^4 := by rw [s.Lstep]; linarith only [hl,hx,h2,hb]
  calc c * s.L (j+1) ≤ c*(65*(z j)^4) := mul_le_mul_of_nonneg_left hcj hc
       _ = (65*c)*(z j)^4 := by ring
       _ ≤ _ := (le_div_iff₀ (by positivity : 0 < (z j)^4)).mp h

end
end Erdos66.Sliding.Chain
