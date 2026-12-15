import Submission.J.Base

noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology MeasureTheory
open scoped ContDiff Convolution
variable {ι : Type} [Fintype ι] {r : ℝ} {f : FieldV ι}

def retro (f : FieldV ι) (p w : Pt) :=
  (3:ℝ) • f (p-w) - (3:ℝ) • f (p - (2:ℝ) • w) + f (p - (3:ℝ) • w)

private def avg (φ : ContDiffBump (0 : Pt)) (F : FieldV ι) :=
  ∫ w, φ.normed volume w • F w

private lemma avg_int (φ : ContDiffBump (0 : Pt)) {F : FieldV ι} (hF : Continuous F) :
    Integrable (fun w => φ.normed volume w • F w) volume :=
  (φ.continuous_normed.smul hF).integrable_of_hasCompactSupport
    (φ.hasCompactSupport_normed.smul_right (f' := F))

private lemma avg_mix (φ : ContDiffBump (0 : Pt)) (a b : ℝ) {F G H : FieldV ι}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) :
    avg φ (fun w => a • F w - b • G w + H w) = a • avg φ F - b • avg φ G + avg φ H := by
  have iF : Integrable (fun w => a • φ.normed volume w • F w) volume := (avg_int φ hF).smul a
  have iG : Integrable (fun w => b • φ.normed volume w • G w) volume := (avg_int φ hG).smul b
  unfold avg
  simp_rw [smul_add, smul_sub, smul_comm (φ.normed volume _) a, smul_comm (φ.normed volume _) b]
  rw [integral_add (iF.sub' iG) (avg_int φ hH), integral_sub iF iG, integral_smul a, integral_smul b]

private lemma avg_dot (φ : ContDiffBump (0 : Pt)) (hφ : φ.rOut ≤ r) {F : FieldV ι}
    (hF : Continuous F) (x : Vec ι) (d : ℝ) (h : ∀ w : Pt, ‖w‖ < r → F w ⬝ᵥ x = d) :
    avg φ F ⬝ᵥ x = d := by
  let L : Vec ι →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((dotProductBilin ℝ ℝ).flip x)
  change L (avg φ F) = d
  unfold avg
  rw [← L.integral_comp_comm (avg_int φ hF)]
  refine Eq.trans ?_ (φ.integral_normed_smul volume d)
  apply integral_congr_ae
  filter_upwards with w
  rw [map_smul]
  by_cases hw : φ.normed volume w = 0
  · rw [hw, zero_smul, zero_smul]
  · have hm : w ∈ Function.support (φ.normed volume) := hw
    rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hm
    exact congrArg (φ.normed volume w • ·) (h w (hm.trans_le hφ))

-- Reparametrizing the input, rather than the kernel, avoids a change of measure.
private lemma avg_scaled (φ : ContDiffBump (0 : Pt)) (f : FieldV ι) (p : Pt)
    (a : ℝ) (ha : a ≠ 0) :
    avg φ (fun w => f (p - a • w)) =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun z => f (a • z))) (a⁻¹ • p) := by
  simp only [avg, convolution_def, ContinuousLinearMap.lsmul_apply, smul_sub, smul_inv_smul₀ ha]

theorem smooth (hr : 0 < r) (hf : Continuous f) : ∃ g : ℕ → FieldV ι,
    (∀ n, ContDiff ℝ 2 (g n)) ∧ (∀ p, Tendsto (fun n => g n p) atTop (𝓝 (f p))) ∧
    ∀ n, ∀ (a b c : Pt) (x : Vec ι) (d : ℝ),
      (∀ w : Pt, ‖w‖ < r → (retro f a w - (2:ℝ) • retro f b w + retro f c w) ⬝ᵥ x = d) →
      (g n a - (2:ℝ) • g n b + g n c) ⬝ᵥ x = d := by
  unfold FieldV at f
  let ρ (n : ℕ) := r / (n + 1 : ℝ)
  have hρ (n) : 0 < ρ n := by unfold ρ; positivity
  let φ : ℕ → ContDiffBump (0 : Pt) := fun n =>
    ⟨ρ n / 2, ρ n, half_pos (hρ n), half_lt_self (hρ n)⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  let T (n : ℕ) (a : ℝ) (p : Pt) := avg (φ n) (fun w => f (p - a • w))
  have mix (n : ℕ) (p : Pt) : avg (φ n) (retro f p) =
      (3:ℝ) • T n 1 p - (3:ℝ) • T n 2 p + T n 3 p := by
    simp only [T, one_smul]
    apply avg_mix <;> fun_prop
  refine ⟨fun n p => avg (φ n) (retro f p), ?_, ?_, ?_⟩
  · intro n
    have cd (a : ℝ) (ha : a ≠ 0) : ContDiff ℝ 2 (T n a) := by
      unfold T
      simp_rw [avg_scaled _ _ _ _ ha]
      have hc : Continuous (fun z : Pt => f (a • z)) := by fun_prop
      exact ((φ n).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).contDiff_normed (n := 2))
        (hc.locallyIntegrable (μ := volume))).comp (contDiff_id.const_smul a⁻¹)
    simp_rw [mix]
    exact (((cd 1 one_ne_zero).const_smul (3:ℝ)).sub
      ((cd 2 (by norm_num)).const_smul (3:ℝ))).add (cd 3 (by norm_num))
  · intro p
    have lim (a : ℝ) (ha : a ≠ 0) : Tendsto (fun n => T n a p) atTop (𝓝 (f p)) := by
      unfold T
      simp_rw [avg_scaled _ _ _ _ ha]
      have hc : Continuous (fun z : Pt => f (a • z)) := by fun_prop
      simpa only [smul_inv_smul₀ ha] using ContDiffBump.convolution_tendsto_right_of_continuous
        (μ := volume) (φ := φ) hφ hc (a⁻¹ • p)
    simp_rw [mix]
    simpa only [sub_self, zero_add] using (((lim 1 one_ne_zero).const_smul (3:ℝ)).sub
      ((lim 2 (by norm_num)).const_smul (3:ℝ))).add (lim 3 (by norm_num))
  · intro n a b c x d h
    have hle : (φ n).rOut ≤ r := div_le_self hr.le (by simp)
    have hc (p : Pt) : Continuous (retro f p) := by unfold retro; fun_prop
    dsimp only
    rw [← one_smul ℝ (avg (φ n) (retro f a)), ← avg_mix _ _ _ (hc a) (hc b) (hc c)]
    simp only [one_smul]
    exact avg_dot _ hle (((hc a).sub ((hc b).const_smul (2:ℝ))).add (hc c)) x d h

end Erdos104.J
