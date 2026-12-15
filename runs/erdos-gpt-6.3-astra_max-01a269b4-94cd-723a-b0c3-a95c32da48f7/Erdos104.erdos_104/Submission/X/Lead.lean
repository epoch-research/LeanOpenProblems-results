import Submission.X.Jet
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

private lemma coeff_split {c r d : ℝ} (hc : 0 < c) (hr : 0 < r) (hd : 0 < d) :
    (2*((c-1)/d) - ((r-1)/d)*(1+c))/(4*(r+1)*(1+c)) +
      ((r-1)/d - (c-1)/d)/(2*c) = (coeffA c r + coeffB c r - 3/4)/d := by
  unfold coeffA coeffB
  field_simp
  ring

lemma coeff_limit (b : Blend z) {A t : ℕ → ℝ} {m X : ℝ} (ha : Tendsto A z.U (𝓝 0))
    (ha' : Tendsto (fun i => -A i/q z i) z.U (𝓝 m)) (ht : Tendsto t z.U (𝓝 0))
    (ht' : Tendsto (fun i => t i/z.r i) z.U (𝓝 X)) :
    Tendsto (fun i => (coeffA (wall (A i)) (cosh (t i)) + coeffB (wall (A i)) (cosh (t i)) - 3/4)/depth z i)
      z.U (𝓝 (3/16 * (b.Q * m^2 + b.R * X^2))) := by
  have hc := wall_zero ha
  have hr : Tendsto (fun i => cosh (t i)) z.U (𝓝 1) := by
    simpa only [cosh_zero] using! (cosh_cont.tendsto _).comp ht
  have hC : Tendsto (fun i => (wall (A i) - 1)/depth z i) z.U (𝓝 (-(m^2*b.Q)/(1+1))) := by
    refine (((ha'.pow 2).mul b.qlim).neg.div (hc.const_add 1) (by norm_num)).congr' ?_
    filter_upwards [ha.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)] with i hi
    have hx : 0 < 1 - A i ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hi)
    have hw : 0 < wall (A i) := Real.sqrt_pos.mpr hx
    have hw2 : wall (A i)^2 = 1 - A i ^ 2 := Real.sq_sqrt hx.le
    have hq := qpos z i
    have hd := depthPos z i
    simp only [Pi.div_apply]
    field_simp
    linear_combination -hw2
  have hR : Tendsto (fun i => (cosh (t i) - 1)/depth z i) z.U (𝓝 (X^2*b.R/(1+1))) := by
    refine (((ht'.pow 2).mul b.rlim).div (hr.add_const 1) (by norm_num)).congr fun i => ?_
    have ht₀ := coshPos (t i)
    have hz := z.pos i
    have hd := depthPos z i
    simp only [Pi.div_apply]
    field_simp
    linear_combination -coshSq (t i)
  have hA := ((hC.const_mul 2).sub (hR.mul (hc.const_add 1))).div
    (((hr.add_const 1).const_mul 4).mul (hc.const_add 1)) (by norm_num)
  have hB := (hR.sub hC).div (hc.const_mul 2) (by norm_num)
  convert (hA.add hB).congr' (f₂ := fun i =>
    (coeffA (wall (A i)) (cosh (t i)) + coeffB (wall (A i)) (cosh (t i)) - 3/4)/depth z i) ?_ using 2
  · ring
  · filter_upwards [hc.eventually_const_lt zero_lt_one] with i hi
    exact coeff_split hi (coshPos _) (depthPos _ _)

end Erdos104.Flex
