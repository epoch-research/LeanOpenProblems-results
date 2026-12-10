import FormalConjecturesUtil
/-! Uniform radial exposure in a neighborhood of a thin diagram. -/
open Filter Real Set Topology
namespace Erdos97

theorem support (a b d : ℝ) (h : b-a < 2*d^2) : ∃ K>0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ θ : ℝ, |θ| ≤ K*ε → (1+ε^2*b/4)*cos (ε*d+θ) < 1+ε^2*a/4 := by
  let F (z : ℝ × ℝ) := (a-b)/4 + (1+z.1^2*b/4)*z.2^2/2*(sinc (z.1*z.2/2))^2
  have c : Continuous F := by dsimp only [F]; fun_prop
  have h0 : 0 < F (0,d) := by simp only [F, zero_pow (by decide : 2 ≠ 0),zero_mul, zero_div, add_zero, sinc_zero,one_pow,mul_one,one_mul]; linarith
  obtain ⟨t,ht,hB⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const c).mem_nhds h0)
  refine ⟨t/2, by positivity,?_⟩
  have heps : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε := self_mem_nhdsWithin
  filter_upwards [heps,(gt_mem_nhds (show 0<t/2 by positivity)).filter_mono nhdsWithin_le_nhds] with ε he hsmall θ hθ
  let u := d + θ/ε
  have hsu : |u-d| ≤ t/2 := by simpa [u, abs_div, abs_of_pos he] using (div_le_iff₀ he).mpr hθ
  have hb : (ε,u) ∈ Metric.ball (0,d) t := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,abs_of_pos he]
    constructor <;> linarith
  have hpos : 0 < F (ε,u) := hB hb
  have hsc (z:ℝ) : z*sinc z=sin z := by
    by_cases hz : z=0
    · simp [hz]
    · rw [sinc_of_ne_zero hz]; field_simp
  have ha : ε*d+θ=2*(ε*u/2) := by dsimp [u]; field_simp
  have hc : cos (ε*d+θ)=1-2*((ε*u/2)*sinc (ε*u/2))^2 := by
    rw [hsc,ha,cos_two_mul]; linarith [sin_sq_add_cos_sq (ε*u/2)]
  rw [hc]; unfold F at hpos
  nlinarith only [mul_pos (sq_pos_of_pos he) hpos]
end Erdos97
