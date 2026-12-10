import FormalConjecturesUtil

/-! The real Cayley parameter gives normalized multipliers with a common radius. -/
noncomputable section
open Complex Filter Topology
namespace TokenRadius

private lemma denominator_ne (w : ℝ) : (1 - I * (w : ℂ)) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simpa using h'

private lemma num_norm (w : ℝ) : ‖1 + I * (w : ℂ)‖ = ‖1 - I * (w : ℂ)‖ := by
  have h : (star (1 - I * (w : ℂ))) = 1 + I * (w : ℂ) := by simp
  rw [← h, norm_star]

/-- Cayley circle normalization, for any real parameter, including the low stages.
    `x` can depend arbitrarily on the token and the scale. -/
theorem norm_factor (g n : ℂ) (η lam e x : ℝ)
    (hg : g ≠ 0) (hn : 1-g⁻¹ = (η:ℂ)*n) :
    let w : ℂ := ↑(e*x/(2*η))
    ‖g*((1- ((lam*η:ℝ):ℂ)*n*(e:ℂ)^2 +
        (2*(η:ℂ)*n-1-((lam*η:ℝ):ℂ)*n*(e:ℂ)^2)*(I*w))/(1-I*w))-1‖
      = ‖g-1‖ * |1-lam*e^2| := by
  dsimp only
  let w : ℝ := e*x/(2*η)
  have hden := denominator_ne w
  have hg' : g*((η:ℂ)*n) = g-1 := by rw [← hn]; field_simp
  have hx : g*(1-((lam*η:ℝ):ℂ)*n*(e:ℂ)^2) - 1 = (g-1)*(1-(lam:ℂ)*(e:ℂ)^2) := by
    push_cast
    linear_combination (-((lam:ℂ)*(e:ℂ)^2)) * hg'
  have hy : g*(2*(η:ℂ)*n-1-((lam*η:ℝ):ℂ)*n*(e:ℂ)^2) + 1 = (g-1)*(1-(lam:ℂ)*(e:ℂ)^2) := by
    push_cast
    linear_combination (2-(lam:ℂ)*(e:ℂ)^2) * hg'
  have hz : g*((1-((lam*η:ℝ):ℂ)*n*(e:ℂ)^2 +
        (2*(η:ℂ)*n-1-((lam*η:ℝ):ℂ)*n*(e:ℂ)^2)*(I*(w:ℂ)))/(1-I*(w:ℂ)))-1 =
       ((g-1)*(1-(lam:ℂ)*(e:ℂ)^2))*((1+I*(w:ℂ))/(1-I*(w:ℂ))) := by
    field_simp [hden]
    linear_combination hx + I * (w:ℂ) * hy
  rw [hz, norm_mul, norm_div, num_norm, div_self (norm_ne_zero_iff.mpr hden), mul_one,
    norm_mul]
  congr 1
  norm_cast

/-- The scalar radius is eventually positive when multiplied by a nonzero base radius. -/
theorem eventually_pos (g : ℂ) (lam : ℝ) (hg : g ≠ 1) :
    ∀ᶠ e : ℝ in 𝓝 0, 0 < ‖g-1‖ * |1-lam*e^2| := by
  have h : Tendsto (fun e : ℝ ↦ 1-lam*e^2) (𝓝 0) (𝓝 (1:ℝ)) := by
    simpa using (show ContinuousAt (fun e : ℝ ↦ 1-lam*e^2) 0 by fun_prop).tendsto
  filter_upwards [h.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with e he
  exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hg)) (abs_pos.mpr he.ne')

end TokenRadius
