import FormalConjecturesUtil

/-! A real rational parameter for points on a circle with a common stage-dependent radius. -/
namespace Erdos97.TokenRadiusRat

/-- The rational multiplier; the argument `x` may vary from token to token. -/
noncomputable def A (n : ℂ) (η lam e x : ℝ) : ℂ :=
  let w : ℂ := ↑(e*x/(2*η))
  (1 - (lam * η) * n * (e:ℂ)^2 + (2 * (η:ℂ) * n - 1 - (lam * η) * n * (e:ℂ)^2) * (Complex.I * w)) /
    (1 - Complex.I * w)

theorem denom_ne (w : ℝ) : (1 - Complex.I * ↑w : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr

theorem norm_cayley (w : ℝ) : ‖((1 + Complex.I * ↑w)/(1 - Complex.I * ↑w) : ℂ)‖ = 1 := by
  have he : ‖(1 + Complex.I * ↑w : ℂ)‖ = ‖(1 - Complex.I * ↑w : ℂ)‖ := by
    have hc : star (1 + Complex.I * ↑w : ℂ) = 1 - Complex.I * ↑w := by
      simp [sub_eq_add_neg]
    rw [← hc]
    exact (norm_star _).symm
  rw [norm_div, he, div_self (norm_ne_zero_iff.mpr (denom_ne w))]

theorem formula (g n : ℂ) (η lam e x : ℝ) (hg0 : g ≠ 0)
    (hg : 1 - g⁻¹ = (η:ℂ) * n) :
    g * A n η lam e x - 1 = (g - 1) * (1 - (lam:ℂ) * (e:ℂ)^2) *
      ((1 + Complex.I * ↑(e*x/(2*η))) / (1 - Complex.I * ↑(e*x/(2*η)))) := by
  have h : g * ((η:ℂ) * n) = g - 1 := by rw [← hg, mul_sub, mul_one, mul_inv_cancel₀ hg0]
  let w : ℝ := e*x/(2*η)
  change g * ((1-(↑lam*(η:ℂ)) * n * (e:ℂ)^2 + (2*(η:ℂ)*n - 1 - (↑lam*(η:ℂ))*n*(e:ℂ)^2)*(Complex.I*↑w)) /
            (1-Complex.I*↑w)) - 1 = _
  change _ = (g-1)*(1-(lam:ℂ)*(e:ℂ)^2)*((1+Complex.I*↑w)/(1-Complex.I*↑w))
  field_simp [denom_ne w]
  linear_combination (2 * Complex.I * ↑w - (lam:ℂ) * (e:ℂ)^2 * (1 + Complex.I * ↑w)) * h

theorem norm_formula (g n : ℂ) (η lam e x : ℝ) (hg0 : g ≠ 0)
    (hg : 1 - g⁻¹ = (η:ℂ) * n) :
    ‖g * A n η lam e x - 1‖ = ‖g - 1‖ * |1 - lam * e^2| := by
  rw [formula g n η lam e x hg0 hg, norm_mul, norm_cayley, mul_one, norm_mul]
  congr 1
  convert Complex.norm_real (1 - lam * e^2) using 1 <;> push_cast <;> rfl

/-- Move of a product point z, changing one token by the multiplier. -/
theorem dist_move (g n z : ℂ) (η lam e x : ℝ) (hg0 : g ≠ 0)
    (hg : 1 - g⁻¹ = (η:ℂ) * n) :
    dist z (z * (g * A n η lam e x)) = ‖z‖ * (‖g - 1‖ * |1 - lam * e^2|) := by
  rw [dist_comm, dist_eq_norm, ← norm_formula g n η lam e x hg0 hg, ← norm_mul]
  congr 1
  ring

theorem inv_profile {g : ℂ} {η s : ℝ} (hg : g⁻¹ = 1-(η:ℂ)+Complex.I*(η:ℂ)*(s:ℂ)) :
    1-g⁻¹ = (η:ℂ)*(1-Complex.I*(s:ℂ)) := by
  rw [hg]
  ring

open Filter Topology in
/-- The common radius is positive for all sufficiently small ε, even for arbitrary token values x. -/
theorem eventually_norm_pos (g n : ℂ) (η lam : ℝ) (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (hg : 1 - g⁻¹ = (η:ℂ) * n) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ x : ℝ, 0 < ‖g * A n η lam e x - 1‖ := by
  have hlim : Tendsto (fun e : ℝ ↦ 1 - lam * e^2) (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt (fun e : ℝ ↦ 1 - lam * e^2) 0 := by fun_prop
    simpa using hc.tendsto
  filter_upwards [hlim.eventually (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with e he x
  rw [norm_formula g n η lam e x hg0 hg]
  exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hg1)) (abs_pos.mpr (ne_of_gt he))

end Erdos97.TokenRadiusRat
