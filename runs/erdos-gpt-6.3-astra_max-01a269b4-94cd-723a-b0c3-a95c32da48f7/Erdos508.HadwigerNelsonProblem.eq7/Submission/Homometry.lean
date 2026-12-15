import Submission.Moment

/-! # Two circular averages and a homometric pair

For a spherical state the mean of `c(x/u - uy)` is `c x * c y`.
The second moment argument supplies the corresponding three-term formula
under a decorrelation hypothesis. -/

namespace Erdos508.Average.Radial
noncomputable section

variable {c : ℂ → ℝ} (S : Spin)

def wave (x y : ℂ) (u : Circle) : ℂ := (u⁻¹ : Circle) * x - u * y

lemma wave_eval (h : Radial c) (hc : Spherical c) (x y : ℂ) :
    S (fun u => c (wave x y u)) = c x * c y := by
  refine Eq.trans ?_ ((h.av_neg S.sq y x).trans (hc S.sq x y))
  change _ = S (fun u => c (x - (↑(u ^ 2) : ℂ) * y))
  apply S.cong
  intro u
  rw [← h.rot u, wave, mul_sub, ← mul_assoc,← Circle.coe_mul, mul_inv_cancel,
    Circle.coe_one, one_mul, ← mul_assoc,← Circle.coe_mul,pow_two]

lemma wave_kernel (h : Radial c) (hc : Spherical c) (z : ℂ) (v : Circle) :
    main S c (wave z z) 1 v = c (z - v * z)^2 := by
  let a := z - (v⁻¹ : Circle) * z
  let b := z - v * z
  have e (u : Circle) : wave z z (1*u) - wave z z (v*u) = wave a b u := by
    simp only [a,b,wave, one_mul,mul_inv_rev,Circle.coe_mul]
    ring
  have w : c a = c b := by
    rw [← h.rot v]
    dsimp [a,b]
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero v),one_mul,h.rev]
  unfold main
  simp only [e]
  rw [h.wave_eval S hc,w,pow_two]

/-- Diagonal rotation coefficients have their minimal possible second moment. -/
def Decorrelated (c : ℂ → ℝ) : Prop :=
  ∀ z, ∃ S : Spin, S (fun v => c (z - (v:ℂ)*z)^2) = (c z * c z)^2

lemma triple_eval (h : Radial c) (hc : Spherical c) (z d : ℂ)
    (hz : S (fun v => c (z - (v:ℂ)*z)^2) = (c z * c z)^2) :
    S (fun u => c (wave z z u + d)) = c z * c z * c d := by
  have e : S (main S c (wave z z) 1) = S (fun u => c (wave z z u))^2 := by
    rw [h.wave_eval S hc,← hz]
    exact S.cong fun v => h.wave_kernel S hc z v
  simpa only [sub_neg_eq_add,h.wave_eval S hc,h.even] using h.saturated S (-d) (wave z z) e

/-- Reflecting one factor of a quadratic around the unit circle. -/
lemma equal_modulus (u : Circle) {x y t : ℝ} (e : x*y = t^2) (z : ℂ) :
    ‖wave ((x:ℂ)*z) ((y:ℂ)*z) u‖ =
      ‖wave ((t:ℂ)*z) ((t:ℂ)*z) u + ((↑(x-y) : ℂ)*z)‖ := by
  have hv : (u:ℂ).re * (u:ℂ).re + (u:ℂ).im * (u:ℂ).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm,Circle.norm_coe,one_pow]
  unfold wave
  simp only [← mul_assoc,← sub_mul,← add_mul,norm_mul]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Circle.coe_inv_eq_conj, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  linear_combination (x-y)^2 * hv + 4*(u:ℂ).im^2 * e

theorem reflection (h : Radial c) (hc : Spherical c) (hd : Decorrelated c)
    {x y t : ℝ} (e : x*y = t^2) (z : ℂ) :
    c ((x:ℂ)*z) * c ((y:ℂ)*z) = c ((t:ℂ)*z) * c ((t:ℂ)*z) * c ((↑(x-y) : ℂ) * z) := by
  obtain ⟨A,hA⟩ := hd ((t:ℂ)*z)
  rw [← h.wave_eval A hc, ← h.triple_eval A hc _ _ hA]
  exact A.cong fun u => h.by_norm (equal_modulus u e z)

end
end Erdos508.Average.Radial
