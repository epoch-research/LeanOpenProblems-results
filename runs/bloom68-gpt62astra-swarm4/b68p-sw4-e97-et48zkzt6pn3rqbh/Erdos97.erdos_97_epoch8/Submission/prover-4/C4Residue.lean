import Submission.C4Jets

/-! An exact identity for the third-shell residual and its jet limit. -/

noncomputable section
open Filter Complex
open scoped Topology ComplexConjugate
namespace E97.C4

lemma gain_mul_beta {h : ℂ} (hh : h ≠ 0) : h * beta h = h - 1 := by
  rw [beta, mul_sub, mul_one, mul_inv_cancel₀ hh]

lemma beta_norm_pos {h : ℂ} (ho : h ≠ 1) : 0 < ‖beta h‖ := by
  rw [norm_pos_iff, beta, sub_ne_zero]
  exact fun heq => ho (inv_eq_one.mp heq.symm)

private lemma diff_sq (p Z : ℂ) :
    normSq (p * Z - (Z - 1)) - normSq p * normSq Z =
      (1 - 2 * p.re) * normSq (Z - 1) - 2 * normal p (Z - 1) := by
  simp [Complex.normSq_apply, normal]; ring

/-- After factoring out `h`, the linear part comes entirely from the normal
component. The remaining quadratic term is isotropic. -/
private lemma res_expand {u h : ℂ} (hh : h ≠ 0) (ho : h ≠ 1)
    (hb : beta h = (‖beta h‖ : ℂ) * u) (Z : ℂ) {t : ℝ} (ht : 0 < t) (K : ℝ) :
    res h Z t K = K * normSq Z - normal u (Z-1) / t^2 +
      (‖beta h‖⁻¹ / 2 - u.re) * (normSq (Z-1) / t^2) := by
  have hz : h - Z = h * (beta h * Z - (Z - 1)) := calc
    _ = (h-1) * Z - h * (Z-1) := by ring
    _ = _ := by rw [← gain_mul_beta hh]; ring
  have hN : normal (beta h) (Z-1) = ‖beta h‖ * normal u (Z-1) := by
    nth_rw 1 [hb]
    simp only [normal, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
  have hR : (beta h).re = ‖beta h‖ * u.re := by
    nth_rw 1 [hb]; rw [Complex.re_ofReal_mul]
  have hdiff := diff_sq (beta h) Z
  rw [hN, hR] at hdiff
  have hraw : normSq (h-Z) - normSq (h-1) * normSq Z = normSq h *
      ((1 - 2 * (‖beta h‖ * u.re)) * normSq (Z-1) - 2 * (‖beta h‖ * normal u (Z-1))) := by
    rw [hz, ← gain_mul_beta hh, Complex.normSq_mul h _, Complex.normSq_mul h _]
    linear_combination normSq h * hdiff
  calc
    res h Z t K = (normSq (h-Z) - normSq (h-1) * normSq Z +
        2 * normSq h * ‖beta h‖ * K * t^2 * normSq Z) / (2 * normSq h * ‖beta h‖ * t^2) := by
      unfold res; ring
    _ = _ := by
      rw [hraw]
      field_simp [(Complex.normSq_pos.mpr hh).ne', (beta_norm_pos ho).ne', ht.ne']; ring

private lemma normSq_step {u : ℂ} {e : ℕ → ℝ} {f : ℕ → ℂ} {v a : ℝ}
    (hu : ‖u‖ = 1) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hf : Jet u e f v a) :
    Tendsto (fun n => normSq (f n - 1) / e n^2) atTop (𝓝 (v^2)) := by
  have h := (Complex.continuous_normSq.tendsto _).comp (scaled_lim hp he hf)
  have hU : normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  simpa only [Function.comp_def, scaled, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_conj, Complex.normSq_I, hU, one_mul, mul_one, pow_two] using h

lemma jet_residue {u h : ℂ} {e : ℕ → ℝ} {f : ℕ → ℂ} {v a K : ℝ}
    (hu : ‖u‖ = 1) (hh : h ≠ 0) (ho : h ≠ 1) (hb : beta h = (‖beta h‖ : ℂ) * u)
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hf : Jet u e f v a) :
    Tendsto (fun n => res h (f n) (e n) K) atTop (𝓝 (K-a-kap u h * v^2)) := by
  have hZ : Tendsto (fun n => normSq (f n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.normSq_one] using
      (Complex.continuous_normSq.tendsto _).comp (jet_lim hu hp he hf)
  have H := ((hZ.const_mul K).sub hf.nor).add
      ((normSq_step hu hp he hf).const_mul (‖beta h‖⁻¹ / 2 - u.re))
  rw [show K * 1 - (a - u.re / 2 * v^2) + (‖beta h‖⁻¹ / 2 - u.re) * v^2 =
      K-a-kap u h * v^2 by unfold kap; ring] at H
  exact H.congr fun n => (res_expand hh ho hb (f n) (hp n) K).symm

end E97.C4
