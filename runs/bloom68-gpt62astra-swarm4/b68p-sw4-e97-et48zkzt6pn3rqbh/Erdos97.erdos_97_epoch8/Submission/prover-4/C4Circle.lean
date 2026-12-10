import Submission.C4Residue

/-! Exact stereographic coordinates on the normalized gain circle. -/

noncomputable section
open Filter Complex
open scoped Topology ComplexConjugate
namespace E97.C4

private def den (d t : ℝ) : ℝ := 1 + t^2 / (4*d^2)

private lemma den_pos (d t : ℝ) : 0 < den d t := by unfold den; positivity

private lemma den_cont (d : ℝ) : Continuous (den d) := by unfold den; fun_prop

/-- The displacement from 1 in the rotated chart. -/
private def off (d t : ℝ) : ℂ :=
  (((-t^2/(2*d) : ℝ) : ℂ) + I * (t : ℂ)) / (den d t : ℂ)

private lemma circ_eq (u : ℂ) (d t : ℝ) : circ u d t = 1 + u * off d t := by
  unfold circ off den; rw [mul_div_assoc]

private lemma off_re (d t : ℝ) : (off d t).re = -t^2 / (2*d) / den d t := by
  simp only [off, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal,
    Complex.I_re, zero_mul, add_zero]

private lemma off_im (d t : ℝ) : (off d t).im = t / den d t := by
  simp only [off, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.im_mul_ofReal,
    Complex.I_im, one_mul, zero_add]

private lemma frame_circ {u : ℂ} (hu : ‖u‖ = 1) (d t : ℝ) :
    conj u * (circ u d t - 1) = off d t := by
  rw [circ_eq, add_sub_cancel_left, ← mul_assoc, conj_mul_unit hu, one_mul]

lemma circ_jets {u : ℂ} {d v : ℝ} {e y : ℕ → ℝ} (hu : ‖u‖ = 1) (hd : 0 < d)
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 v)) :
    Jet u e (fun n => circ u d (e n*y n)) v ((u.re - d⁻¹)/2 * v^2) := by
  have ht : Tendsto (fun n => e n * y n) atTop (𝓝 0) := by simpa only [zero_mul] using he.mul hy
  have hD : Tendsto (fun n => den d (e n * y n)) atTop (𝓝 1) := by
    simpa [Function.comp_def, den] using ((den_cont d).tendsto 0).comp ht
  constructor
  · have h : Tendsto (fun n => y n / den d (e n * y n)) atTop (𝓝 v) := by
      simpa only [Pi.div_def, div_one] using hy.div hD one_ne_zero
    apply h.congr
    intro n
    rw [tangent, frame_circ hu, off_im]
    field_simp [(hp n).ne', (den_pos d (e n * y n)).ne']
  · have h : Tendsto (fun n => -y n^2 / (2*d) / den d (e n * y n)) atTop (𝓝 (-v^2 / (2*d))) := by
      simpa only [Pi.div_def, Pi.pow_apply, div_one] using
        (((hy.pow 2).neg.div_const (2*d)).div hD one_ne_zero)
    rw [show (u.re - d⁻¹)/2 * v^2 - u.re / 2 * v^2 = -v^2 / (2*d) by field_simp [hd.ne']; ring]
    apply h.congr
    intro n
    rw [normal, frame_circ hu, off_re]
    field_simp [(hp n).ne', (den_pos d (e n*y n)).ne', hd.ne']

private lemma off_circle {d : ℝ} (hd : 0 < d) (t : ℝ) : ‖(d : ℂ) + off d t‖ = d := by
  apply (sq_eq_sq₀ (norm_nonneg _) hd.le).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_add, off_re, off_im]
  field_simp [(den_pos d t).ne', hd.ne']
  unfold den
  field_simp [hd.ne']; ring

lemma circ_shell {g u : ℂ} (hg : g ≠ 0) (ho : g ≠ 1) (hu : ‖u‖ = 1)
    (hb : beta g = (‖beta g‖ : ℂ) * u) (t : ℝ) : ‖g * circ u ‖beta g‖ t - 1‖ = ‖g-1‖ := by
  have hid : g * circ u ‖beta g‖ t - 1 = (g*u) * ((‖beta g‖ : ℂ) + off ‖beta g‖ t) := calc
    _ = (g-1) + g*u*off ‖beta g‖ t := by rw [circ_eq]; ring
    _ = _ := by rw [← gain_mul_beta hg]; nth_rw 1 [hb]; ring
  rw [hid, ← gain_mul_beta hg]
  simp only [norm_mul, hu, mul_one, off_circle (beta_norm_pos ho)]

lemma circ_cont (u : ℂ) (d : ℝ) (_hd : 0 < d) : Continuous (circ u d) := by
  have hnum : Continuous (fun t : ℝ => (((-t^2/(2*d) : ℝ) : ℂ) + I * (t : ℂ))) := by fun_prop
  have hden : Continuous (fun t => (den d t : ℂ)) := Complex.continuous_ofReal.comp (den_cont d)
  have hoff : Continuous (off d) := hnum.div hden fun t => Complex.ofReal_ne_zero.mpr (den_pos d t).ne'
  rw [show circ u d = fun t => 1 + u * off d t from funext (circ_eq u d)]
  exact continuous_const.add (continuous_const.mul hoff)

end E97.C4
