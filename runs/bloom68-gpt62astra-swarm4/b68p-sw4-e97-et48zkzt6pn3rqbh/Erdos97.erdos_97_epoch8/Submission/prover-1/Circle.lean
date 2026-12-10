import Submission.Core

/-! Jets, shell radius, and continuity of the rational gain circle. -/

noncomputable section
open Filter
open scoped Topology ComplexConjugate

namespace E97

private def den (d t : ℝ) : ℝ := 1 + t ^ 2 / (4 * d ^ 2)

private lemma den_pos (d t : ℝ) : 0 < den d t := by
  unfold den
  positivity

/-- The displacement from `1` in coordinates rotated by the unit normal. -/
private def disp (d t : ℝ) : ℂ :=
  (((-t ^ 2 / (2 * d) : ℝ) : ℂ) + Complex.I * (t : ℂ)) / (den d t : ℂ)

private lemma circ_eq (u : ℂ) (d t : ℝ) : circ u d t = 1 + u * disp d t := by
  rw [circ, disp, den, mul_div_assoc]

private lemma disp_re (d t : ℝ) : (disp d t).re = -t ^ 2 / (2 * d) / den d t := by
  simp only [disp, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
    Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma disp_im (d t : ℝ) : (disp d t).im = t / den d t := by
  simp only [disp, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im,
    Complex.I_mul_im, Complex.ofReal_re, zero_add]

private lemma rotated_circ {u : ℂ} (hu : ‖u‖ = 1) (d t : ℝ) :
    conj u * (circ u d t - 1) = disp d t := by
  rw [circ_eq, add_sub_cancel_left, ← mul_assoc, Complex.conj_mul', hu]
  simp

private lemma circ_jets {u : ℂ} {d v : ℝ} {e y : ℕ → ℝ} (hu : ‖u‖ = 1) (hd : 0 < d)
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 v)) :
    Jet u e (fun n => circ u d (e n * y n)) v ((u.re - d⁻¹) / 2 * v ^ 2) := by
  have ht : Tendsto (fun n => e n * y n) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul hy
  have hden : Tendsto (fun n => den d (e n * y n)) atTop (𝓝 1) := by
    simpa [den] using ((ht.pow 2).div_const (4 * d ^ 2)).const_add 1
  constructor
  · have h := hy.div hden one_ne_zero
    rw [div_one] at h
    refine h.congr fun n => ?_
    change y n / den d (e n * y n) = (conj u * (circ u d (e n * y n) - 1)).im / e n
    rw [rotated_circ hu, disp_im]
    field_simp [(hp n).ne', (den_pos d _).ne']
  · have hnum := (hy.pow 2).neg.div_const (2 * d)
    have h := hnum.div hden one_ne_zero
    rw [div_one] at h
    rw [show (u.re - d⁻¹) / 2 * v ^ 2 - u.re / 2 * v ^ 2 = -v ^ 2 / (2 * d) by
      field_simp [hd.ne']; ring]
    refine h.congr fun n => ?_
    change -y n ^ 2 / (2 * d) / den d (e n * y n) =
      (conj u * (circ u d (e n * y n) - 1)).re / e n ^ 2
    rw [rotated_circ hu, disp_re]
    field_simp [(hp n).ne', hd.ne', (den_pos d _).ne']

/-- Translating the rotated displacement by `d` gives a circle of radius `d`. -/
private lemma radius {d : ℝ} (hd : 0 < d) (t : ℝ) : ‖(d : ℂ) + disp d t‖ = d := by
  apply (sq_eq_sq₀ (norm_nonneg _) hd.le).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_add, disp_re, disp_im]
  field_simp [hd.ne', (den_pos d t).ne']
  unfold den
  field_simp [hd.ne']
  ring

/-- The rational normalized circle has the required jets, shell, and continuity. -/
theorem circRules : CircRules where
  jets := circ_jets
  shell := by
    intro g u hg h1 _hu ha t
    let d := ‖beta g‖
    have hd : 0 < d := norm_pos_iff.mpr fun hb => h1 (inv_eq_one.mp (sub_eq_zero.mp hb).symm)
    have hgu : g - 1 = g * u * (d : ℂ) := calc
      g - 1 = g * beta g := by simp [beta, mul_sub, hg]
      _ = _ := by rw [ha, mul_comm _ u, ← mul_assoc]
    calc
      ‖g * circ u d t - 1‖ = ‖g * u * ((d : ℂ) + disp d t)‖ := by
        rw [circ_eq, mul_add, mul_one, add_sub_right_comm, hgu, mul_add, mul_assoc g u (disp d t)]
      _ = ‖g - 1‖ := by
        simp only [hgu, norm_mul, radius hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  cont := by
    intro u d _hd
    unfold circ
    fun_prop (disch := intro t; exact Complex.ofReal_ne_zero.mpr (den_pos d t).ne')

end E97
