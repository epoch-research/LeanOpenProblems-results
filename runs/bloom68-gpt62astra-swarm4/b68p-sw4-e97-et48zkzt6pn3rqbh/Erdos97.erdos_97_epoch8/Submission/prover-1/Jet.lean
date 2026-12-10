import Submission.Core

/-! Algebra of the centered jets, and the second-order expansion of the shell residual. -/

noncomputable section
open Filter
open scoped Topology ComplexConjugate

namespace E97

private def scaled (e : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ := (f n - 1) / (e n : ℂ)

private def velocity (u : ℂ) (v : ℝ) : ℂ := u * ((v : ℂ) * Complex.I)

private lemma unit_mul_conj {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

private lemma reconstruct {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    u * ((normal u z : ℂ) + (tangent u z : ℂ) * Complex.I) = z := by
  rw [normal, tangent, Complex.re_add_im, ← mul_assoc, unit_mul_conj hu, one_mul]

private lemma normal_div_real (u z : ℂ) (t : ℝ) :
    normal u (z / (t : ℂ)) = normal u z / t := by
  simp only [normal, ← mul_div_assoc, Complex.div_ofReal_re]

private lemma tangent_div_real (u z : ℂ) (t : ℝ) :
    tangent u (z / (t : ℂ)) = tangent u z / t := by
  simp only [tangent, ← mul_div_assoc, Complex.div_ofReal_im]

/-- The normal part of the scaled displacement tends to zero; its tangent part tends to `v`. -/
private lemma scaled_limit {u : ℂ} {e : ℕ → ℝ} {f : ℕ → ℂ} {v a : ℝ}
    (hu : ‖u‖ = 1) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hf : Jet u e f v a) :
    Tendsto (scaled e f) atTop (𝓝 (velocity u v)) := by
  have hn : Tendsto (fun n => normal u (f n - 1) / e n ^ 2 * e n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hf.nor.mul he
  have hn' : Tendsto (fun n => normal u (scaled e f n)) atTop (𝓝 0) := by
    refine hn.congr fun n => ?_
    rw [scaled, normal_div_real]
    field_simp [(hp n).ne']
  have ht : Tendsto (fun n => tangent u (scaled e f n)) atTop (𝓝 v) := by
    simpa only [scaled, tangent_div_real] using hf.tan
  simpa only [reconstruct hu, Complex.ofReal_zero, zero_add, velocity] using
    (hn'.ofReal.add (ht.ofReal.mul_const Complex.I)).const_mul u

private lemma jet_limit {u : ℂ} {e : ℕ → ℝ} {f : ℕ → ℂ} {v a : ℝ}
    (hu : ‖u‖ = 1) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hf : Jet u e f v a) :
    Tendsto f atTop (𝓝 1) := by
  have h := (((scaled_limit hu hp he hf).mul he.ofReal).add_const 1)
  simpa only [scaled, Complex.ofReal_zero, mul_zero, zero_add,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hp _).ne'), sub_add_cancel] using h

private lemma normal_velocity_mul {u : ℂ} (hu : ‖u‖ = 1) (v w : ℝ) :
    normal u (velocity u v * velocity u w) = -u.re * v * w := by
  have h : conj u * (velocity u v * velocity u w) =
      (u * conj u) * u * (v : ℂ) * (w : ℂ) * (Complex.I * Complex.I) := by
    unfold velocity
    ring
  rw [normal, h, unit_mul_conj hu, Complex.I_mul_I]
  simp only [one_mul, mul_neg, mul_one, Complex.neg_re, Complex.re_mul_ofReal]
  ring

/-- Adding `q * e²` to a displacement adds only the normal projection of `lim q`
to its uncentered second-order coefficient. The displacement formula need only hold eventually. -/
private lemma jet_of_correction {u z : ℂ} {e : ℕ → ℝ} {f x q : ℕ → ℂ} {v a c : ℝ}
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, f n - 1 = x n + q n * ((e n ^ 2 : ℝ) : ℂ))
    (ht : Tendsto (fun n => tangent u (x n) / e n) atTop (𝓝 v))
    (hn : Tendsto (fun n => normal u (x n) / e n ^ 2) atTop (𝓝 c))
    (hq : Tendsto q atTop (𝓝 z)) (ha : c + normal u z = a - u.re / 2 * v^2) :
    Jet u e f v a := by
  have hqt : Tendsto (fun n => tangent u (q n) * e n) atTop (𝓝 0) := by
    simpa only [mul_zero, tangent, Function.comp_apply] using
      (((Complex.continuous_im.tendsto _).comp (hq.const_mul (conj u))).mul he)
  have hqn : Tendsto (fun n => normal u (q n)) atTop (𝓝 (normal u z)) :=
    (Complex.continuous_re.tendsto _).comp (hq.const_mul (conj u))
  constructor
  · have h := ht.add hqt
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hx] with n hnx
    simp only [hnx, tangent, mul_add, ← mul_assoc, Complex.add_im, Complex.im_mul_ofReal]
    field_simp [(hp n).ne']
  · rw [← ha]
    refine (hn.add hqn).congr' ?_
    filter_upwards [hx] with n hnx
    simp only [hnx, normal, mul_add, ← mul_assoc, Complex.add_re, Complex.re_mul_ofReal]
    field_simp [(hp n).ne']

private lemma jet_mul {u : ℂ} {e : ℕ → ℝ} {f g : ℕ → ℂ} {v a w b : ℝ}
    (hu : ‖u‖ = 1) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (hf : Jet u e f v a) (hg : Jet u e g w b) : Jet u e (fun n => f n * g n) (v+w) (a+b) := by
  apply jet_of_correction (x := fun n => (f n - 1) + (g n - 1))
    (q := fun n => scaled e f n * scaled e g n) (z := velocity u v * velocity u w)
    (c := (a - u.re / 2 * v^2) + (b - u.re / 2 * w^2)) hp he
  · filter_upwards with n
    dsimp only [scaled]
    rw [Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr (hp n).ne']
    ring
  · simpa only [tangent, mul_add, Complex.add_im, add_div] using hf.tan.add hg.tan
  · simpa only [normal, mul_add, Complex.add_re, add_div] using hf.nor.add hg.nor
  · exact (scaled_limit hu hp he hf).mul (scaled_limit hu hp he hg)
  · rw [normal_velocity_mul hu]
    ring

private lemma jet_inv {u : ℂ} {e : ℕ → ℝ} {f : ℕ → ℂ} {v a : ℝ}
    (hu : ‖u‖ = 1) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hf : Jet u e f v a) :
    Jet u e (fun n => (f n)⁻¹) (-v) (-a) := by
  have hd := scaled_limit hu hp he hf
  have hl := jet_limit hu hp he hf
  apply jet_of_correction (x := fun n => -(f n - 1))
    (q := fun n => scaled e f n * scaled e f n / f n) (z := velocity u v * velocity u v)
    (c := -(a - u.re / 2 * v^2)) hp he
  · filter_upwards [hl.eventually_ne one_ne_zero] with n hn
    dsimp only [scaled]
    rw [Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr (hp n).ne', hn]
    ring
  · simpa only [tangent, mul_neg, Complex.neg_im, neg_div] using hf.tan.neg
  · simpa only [normal, mul_neg, Complex.neg_re, neg_div] using hf.nor.neg
  · simpa only [div_one, Pi.div_def] using (hd.mul hd).div hl one_ne_zero
  · rw [normal_velocity_mul hu]
    ring

/-- After factoring off the gain, the unknown point occurs only through `z - 1`
and its norm square. This is a polynomial identity, valid without any alignment. -/
private lemma shell_polynomial (s z : ℂ) :
    Complex.normSq (s * z - (z - 1)) - Complex.normSq s * Complex.normSq z =
      (1 - 2 * s.re) * Complex.normSq (z - 1) - 2 * normal s (z - 1) := by
  simp only [normal, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private lemma normal_real_mul_left (d : ℝ) (u x : ℂ) :
    normal ((d : ℂ) * u) x = d * normal u x := by
  simp only [normal, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]

private lemma shell_difference {h u : ℂ} {d : ℝ} (hh : h ≠ 0) (ha : beta h = (d : ℂ) * u)
    (z : ℂ) :
    Complex.normSq (h - z) - Complex.normSq (h - 1) * Complex.normSq z =
      Complex.normSq h * ((1 - 2 * d * u.re) * Complex.normSq (z - 1) -
        2 * d * normal u (z - 1)) := by
  have hb : h * beta h = h - 1 := by simp [beta, mul_sub, hh]
  have hz : h * (beta h * z - (z - 1)) = h - z := by rw [mul_sub, ← mul_assoc, hb]; ring
  calc
    _ = Complex.normSq h * (Complex.normSq (beta h * z - (z - 1)) -
        Complex.normSq (beta h) * Complex.normSq z) := by
      rw [← hz, ← hb, Complex.normSq_mul, Complex.normSq_mul]
      ring
    _ = _ := by rw [shell_polynomial, ha, Complex.re_ofReal_mul, normal_real_mul_left]; ring

private lemma beta_norm_ne_zero {h : ℂ} (h1 : h ≠ 1) : ‖beta h‖ ≠ 0 := by
  apply norm_ne_zero_iff.mpr
  intro hb
  exact h1 (inv_eq_one.mp (sub_eq_zero.mp hb).symm)

/-- Exact separation of the residual into quantities controlled by a jet. -/
private lemma res_expansion {h u : ℂ} (hh : h ≠ 0) (h1 : h ≠ 1)
    (ha : beta h = (‖beta h‖ : ℂ) * u) {t : ℝ} (ht : t ≠ 0) (z : ℂ) (K : ℝ) :
    res h z t K = K * Complex.normSq z - normal u (z - 1) / t^2 +
      (1 - 2 * ‖beta h‖ * u.re) / (2 * ‖beta h‖) * Complex.normSq ((z - 1) / (t : ℂ)) := by
  unfold res
  rw [show Complex.normSq (h - z) - (Complex.normSq (h - 1) -
      2 * Complex.normSq h * ‖beta h‖ * K * t^2) * Complex.normSq z =
      (Complex.normSq (h - z) - Complex.normSq (h - 1) * Complex.normSq z) +
        2 * Complex.normSq h * ‖beta h‖ * K * t^2 * Complex.normSq z by ring,
    shell_difference hh ha, Complex.normSq_div, Complex.normSq_ofReal]
  field_simp [Complex.normSq_eq_zero.not.mpr hh, beta_norm_ne_zero h1, ht]
  ring

private lemma jet_residue {u h : ℂ} {e : ℕ → ℝ} {f : ℕ → ℂ} {v a K : ℝ}
    (hu : ‖u‖ = 1) (hh : h ≠ 0) (h1 : h ≠ 1) (ha : beta h = (‖beta h‖ : ℂ) * u)
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hf : Jet u e f v a) :
    Tendsto (fun n => res h (f n) (e n) K) atTop (𝓝 (K - a - kap u h * v^2)) := by
  have hfn : Tendsto (fun n => Complex.normSq (f n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.normSq_one] using
      (Complex.continuous_normSq.tendsto 1).comp (jet_limit hu hp he hf)
  have hv : Complex.normSq (velocity u v) = v^2 := by
    simp only [velocity, Complex.normSq_mul, Complex.normSq_eq_norm_sq u, hu,
      Complex.normSq_ofReal, Complex.normSq_I, mul_one, one_mul, sq]
  have hdn : Tendsto (fun n => Complex.normSq (scaled e f n)) atTop (𝓝 (v^2)) := by
    simpa only [Function.comp_def, hv] using
      (Complex.continuous_normSq.tendsto _).comp (scaled_limit hu hp he hf)
  let C := (1 - 2 * ‖beta h‖ * u.re) / (2 * ‖beta h‖)
  have hL := ((hfn.const_mul K).sub hf.nor).add (hdn.const_mul C)
  have hval : K * 1 - (a - u.re / 2 * v^2) + C * v^2 = K - a - kap u h * v^2 := by
    dsimp only [C, kap]
    field_simp [beta_norm_ne_zero h1]
    ring
  rw [hval] at hL
  exact hL.congr fun n => (res_expansion hh h1 ha (hp n).ne' (f n) K).symm

/-- The limit, product, inverse and shell-residual rules for a centered jet. -/
theorem jetRules : JetRules := ⟨jet_limit, jet_mul, jet_inv, jet_residue⟩

end E97
