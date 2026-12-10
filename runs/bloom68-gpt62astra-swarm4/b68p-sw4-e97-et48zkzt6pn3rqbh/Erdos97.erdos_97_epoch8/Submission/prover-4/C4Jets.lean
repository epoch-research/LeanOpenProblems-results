import Submission.Core

/-! Multiplicative calculus for the moving frame in `E97.Jet`. -/

noncomputable section
open Filter
open scoped Topology ComplexConjugate

namespace E97.C4

lemma conj_mul_unit {u : ℂ} (hu : ‖u‖ = 1) : conj u * u = 1 := by
  simp [Complex.conj_mul', hu]

private lemma unit_mul_conj {u : ℂ} (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [mul_comm, conj_mul_unit hu]

/-- The first-order displacement, in the unit frame. -/
def scaled (u : ℂ) (t : ℝ) (z : ℂ) : ℂ := conj u * (z - 1) / (t : ℂ)

private lemma scaled_times (u z : ℂ) {t : ℝ} (ht : 0 < t) :
    scaled u t z * (t : ℂ) = conj u * (z - 1) :=
  div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')

variable {u : ℂ} {e : ℕ → ℝ} {f g : ℕ → ℂ} {v a w b : ℝ}

lemma scaled_lim (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) (hf : Jet u e f v a) :
    Tendsto (fun n => scaled u (e n) (f n)) atTop (𝓝 ((v : ℂ) * Complex.I)) := by
  have hr : Tendsto (fun n => normal u (f n - 1) / e n) atTop (𝓝 0) := by
    have h := hf.nor.mul he
    rw [mul_zero] at h
    apply h.congr
    intro n
    field_simp [(hp n).ne']
  have h := hr.ofReal.add (hf.tan.ofReal.mul_const Complex.I)
  simp only [Complex.ofReal_zero, zero_add] at h
  apply h.congr
  intro n
  simpa only [scaled, Complex.div_ofReal_re, Complex.div_ofReal_im, normal, tangent]
    using Complex.re_add_im (scaled u (e n) (f n))

lemma jet_lim (hu : ‖u‖ = 1) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (hf : Jet u e f v a) : Tendsto f atTop (𝓝 1) := by
  have h := ((((scaled_lim hp he hf).mul he.ofReal).const_mul u).add_const 1)
  simp only [Complex.ofReal_zero, mul_zero, zero_add] at h
  apply h.congr
  intro n
  rw [scaled_times _ _ (hp n), ← mul_assoc, unit_mul_conj hu, one_mul, sub_add_cancel]

/-- The coefficient of the quadratic cross term in the rotated coordinates. -/
private def cross (u : ℂ) (t : ℝ) (z q : ℂ) : ℂ := u * scaled u t z * scaled u t q

private lemma cross_times (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) (z q : ℂ) :
    cross u t z q * ((t^2 : ℝ) : ℂ) = conj u * ((z-1)*(q-1)) := by
  calc
    _ = u * (scaled u t z * (t : ℂ)) * (scaled u t q * (t : ℂ)) := by
      rw [Complex.ofReal_pow]; unfold cross; ring
    _ = (u * conj u) * (conj u * ((z-1)*(q-1))) := by
      rw [scaled_times _ _ ht, scaled_times _ _ ht]; ring
    _ = _ := by rw [unit_mul_conj hu, one_mul]

private lemma cross_lim (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (hf : Jet u e f v a) (hg : Jet u e g w b) :
    Tendsto (fun n => cross u (e n) (f n) (g n)) atTop (𝓝 (-(u * (v : ℂ) * (w : ℂ)))) := by
  have h : u * ((v : ℂ) * Complex.I) * ((w : ℂ) * Complex.I) = -(u * v * w) := calc
    _ = u * v * w * (Complex.I * Complex.I) := by ring
    _ = _ := by simp
  rw [← h]
  exact ((scaled_lim hp he hf).const_mul u).mul (scaled_lim hp he hg)

/-- Adding `e² r` to a rotated displacement contributes only `re (lim r)` to
its second-order normal coefficient. The identity need only hold eventually. -/
private lemma with_quadratic {x r : ℕ → ℂ} {R : ℂ} {N : ℝ}
    (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (ht : Tendsto (fun n => (x n).im / e n) atTop (𝓝 v))
    (hn : Tendsto (fun n => (x n).re / e n^2) atTop (𝓝 N))
    (hr : Tendsto r atTop (𝓝 R))
    (hid : ∀ᶠ n in atTop, conj u * (f n - 1) = x n + r n * ((e n^2 : ℝ) : ℂ))
    (hc : N + R.re = a - u.re / 2 * v^2) : Jet u e f v a := by
  constructor
  · have h := ht.add (((Complex.continuous_im.tendsto R).comp hr).mul he)
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hid] with n hD
    change (x n).im / e n + (r n).im * e n = (conj u * (f n - 1)).im / e n
    rw [hD, Complex.add_im, Complex.im_mul_ofReal]
    field_simp [(hp n).ne']
  · rw [← hc]
    apply (hn.add ((Complex.continuous_re.tendsto R).comp hr)).congr'
    filter_upwards [hid] with n hD
    change (x n).re / e n^2 + (r n).re = (conj u * (f n - 1)).re / e n^2
    rw [hD, Complex.add_re, Complex.re_mul_ofReal]
    field_simp [(hp n).ne']

lemma jet_mul (hu : ‖u‖ = 1) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (hf : Jet u e f v a) (hg : Jet u e g w b) : Jet u e (fun n => f n * g n) (v+w) (a+b) := by
  apply with_quadratic (N := (a - u.re / 2 * v^2) + (b - u.re / 2 * w^2))
      (x := fun n => conj u * (f n-1) + conj u * (g n-1)) hp he
      _ _ (cross_lim hp he hf hg)
  · exact Eventually.of_forall fun n => by rw [cross_times hu (hp n)]; ring
  · simp only [Complex.neg_re, Complex.re_mul_ofReal]; ring
  · simpa only [Complex.add_im, add_div, tangent] using hf.tan.add hg.tan
  · simpa only [Complex.add_re, add_div, normal] using hf.nor.add hg.nor

lemma jet_inv (hu : ‖u‖ = 1) (hp : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0))
    (hf : Jet u e f v a) : Jet u e (fun n => (f n)⁻¹) (-v) (-a) := by
  have hl := jet_lim hu hp he hf
  have hC : Tendsto (fun n => cross u (e n) (f n) (f n) / f n) atTop
      (𝓝 (-(u * (v : ℂ) * (v : ℂ)))) := by
    simpa only [Pi.div_def, div_one] using (cross_lim hp he hf hf).div hl one_ne_zero
  apply with_quadratic (N := -(a - u.re / 2 * v^2))
      (x := fun n => -(conj u * (f n-1))) hp he _ _ hC
  · filter_upwards [hl.eventually_ne one_ne_zero] with n hn
    rw [div_mul_eq_mul_div, cross_times hu (hp n)]
    field_simp [hn]; ring
  · simp only [Complex.neg_re, Complex.re_mul_ofReal]; ring
  · simpa only [Complex.neg_im, neg_div, tangent] using hf.tan.neg
  · simpa only [Complex.neg_re, neg_div, normal] using hf.nor.neg

end E97.C4
