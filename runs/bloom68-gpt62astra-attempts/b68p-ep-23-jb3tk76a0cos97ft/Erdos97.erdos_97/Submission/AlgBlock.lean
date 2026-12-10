import Submission.AlgCircles

/-! Equal-radius incidences in the eight-type block `R`.
The two mixed center rows require the scalar bounds on `dd` and a nonzero center.
The leaf arrow holds for every parameter, with no nonzero-scale condition. -/
namespace E97Cert
open Complex (normSq)

private theorem cayley_re {z : ℂ} (hr : |z.re| ≤ 1/8) (hi : |z.im| ≤ 1/8) :
    1/2 ≤ ((1+z)/(1-z)).re := by
  have hr2 : z.re^2 ≤ (1/8:ℝ)^2 := sq_le_sq.mpr (by simpa using hr)
  have hi2 : z.im^2 ≤ (1/8:ℝ)^2 := sq_le_sq.mpr (by simpa using hi)
  have hp : 0 < normSq (1-z) := by
    apply Complex.normSq_pos.mpr
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at he
    linarith only [(abs_le.mp hr).2, he]
  rw [Complex.div_re, ← add_div, le_div_iff₀ hp]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  nlinarith only [hr2, hi2, (abs_le.mp hr).1]

/-- A coarse, analytic lower bound ensures the tiny-leaf `hh` has real discriminant. -/
private theorem dd_ge_one (j : ℕ) (hj : j < 2) : 1 ≤ dd j := by
  have he : 0 ≤ ep ∧ ep ≤ 1/8 := by
    constructor
    · unfold ep; positivity
    · apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) (by decide : 3 ≤ 260))
  have hd : 1 < d := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr : |mm.re| ≤ 1/8 := by
    change |(-ep/(2*d))| ≤ _
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg he.1 (by linarith)), div_le_iff₀ (by linarith)]
    linarith only [hd, he.2]
  have hi : |mm.im| ≤ 1/8 := by
    change |ep/2| ≤ _
    rw [abs_of_nonneg (div_nonneg he.1 (by norm_num))]; linarith only [he.2]
  have hr' : 1/2 ≤ (ctr (1-j)/ctr j).re := by
    interval_cases j
    · simpa [ctr, bigB] using cayley_re hr hi
    · have H := cayley_re (z := -mm) (by simpa using hr) (by simpa using hi)
      simpa [ctr, bigB, one_div_div, sub_eq_add_neg] using H
  have hr'' : 1 ≤ (ctr (1-j)/ctr j-wc).re := by
    simp only [Complex.sub_re, wc]; linarith only [hr']
  exact (one_le_mul_of_one_le_of_one_le hr'' hr'').trans (Complex.re_sq_le_normSq _)

private theorem center_other (H J : ℂ) (hc : H ≠ 0) :
    normSq (H - w*J) = normSq H * normSq (J/H-wc) := by
  have e : H*(1-w*(J/H)) = H-w*J := by field_simp
  rw [← e, Complex.normSq_mul, normSq_one_sub_w_mul]

private theorem center_w_leaf (H : ℂ) (v : ℝ) :
    normSq (H - w*(H*zz v)) = normSq H * (3/(1+v^2)) := by
  rw [show H-w*(H*zz v) = H*(1-w*zz v) by ring,
    Complex.normSq_mul, normSq_one_sub_w_mul, zz_hit_wc]

private theorem center_wc_leaf (H : ℂ) (v : ℝ) :
    normSq (H - wc*(H*zz v)) = normSq H * (3*(1-d*(v/(1+v^2)))) := by
  rw [show H-wc*(H*zz v) = H*(1-wc*zz v) by ring,
    Complex.normSq_mul, normSq_one_sub_wc_mul, zz_hit_w, normSq_zz]; ring

private theorem vv_ratio (j : ℕ) (hd : 0 < dd j ∧ dd j < 3) : 3/(1+(vv j)^2) = dd j := by
  have hv : 0 ≤ 3/dd j-1 := sub_nonneg.mpr ((le_div_iff₀ hd.1).2 (by linarith only [hd.2]))
  rw [vv, Real.sq_sqrt hv, show 1+(3/dd j-1) = 3/dd j by ring, div_div_eq_mul_div]; ring

private theorem tiny_radius (j : ℕ) (hj : j < 2) (hd : dd j < 3) :
    3*(1-d*(tiny j/(1+(tiny j)^2))) = dd j := by
  let c := (3-dd j)/(3*d)
  have hD : 0 < 3*d := by linarith only [three_halves_lt_d]
  have hc : 0 ≤ c := div_nonneg (by linarith only [hd]) hD.le
  have hC : c ≤ 1/2 := (div_le_iff₀ hD).2 (by linarith only [dd_ge_one j hj, three_halves_lt_d])
  have hrad : 0 ≤ 1-4*c^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-2*c by linarith) (show 0 ≤ 1+2*c by linarith)]
  change 3*(1-d*(hh c/(1+(hh c)^2))) = dd j
  rw [hh_ratio c hrad]; dsimp [c]; field_simp [ne_of_gt (show 0 < d by linarith only [three_halves_lt_d])]; ring

/-- Four equal squared distances at mixed center `j`: the other center, the two
signed leaves (all at rotation 1), and the tiny leaf at rotation 2. -/
theorem rCenter_row (j : ℕ) (hj : j < 2) (hd : 0 < dd j ∧ dd j < 3) (hc : ctr j ≠ 0) :
    normSq (rpt j - w*rpt (1-j))       = normSq (rpt j)*dd j ∧
    normSq (rpt j - w*rpt (2+3*j))     = normSq (rpt j)*dd j ∧
    normSq (rpt j - w*rpt (2+3*j+1))   = normSq (rpt j)*dd j ∧
    normSq (rpt j - wc*rpt (2+3*j+2))  = normSq (rpt j)*dd j := by
  have e₀ : rpt j = ctr j := if_pos hj
  have e₁ : rpt (1-j) = ctr (1-j) := if_pos (by omega)
  have e₂ : rpt (2+3*j) = ctr j*zz (vv j) := by interval_cases j <;> rfl
  have e₃ : rpt (2+3*j+1) = ctr j*zz (-vv j) := by interval_cases j <;> rfl
  have e₄ : rpt (2+3*j+2) = ctr j*zz (tiny j) := by interval_cases j <;> rfl
  rw [e₀, e₁, e₂, e₃, e₄, center_w_leaf, center_w_leaf, neg_sq, vv_ratio j hd,
    center_wc_leaf, tiny_radius j hj hd.2]
  exact ⟨center_other _ _ hc, rfl, rfl, rfl⟩

/-- Every leaf hits rotation 1 of its own parent at its own squared radius. -/
theorem rLeaf_row (k : ℕ) (hk : 2 ≤ k) (hK : k < 8) :
    normSq (rpt k - w*rpt ((k-2)/3)) = 3*normSq (rpt k) := by
  have h : (k-2)/3 < 2 := by omega
  simp only [rpt, if_neg (not_lt.mpr hk), if_pos h]
  exact scaled_zz_hit_w _ _

end E97Cert
