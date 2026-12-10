import Submission.E773.Base

/-! Parity projections on the signed, zero-erased root box, normalized by `rootN Y`
(not by the cardinality of a parity class). No positivity assumption on `Y` is needed. -/

noncomputable section
namespace E773
open Finset Complex

/-- `false` takes the even roots, `true` the odd roots. -/
def parMean (Y : ℕ) (odd : Bool) (v : Wave) : ℂ :=
  (∑ z ∈ (rootBox Y).filter (fun z => z % 2 = if odd then 1 else 0), v z) / (rootN Y : ℂ)

/-- Matched ordered pair of parity means. -/
def parPair (Y : ℕ) (g k : Wave) : ℝ :=
  (parMean Y false g).re * (parMean Y false k).re +
    (parMean Y true g).re * (parMean Y true k).re

lemma parMean_sub (Y : ℕ) (b : Bool) (f g : Wave) :
    parMean Y b (f - g) = parMean Y b f - parMean Y b g := by
  simp only [parMean, Pi.sub_apply, sum_sub_distrib, sub_div]

lemma parMean_false_add_true (Y : ℕ) (v : Wave) :
    parMean Y false v + parMean Y true v = mean Y v := by
  unfold parMean mean
  rw [← add_div]
  congr 1
  simp only [sum_filter, Bool.false_eq_true, ↓reduceIte, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> simp [h]

lemma chirp_zero_half (z : ℤ) :
    chirp 0 (1 / 2) z = if z % 2 = 0 then 1 else -1 := by
  unfold chirp e
  simp only [zero_mul, zero_add]
  rw [show ((2 * Real.pi * (1 / 2 * (z : ℝ)) : ℝ) : ℂ) * I =
    (z : ℂ) * ((Real.pi : ℂ) * I) by push_cast; ring]
  simp only [Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite, Int.even_iff]

lemma parMean_false_sub_true (Y : ℕ) (v : Wave) :
    parMean Y false v - parMean Y true v = corr Y v 0 (1 / 2) := by
  unfold parMean corr mean
  rw [← sub_div]
  congr 1
  simp only [sum_filter, Bool.false_eq_true, ↓reduceIte, ← sum_sub_distrib, chirp_zero_half]
  refine sum_congr rfl fun z _ => ?_
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> simp [h]

lemma parMean_false_eq_corr (Y : ℕ) (v : Wave) :
    parMean Y false v = (corr Y v 0 0 + corr Y v 0 (1 / 2)) / 2 := by
  rw [show corr Y v 0 0 = mean Y v by simp [corr, chirp, e],
    ← parMean_false_add_true, ← parMean_false_sub_true]
  ring

lemma parMean_true_eq_corr (Y : ℕ) (v : Wave) :
    parMean Y true v = (corr Y v 0 0 - corr Y v 0 (1 / 2)) / 2 := by
  rw [show corr Y v 0 0 = mean Y v by simp [corr, chirp, e],
    ← parMean_false_add_true, ← parMean_false_sub_true]
  ring

lemma norm_parMean_le_of_flat {Y : ℕ} (b : Bool) {v : Wave} {d : ℝ} (h : Flat Y v d) :
    ‖parMean Y b v‖ ≤ d := by
  cases b with
  | false =>
    rw [parMean_false_eq_corr, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (norm_add_le _ _).trans (by linarith [h 0 0, h 0 (1/2)])
  | true =>
    rw [parMean_true_eq_corr, norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (norm_sub_le _ _).trans (by linarith [h 0 0, h 0 (1/2)])

lemma parMean_sub_le {Y : ℕ} (b : Bool) {f g : Wave} {d : ℝ} (h : Flat Y (f - g) d) :
    ‖parMean Y b f - parMean Y b g‖ ≤ d := by
  rw [← parMean_sub]
  exact norm_parMean_le_of_flat b h

lemma parMean_re (Y : ℕ) (b : Bool) (f : Wave) :
    (parMean Y b f).re =
      (∑ z ∈ (rootBox Y).filter (fun z => z % 2 = if b then 1 else 0), (f z).re) /
        (rootN Y : ℝ) := by
  rw [parMean, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]

lemma parMean_re_sub_abs_le {Y : ℕ} (b : Bool) {f g : Wave} {d : ℝ} (h : Flat Y (f - g) d) :
    |(parMean Y b f).re - (parMean Y b g).re| ≤ d := by
  simpa only [Complex.sub_re] using
    (Complex.abs_re_le_norm _).trans (parMean_sub_le b h)

/-- On the signed box the sum of the two parity masses is at most two. -/
lemma mean_re_le_two_of_re_le_one {Y : ℕ} {f : Wave}
    (hf : ∀ z ∈ rootBox Y, (f z).re ≤ 1) : (mean Y f).re ≤ 2 := by
  have hz : (0 : ℤ) ∈ intBox (rootN Y) := mem_Icc.mpr ⟨by simp, by simp⟩
  have hc : (rootBox Y).card = 2 * rootN Y := by
    rw [rootBox, card_erase_of_mem hz, intBox, Int.card_Icc]
    omega
  rw [mean, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
  calc
    _ ≤ (∑ _z ∈ rootBox Y, (1 : ℝ)) / (rootN Y : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum hf) (Nat.cast_nonneg _)
    _ = 2 * (rootN Y : ℝ) / (rootN Y : ℝ) := by simp [hc]
    _ ≤ 2 := by by_cases hN : rootN Y = 0 <;> simp [hN]

private lemma parity_coordinate_lower {u v w s t : ℝ} (hu : 0 ≤ u)
    (hv : |u - v| ≤ s) (hw : |u - w| ≤ t) : u^2 - u*(s+t) - s*t ≤ v*w := by
  have hprod : |(u-v)*(u-w)| ≤ s*t := by
    rw [abs_mul]
    exact mul_le_mul hv hw (abs_nonneg _) ((abs_nonneg _).trans hv)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (abs_le.mp hv).2 (abs_le.mp hw).2) hu
  nlinarith only [hsum, (abs_le.mp hprod).1]

/-- The mass-sensitive estimate only requires a lower bound on the real part of `f`. -/
lemma parPair_lower_mass {Y : ℕ} {f g1 g2 : Wave} {d1 d2 : ℝ}
    (hf : ∀ z ∈ rootBox Y, 0 ≤ (f z).re)
    (h1 : Flat Y (f - g1) d1) (h2 : Flat Y (f - g2) d2) :
    (mean Y f).re^2 / 2 - (mean Y f).re * (d1+d2) - 2*d1*d2 ≤ parPair Y g1 g2 := by
  have hp (b : Bool) : 0 ≤ (parMean Y b f).re := by
    rw [parMean_re]
    exact div_nonneg (sum_nonneg fun z hz => hf z (mem_filter.mp hz).1) (Nat.cast_nonneg _)
  have h (b : Bool) := parity_coordinate_lower (hp b) (parMean_re_sub_abs_le b h1)
    (parMean_re_sub_abs_le b h2)
  have hsum : (parMean Y false f).re + (parMean Y true f).re = (mean Y f).re :=
    congrArg Complex.re (parMean_false_add_true Y f)
  rw [← hsum, parPair]
  nlinarith only [h false, h true, sq_nonneg ((parMean Y false f).re - (parMean Y true f).re)]

/-- Uniform estimate with explicit absolute constant `2`. Neither approximant need be positive. -/
lemma parPair_lower {Y : ℕ} {f g1 g2 : Wave} {d1 d2 : ℝ}
    (hf : ∀ z ∈ rootBox Y, 0 ≤ (f z).re ∧ (f z).re ≤ 1)
    (h1 : Flat Y (f - g1) d1) (h2 : Flat Y (f - g2) d2) :
    (mean Y f).re^2 / 2 - 2*(d1+d2+d1*d2) ≤ parPair Y g1 g2 := by
  have hd : 0 ≤ d1+d2 := add_nonneg ((norm_nonneg _).trans (h1 0 0))
    ((norm_nonneg _).trans (h2 0 0))
  have hmu := mean_re_le_two_of_re_le_one (fun z hz => (hf z hz).2)
  linarith only [mul_le_mul_of_nonneg_right hmu hd,
    parPair_lower_mass (fun z hz => (hf z hz).1) h1 h2]

private lemma parity_sum_products {R : Type*} [CommSemiring R] (s : Finset ℤ) (f g : ℤ → R) :
    (∑ z ∈ s.filter (fun z => z % 2 = 0), f z) * (∑ w ∈ s.filter (fun w => w % 2 = 0), g w) +
    (∑ z ∈ s.filter (fun z => z % 2 = 1), f z) * (∑ w ∈ s.filter (fun w => w % 2 = 1), g w) =
    ∑ z ∈ s, ∑ w ∈ s, if z % 2 = w % 2 then f z * g w else 0 := by
  simp only [sum_filter, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rcases Int.emod_two_eq_zero_or_one z with hz | hz <;>
    rcases Int.emod_two_eq_zero_or_one w with hw | hw <;> simp [hz, hw]

/-- Complex bilinear (not sesquilinear) equal-parity identity. -/
lemma parMean_mul_add_eq_doubleSum (Y : ℕ) (g k : Wave) :
    parMean Y false g * parMean Y false k + parMean Y true g * parMean Y true k =
    (∑ z ∈ rootBox Y, ∑ w ∈ rootBox Y, if z % 2 = w % 2 then g z * k w else 0) /
      (rootN Y : ℂ)^2 := by
  simp only [parMean, Bool.false_eq_true, ↓reduceIte, div_mul_div_comm, ← add_div, pow_two]
  rw [parity_sum_products]

lemma parPair_eq_doubleSum (Y : ℕ) (g k : Wave) :
    parPair Y g k = (∑ z ∈ rootBox Y, ∑ w ∈ rootBox Y,
      if z % 2 = w % 2 then (g z).re * (k w).re else 0) / (rootN Y : ℝ)^2 := by
  simp only [parPair, parMean_re, Bool.false_eq_true, ↓reduceIte, div_mul_div_comm,
    ← add_div, pow_two]
  rw [parity_sum_products]

/-- For real inputs even just on the root box, the real `parPair` is the actual
normalized complex equal-parity sum, without stripping off any imaginary parts. -/
lemma parPair_coe_eq_doubleSum {Y : ℕ} {g k : Wave}
    (hg : ∀ z ∈ rootBox Y, (g z).im = 0) (hk : ∀ z ∈ rootBox Y, (k z).im = 0) :
    (parPair Y g k : ℂ) =
      (∑ z ∈ rootBox Y, ∑ w ∈ rootBox Y, if z % 2 = w % 2 then g z * k w else 0) /
        (rootN Y : ℂ)^2 := by
  rw [parPair_eq_doubleSum]
  push_cast
  congr 1
  refine sum_congr rfl fun z hz => sum_congr rfl fun w hw => ?_
  split_ifs
  · simp only [Complex.ofReal_mul]
    rw [show ((g z).re : ℂ) = g z from Complex.ext rfl ((hg z hz).symm),
      show ((k w).re : ℂ) = k w from Complex.ext rfl ((hk w hw).symm)]
  · rfl

end E773
