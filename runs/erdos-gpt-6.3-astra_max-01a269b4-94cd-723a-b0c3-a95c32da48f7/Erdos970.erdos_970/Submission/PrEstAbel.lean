import Submission.PrEstCount

/-!
Abel summation with a common error estimate for two applications. We use
`f = 1/t` with weights `log p`, then `f = 1/log t` with weights `log p / p`.
In both cases the main term of the boundary expression is 1, and the
integrated error is dominated by a constant times `dt / (t log² t)`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PrEst
open Real Finset Filter MeasureTheory

private def coeff (w : ℕ → ℝ) (n : ℕ) : ℝ := if n.Prime then w n else 0

private lemma sum_coeff (w : ℕ → ℝ) (t : ℝ) :
    (∑ n ∈ Icc 0 ⌊t⌋₊, coeff w n) = ∑ p ∈ pr 0 t, w p := by
  have he : (Icc 0 ⌊t⌋₊).filter Nat.Prime = pr 0 t := by
    ext p
    simp only [pr, mem_filter, mem_Icc, Nat.mem_primesLE, Nat.zero_le, true_and, Nat.cast_pos]
    exact ⟨fun h ↦ ⟨h, h.2.pos⟩, fun h ↦ h.1⟩
  rw [← he, sum_filter]
  rfl

private lemma abel_pr (w : ℕ → ℝ) (f k : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hd : deriv f = fun t ↦ -k t) (hk : ContinuousOn k (Set.Icc a b)) :
    (∑ p ∈ pr a b, f p * w p) =
      f b * (∑ p ∈ pr 0 b, w p) - f a * (∑ p ∈ pr 0 a, w p) +
       ∫ t in a..b, k t * ∑ p ∈ pr 0 t, w p := by
  have he : pr a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_pr, mem_filter, mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff (ha.trans hab)]
    tauto
  have hi : IntegrableOn (deriv f) (Set.Icc a b) := by
    rw [hd]
    exact hk.neg.integrableOn_Icc
  rw [he, sum_filter]
  trans ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f p * coeff w p
  · refine sum_congr rfl fun p _ ↦ ?_
    simp [coeff]
  rw [sum_mul_eq_sub_sub_integral_mul _ ha hab hf hi, ← intervalIntegral.integral_of_le hab]
  simp only [hd, sum_coeff, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add]

lemma continuous_kernel {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ ↦ t⁻¹ / (log t)^2) (Set.Icc a b) := by
  intro t ht
  have ht1 := ha.trans_le ht.1
  have ht0 : t ≠ 0 := by linarith
  have hl : (log t)^2 ≠ 0 := pow_ne_zero _ (log_pos ht1).ne'
  exact ContinuousAt.continuousWithinAt (by fun_prop)

/-- The coefficient sum `S(t)` approximates `1/f(t)` in the boundary
term, and `k(t) S(t)` approximates the main integrand `g(t)`. -/
lemma abel_bound (w : ℕ → ℝ) (f k g : ℝ → ℝ) {a b C E : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hd : deriv f = fun t ↦ -k t) (hk : ContinuousOn k (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b))
    (hbdy : ∀ t ∈ Set.Icc a b, |f t * (∑ p ∈ pr 0 t, w p) - 1| ≤ E)
    (herr : ∀ t ∈ Set.Icc a b, |k t * (∑ p ∈ pr 0 t, w p) - g t| ≤ C * (t⁻¹ / (log t)^2)) :
    |(∑ p ∈ pr a b, f p * w p) - ∫ t in a..b, g t| ≤ 2*E + C / log a := by
  have ha0 : 0 ≤ a := by linarith
  have hi : IntervalIntegrable (fun t ↦ k t * ∑ p ∈ pr 0 t, w p) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa only [sum_coeff] using integrableOn_mul_sum_Icc (coeff w) (m := 0) ha0
      (hk.integrableOn_Icc (μ := volume))
  have hi' : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg.integrableOn_Icc
  rw [abel_pr w f k ha0 hab hf hd hk, add_sub_assoc, ← intervalIntegral.integral_sub hi hi']
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (abs_sub_le _ 1 _).trans
    rw [abs_sub_comm 1, two_mul]
    exact add_le_add (hbdy b ⟨hab, le_rfl⟩) (hbdy a ⟨le_rfl, hab⟩)
  · have hb := ha.trans_le hab
    rw [← Real.norm_eq_abs]
    apply le_trans (b := ∫ t in a..b, C * (t⁻¹ / (log t)^2))
    · refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ ?_
      · refine Eventually.of_forall fun t ht ↦ ?_
        rw [Real.norm_eq_abs]
        exact herr t ⟨ht.1.le, ht.2⟩
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
        exact (continuousOn_const.mul (continuous_kernel ha)).integrableOn_Icc
    · rw [intervalIntegral.integral_const_mul, integral_inv_div_log_sq ha hb, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (log_pos hb).le)) hC

end E970.PrEst
