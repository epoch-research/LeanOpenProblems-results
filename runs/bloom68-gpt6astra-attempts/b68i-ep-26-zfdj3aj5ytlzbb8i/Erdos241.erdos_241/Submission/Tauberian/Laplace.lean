import Mathlib

/-!
# The logarithmic summatory function and its Laplace remainder

This file proves the Abel-summation and change-of-variables part of the bounded
Wiener--Ikehara argument.  It does not assume a Tauberian theorem.

All coefficients at index zero are ignored, exactly as in `LSeries`.
-/

noncomputable section

namespace Erdos241.Tauberian

open Filter Finset MeasureTheory
open scoped Topology Asymptotics

/-- Inclusive summatory function, excluding the coefficient at zero. -/
def summatory (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Ioc 0 ⌊x⌋₊, a n

/-- The bounded function on logarithmic scale. -/
def logSummatory (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  summatory a (Real.exp t) / Real.exp t

/-- Subtract the constant main term on the positive half-line only. -/
def logRemainder (a : ℕ → ℝ) : ℝ → ℂ :=
  Set.Ioi (0 : ℝ) |>.indicator (fun t ↦ (logSummatory a t : ℂ) - 1)

/-- Boundary remainder after Abel summation and translation of the pole to zero. -/
def laplaceBoundary (G : ℂ → ℂ) (z : ℂ) : ℂ := (G (1 + z) - 1) / (1 + z)

lemma summatory_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (x : ℝ) :
    0 ≤ summatory a x :=
  sum_nonneg fun n _ ↦ ha n

lemma summatory_monotone {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Monotone (summatory a) := by
  intro x y hxy
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    (fun n _ _ ↦ ha n)

lemma summatory_measurable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Measurable (summatory a) := (summatory_monotone ha).measurable

lemma summatory_eq_zero_of_lt_one (a : ℕ → ℝ) {x : ℝ} (hx : x < 1) :
    summatory a x = 0 := by
  simp [summatory, Nat.floor_eq_zero.mpr hx]

lemma logSummatory_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (t : ℝ) :
    0 ≤ logSummatory a t :=
  div_nonneg (summatory_nonneg ha _) (Real.exp_pos _).le

lemma logSummatory_le {a : ℕ → ℝ} {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) (t : ℝ) :
    logSummatory a t ≤ C := by
  exact (div_le_iff₀ (Real.exp_pos t)).mpr (hC _ (Real.exp_pos _).le)

lemma bound_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) : 0 ≤ C := by
  have h := (summatory_nonneg ha 1).trans (hC 1 zero_le_one)
  simpa using h

lemma logSummatory_measurable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Measurable (logSummatory a) :=
  ((summatory_measurable ha).comp Real.measurable_exp).div Real.measurable_exp

lemma logSummatory_eq_zero_of_neg (a : ℕ → ℝ) {t : ℝ} (ht : t < 0) :
    logSummatory a t = 0 := by
  rw [logSummatory, summatory_eq_zero_of_lt_one a (by simpa using Real.exp_lt_exp.mpr ht),
    zero_div]

/-- The slow-decrease property coming from monotonicity of the original sum. -/
lemma logSummatory_slow_decrease {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Real.exp (-h) * logSummatory a t ≤ logSummatory a (t + h) := by
  have hmono := summatory_monotone ha (Real.exp_le_exp.mpr (le_add_of_nonneg_right hh) :
    Real.exp t ≤ Real.exp (t + h))
  rw [Real.exp_add] at hmono
  dsimp [logSummatory]
  rw [Real.exp_add, Real.exp_neg]
  convert! (div_le_div_of_nonneg_right hmono
    (mul_nonneg (Real.exp_pos t).le (Real.exp_pos h).le)) using 1
  ring

lemma logRemainder_measurable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Measurable (logRemainder a) :=
  ((Complex.measurable_ofReal.comp (logSummatory_measurable ha)).sub measurable_const).indicator
    measurableSet_Ioi

lemma logRemainder_norm_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) (t : ℝ) :
    ‖logRemainder a t‖ ≤ C + 1 := by
  have hC0 := bound_nonneg ha hC
  by_cases ht : 0 < t
  · rw [logRemainder, Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht)]
    calc
      ‖(logSummatory a t : ℂ) - 1‖ ≤ ‖(logSummatory a t : ℂ)‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ = logSummatory a t + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (logSummatory_nonneg ha t), norm_one]
      _ ≤ C + 1 := by linarith [logSummatory_le hC t]
  · simp only [logRemainder, Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht), norm_zero]
    linarith

lemma logRemainder_eq_zero {a : ℕ → ℝ} {t : ℝ} (ht : t ≤ 0) :
    logRemainder a t = 0 :=
  Set.indicator_of_notMem (not_lt.mpr ht) _

lemma summatory_isBigO {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) :
    (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, a k) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [] with n
  simpa only [Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun k _ ↦ ha k)), abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    summatory, Nat.floor_natCast, ← Icc_add_one_left_eq_Ioc, Nat.zero_add] using hC n (Nat.cast_nonneg n)

lemma lseriesSummable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (a n : ℂ)) s :=
  LSeriesSummable_of_sum_norm_bigO_and_nonneg (summatory_isBigO ha hC) ha zero_le_one hs

lemma integrableOn_logSummatory_mul_exp {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (logSummatory a t : ℂ) * Complex.exp (-z * t))
      (Set.Ioi 0) := by
  apply (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0).bdd_mul (c := C)
    ((Complex.measurable_ofReal.comp (logSummatory_measurable ha)).aestronglyMeasurable.restrict)
  filter_upwards [] with t
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (logSummatory_nonneg ha t)]
    using logSummatory_le hC t

/-- The original Dirichlet series is the Laplace transform of the bounded
logarithmic summatory function, multiplied by `1 + z`. -/
theorem summatory_laplace {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) {z : ℂ} (hz : 0 < z.re) :
    LSeries (fun n ↦ (a n : ℂ)) (1 + z) =
      (1 + z) * ∫ t : ℝ in Set.Ioi 0,
        (logSummatory a t : ℂ) * Complex.exp (-z * t) := by
  have hs : 1 < (1 + z).re := by simpa using hz
  rw [LSeries_eq_mul_integral_of_nonneg a zero_le_one hs (summatory_isBigO ha hC) ha]
  congr 1
  rw [← Real.exp_zero, ← integral_comp_exp_Ioi _ 0]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have hexp : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)
  have hlog : Complex.log (Real.exp t) = (t : ℂ) := by
    rw [← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  simp only [Complex.real_smul, Complex.cpow_def_of_ne_zero hexp,
    hlog, logSummatory, summatory, Complex.ofReal_div, Complex.ofReal_sum,
    ← Icc_add_one_left_eq_Ioc, Nat.zero_add]
  rw [div_eq_mul_inv, Complex.ofReal_exp, ← Complex.exp_neg]
  rw [← mul_assoc, mul_comm (Complex.exp (t : ℂ)), mul_assoc, ← Complex.exp_add,
    mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma laplaceBoundary_continuousOn {G : ℂ → ℂ}
    (hG : ContinuousOn G {s | 1 ≤ s.re}) :
    ContinuousOn (laplaceBoundary G) {z | 0 ≤ z.re} := by
  apply ContinuousOn.div
  · apply ContinuousOn.sub _ continuousOn_const
    apply hG.comp (continuousOn_const.add continuousOn_id)
    intro z hz
    simpa using hz
  · exact continuousOn_const.add continuousOn_id
  · intro z hz
    apply Complex.ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    exact add_pos_of_pos_of_nonneg zero_lt_one hz

/-- Cancellation of the pole after Abel summation. -/
theorem summatory_laplace_remainder {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) {G : ℂ → ℂ}
    (hG : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n ↦ (a n : ℂ)) s - 1 / (s - 1))
    {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ, logRemainder a t * Complex.exp (-z * t)) = laplaceBoundary G z := by
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have hz1 : 1 + z ≠ 0 := Complex.ne_zero_of_re_pos (by simpa using (add_pos zero_lt_one hz))
  have he : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  have hid : (fun t : ℝ ↦ logRemainder a t * Complex.exp (-z * t)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun t ↦ ((logSummatory a t : ℂ) - 1) * Complex.exp (-z * t)) := by
    ext t
    by_cases ht : 0 < t <;> simp [logRemainder, ht]
  rw [hid, integral_indicator measurableSet_Ioi]
  simp_rw [sub_mul, one_mul]
  rw [integral_sub (integrableOn_logSummatory_mul_exp ha hC hz) he,
    integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have h := summatory_laplace ha hC hz
  rw [laplaceBoundary, hG (1 + z) (by simpa using hz), add_sub_cancel_left, h]
  field_simp
  ring

/-- All analytic data for a bounded half-line Laplace theorem, derived from the
three hypotheses of bounded Wiener--Ikehara. -/
theorem logRemainder_boundary_data {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) {G : ℂ → ℂ}
    (hGc : ContinuousOn G {s | 1 ≤ s.re})
    (hG : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n ↦ (a n : ℂ)) s - 1 / (s - 1)) :
    Measurable (logRemainder a) ∧
      (∀ t, ‖logRemainder a t‖ ≤ C + 1) ∧
      (∀ t ≤ 0, logRemainder a t = 0) ∧
      ContinuousOn (laplaceBoundary G) {z | 0 ≤ z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        (∫ t : ℝ, logRemainder a t * Complex.exp (-z * t)) = laplaceBoundary G z :=
  ⟨logRemainder_measurable ha, logRemainder_norm_le ha hC,
    fun _ ht ↦ logRemainder_eq_zero ht, laplaceBoundary_continuousOn hGc,
    fun _ hz ↦ summatory_laplace_remainder ha hC hG hz⟩

end Erdos241.Tauberian
