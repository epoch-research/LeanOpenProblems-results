import Submission.PrEstMert

/-!
A second partial summation gives the sum of prime reciprocals on `(a,b]`.
Its error is uniform in the upper endpoint, even as `b` grows arbitrarily
large relative to `a`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PrEst
open Real Finset Filter

/-- The effective reciprocal-prime estimate with cancellation of the
Mertens constant between the two endpoints. -/
lemma reciprocal_pr : ∃ C : ℝ, 1 ≤ C ∧ ∀ a b : ℝ, 1 < a → a ≤ b →
    |(∑ p ∈ pr a b, 1 / (p:ℝ)) - (log (log b) - log (log a))| ≤ C / log a := by
  obtain ⟨C, hC, h⟩ := mert_real
  have hC0 : 0 ≤ C := by linarith
  refine ⟨3*C, by linarith, ?_⟩
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have he : (∑ p ∈ pr a b, 1 / (p:ℝ)) = ∑ p ∈ pr a b, (log p)⁻¹ * (log p / (p:ℝ)) := by
    refine sum_congr rfl fun p hp ↦ ?_
    have hl := log_pos (ha.trans (mem_pr.mp hp).2.1)
    rw [← mul_div_assoc, inv_mul_cancel₀ hl.ne']
  rw [he, ← integral_inv_div_log ha (ha.trans_le hab)]
  refine le_trans (abel_bound (fun p ↦ log p / (p:ℝ)) (fun t ↦ (log t)⁻¹)
    (fun t ↦ t⁻¹ / (log t)^2) (fun t ↦ t⁻¹ / log t) (E := C / log a) ha hab
    hC0 ?_ ?_ (continuous_kernel ha) ?_ ?_ ?_) ?_
  · intro t ht
    exact differentiableOn_inv_log.differentiableAt (Ioi_mem_nhds (ha.trans_le ht.1))
  · simp only [deriv_inv_log, neg_div]
  · intro t ht
    have ht0 := (ha0.trans_le ht.1).ne'
    have hl := (log_pos (ha.trans_le ht.1)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  · intro t ht
    have ht1 := ha.trans_le ht.1
    have hl := log_pos ht1
    calc
      _ = (log t)⁻¹ * |(∑ p ∈ pr 0 t, log p / (p:ℝ)) - log t| := by
        rw [← inv_mul_cancel₀ hl.ne', ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hl)]
      _ ≤ (log t)⁻¹ * C := mul_le_mul_of_nonneg_left (h t ht1.le) (by positivity)
      _ = C / log t := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ C / log a := div_le_div_of_nonneg_left hC0 (log_pos ha) (log_le_log ha0 ht.1)
  · intro t ht
    have ht0 := ha0.trans_le ht.1
    have ht1 := ha.trans_le ht.1
    have hl := log_pos ht1
    have he' : t⁻¹ / (log t)^2 * log t = t⁻¹ / log t := by field_simp
    rw [← he', ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < t⁻¹ / (log t)^2),
      mul_comm C]
    exact mul_le_mul_of_nonneg_left (h t ht1.le) (by positivity)
  · exact le_of_eq (by ring)

/-- In particular we have an absolute-error bound for the whole sum. -/
lemma reciprocal_up_to : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ pr 0 x, 1 / (p:ℝ)) - log (log x)| ≤ C := by
  obtain ⟨C, hC, h⟩ := reciprocal_pr
  let K := (∑ p ∈ pr 0 2, 1 / (p:ℝ)) - log (log 2)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 < C := by linarith
  refine ⟨C / log 2 + |K| + 1, by linarith [div_pos hc hl, abs_nonneg K], ?_⟩
  intro x hx
  have he := sum_pr_split (fun p ↦ 1 / (p:ℝ)) (by norm_num : (0:ℝ) ≤ 2) hx
  obtain ⟨h1,h2⟩ := abs_le.mp (h 2 x (by norm_num) hx)
  rw [abs_le]
  dsimp [K]
  constructor <;> linarith [le_abs_self K, neg_le_abs K]

end E970.PrEst
