import Submission.PrEstAbel

/-!
Mertens' logarithmically weighted prime sum. We start the partial summation
at a large fixed `a`, so the SW error with exponent 2 is available throughout.
The sum at `a` absorbs the whole initial range by positivity and monotonicity.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

namespace PrEst

private lemma mert_tail {a b : ℝ} (ha : 1 < a) (hl : 1 ≤ log a) (hab : a ≤ b)
    (hθ : ∀ t : ℝ, a ≤ t → |(∑ p ∈ pr 0 t, log p) - t| ≤ t / (log t)^2) :
    |(∑ p ∈ pr a b, log p / (p:ℝ)) - (log b - log a)| ≤ 3 := by
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have he : (∑ p ∈ pr a b, log p / (p:ℝ)) = ∑ p ∈ pr a b, (p:ℝ)⁻¹ * log p := by
    exact sum_congr rfl fun p _ ↦ by rw [div_eq_mul_inv, mul_comm]
  rw [he, ← log_div hb0.ne' ha0.ne', ← integral_inv_of_pos ha0 hb0]
  refine le_trans (abel_bound (fun p ↦ log p) (fun t ↦ t⁻¹) (fun t ↦ (t^2)⁻¹)
    (fun t ↦ t⁻¹) (E := 1) ha hab (C := 1) zero_le_one ?_ deriv_inv' ?_ ?_ ?_ ?_) ?_
  · intro t ht
    have ht0 := (ha0.trans_le ht.1).ne'
    fun_prop
  · intro t ht
    have ht0 := pow_ne_zero 2 (ha0.trans_le ht.1).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  · intro t ht
    have ht0 := (ha0.trans_le ht.1).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  · intro t ht
    have ht0 := ha0.trans_le ht.1
    have hlt := hl.trans (log_le_log ha0 ht.1)
    rw [← inv_mul_cancel₀ ht0.ne', ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht0),
      inv_mul_le_iff₀ ht0, inv_mul_cancel₀ ht0.ne', mul_one]
    exact (hθ t ht.1).trans (div_le_self ht0.le (one_le_pow₀ hlt))
  · intro t ht
    have ht0 := ha0.trans_le ht.1
    have hlt := log_pos (ha.trans_le ht.1)
    have h : (t^2)⁻¹ * t = t⁻¹ := by field_simp
    rw [← h, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (t^2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (hθ t ht.1) (by positivity)).trans ?_
    rw [← mul_div_assoc, one_mul]
  · linarith [div_le_self zero_le_one hl]

private lemma mert_sum_nonneg (b : ℝ) : 0 ≤ ∑ p ∈ pr 0 b, log p / (p:ℝ) := by
  refine sum_nonneg fun p hp ↦ div_nonneg (log_nonneg ?_) (Nat.cast_nonneg _)
  exact Nat.one_le_cast.mpr (mem_pr.mp hp).1.one_le

/-- Mertens' first theorem in the original variable. -/
lemma mert_real : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |(∑ p ∈ pr 0 x, log p / (p:ℝ)) - log x| ≤ C := by
  obtain ⟨a, h⟩ := eventually_atTop.mp ((theta_estimate 2).and
    ((eventually_gt_atTop 1).and (tendsto_log_atTop.eventually (eventually_ge_atTop 1))))
  obtain ⟨ha, hl⟩ := (h a le_rfl).2
  have hn := mert_sum_nonneg a
  refine ⟨(∑ p ∈ pr 0 a, log p / (p:ℝ)) + log a + 3, by linarith, ?_⟩
  intro x hx
  rcases le_total a x with hax | hxa
  · have hs := sum_pr_split (fun p ↦ log p / (p:ℝ)) (by linarith : 0 ≤ a) hax
    obtain ⟨h1,h2⟩ := abs_le.mp (mert_tail ha hl hax (fun t ht ↦ (h t ht).1))
    rw [abs_le]
    constructor <;> linarith
  · have hm : (∑ p ∈ pr 0 x, log p / (p:ℝ)) ≤ ∑ p ∈ pr 0 a, log p / (p:ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        obtain ⟨hp, hp0, hpx⟩ := mem_pr.mp hp
        exact mem_pr.mpr ⟨hp, hp0, hpx.trans hxa⟩
      · intro p hp _
        exact div_nonneg (log_nonneg (Nat.one_le_cast.mpr (mem_pr.mp hp).1.one_le))
          (Nat.cast_nonneg _)
    have hx0 : 0 < x := by linarith
    rw [abs_le]
    constructor <;> linarith [mert_sum_nonneg x, log_le_log hx0 hxa, log_nonneg hx]

end PrEst

theorem mert : Mert := by
  obtain ⟨C, hC, h⟩ := PrEst.mert_real
  exact ⟨C, hC, fun v hv ↦ by simpa only [log_exp] using h (exp v) (one_le_exp hv)⟩

end E970
