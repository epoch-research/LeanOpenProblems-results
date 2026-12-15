import Submission.Header

/-! Union bounds for the exceptional events in a single block. -/
namespace Erdos66
open Finset Real Filter

lemma Law.union_bound {Ω ι : Type} (μ : Law Ω) {P : Ω → Prop} (s : Finset ι) (Q : ι → Ω → Prop)
    {C A : ℝ} (hs : (s.card : ℝ) ≤ C) (ha : 0 ≤ A)
    (hc : ∀ ω, P ω → ∃ i ∈ s, Q i ω) (hq : ∀ i ∈ s, μ.prob (Q i) ≤ A) :
    μ.prob P ≤ C * A := by
  refine (μ.prob_mono hc).trans ((μ.prob_union_le s Q).trans ?_)
  refine (sum_le_card_nsmul _ _ A hq).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs ha

namespace Book

variable {B : Book} {q : Params} {b : ℕ}

/-- Loose bounds for counting boundary coordinates in large union bounds. -/
lemma Window.low_size (h : B.Window q b b) : (B.C b : ℝ) ≤ exp b := by
  rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (B.C_pos b))]
  refine h.lowHi.trans ?_
  have hb := Nat.cast_nonneg (α := ℝ) b
  linarith only [hb, mul_le_mul_of_nonneg_right q.hb' hb]

lemma Window.period_size (h : B.Window q b b) : (B.P b : ℝ) ≤ exp b := by
  rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (B.P_pos b))]
  have := q.hα
  exact sub_nonneg.mp ((by positivity : (0:ℝ) ≤ 99/100 * q.α * b).trans h.topLo)

/-- The gap between the tail rate and the number of tests pays for the cubic bound. -/
lemma exp_error {C Z : ℝ} (hc : C < Z) :
    ∀ᶠ b : ℕ in atTop, exp (C*b) * exp (-(Z*b)) ≤ 1 / (b:ℝ)^3 := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop 3 (sub_pos.mpr hc)).comp_tendsto
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.bound zero_lt_one, eventually_gt_atTop (0 : ℕ)] with b h hb
  simp only [Function.comp_apply, norm_pow, Real.norm_natCast,
    Real.norm_of_nonneg (exp_pos _).le, one_mul] at h
  rw [← exp_add, show C*b + -(Z*b) = -((Z-C)*b) by ring, exp_neg, one_div]
  exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h

end Book
end Erdos66
