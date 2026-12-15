import Submission.Base
import Submission.RSmallDef

/-!
# Scales and errors for rational columns of small height

The inner estimate will be used with saving exponent `C * 1000`.
At the allowed heights this makes the total error from both signs of
cofactor at most `3 * R`. We will measure the column sum after multiplying
by `log z`, so this error and the zero cofactor will then be negligible.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol.Small
open Real Finset Filter

variable {C z V : ℕ} {R y : ℝ} {U : ℤ}

/-- Transfer any fixed lower cutoff on `z` to one on `R`. At the same
threshold we can also absorb terms of size `R * log z` into `R * y`. -/
lemma eventually_sizes (C Z : ℕ) : ∀ᶠ R : ℝ in atTop,
    ∀ (y : ℝ) (z : ℕ) (U : ℤ) (V : ℕ), Params C R y z U V →
      Z ≤ z ∧ log z ≤ 0.001 * y := by
  have ev : ∀ᶠ y : ℝ in atTop, 2 * (Z:ℝ) ≤ log y ∧ log y ≤ 0.001 * y := by
    filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (2 * (Z:ℝ))),
      isLittleO_log_id_atTop.bound (show (0:ℝ) < 0.001 by norm_num),
      eventually_ge_atTop 1] with y hZ h hy
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hy),
      abs_of_nonneg (zero_le_one.trans hy)] at h
    exact ⟨hZ, h⟩
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ev
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop Y),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with R hR h1
  intro y z U V p
  have hL : log R ≤ (log R)^50 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 50)
  obtain ⟨hZ, hy⟩ := hY y (hR.trans (hL.trans p.hlo))
  constructor
  · apply (Nat.cast_le (α := ℝ)).mp
    linarith only [hZ, p.hzlo, log_le_self (Nat.cast_nonneg z), Nat.cast_nonneg (α := ℝ) Z]
  · linarith only [p.hzhi, log_pos p.hy, hy]

/-- The parameter window suffices for both the modulus cutoff and the
upper cutoff on `z` in the inner estimate. -/
lemma scales (p : Params C R y z U V) (hV : (V:ℝ) ≤ y^100) :
    (z:ℝ) ≤ y ∧ V ≤ z^2000 := by
  have hz : 0 < (z:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) p.hz)
  have hy := zero_lt_one.trans p.hy
  constructor
  · apply (log_le_log_iff hz hy).mp
    linarith only [p.hzhi, log_pos p.hy]
  · have hv : 0 < (V:ℝ) := Nat.cast_pos.mpr p.hv
    have h := log_le_log hv hV
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow, ← log_le_log_iff hv (pow_pos hz _), log_pow]
    rw [log_pow] at h
    norm_num at h ⊢
    linarith only [p.hzlo, h, log_pos p.hy]

lemma coprime_diff (hc : V.Coprime U.natAbs) (a : ℤ) :
    V.Coprime ((V:ℤ)*a - U).natAbs := by
  have h : IsCoprime (V:ℤ) U := by
    rwa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, sub_eq_add_neg]
    using h.neg_right.mul_add_left_right a

/-- Splitting the interval at zero and reflecting the negative part
preserves its length. -/
lemma signed_lengths (R : ℝ) (U : ℤ) (V : ℕ) (hy : 0 ≤ y) :
    loP R U ≤ hiP R y U V ∧ loN R y U V ≤ hiN R U ∧
    (hiP R y U V - loP R U) + (hiN R U - loN R y U V) = (V:ℝ)*y := by
  have h : 0 ≤ (V:ℝ)*y := by positivity
  unfold loP hiP loN hiN
  rw [neg_div]
  refine ⟨max_le_max le_rfl (by linarith), max_le_max le_rfl (by linarith), ?_⟩
  have he (t : ℝ) : max 0 t - max 0 (-t) = t := by
    rw [max_comm 0 t, max_comm 0 (-t), max_zero_sub_max_neg_zero_eq_self]
  have hb := he ((V:ℝ)*y - (U:ℝ)/R)
  rw [neg_sub] at hb
  linarith only [hb, he ((U:ℝ)/R)]

/-- The sum of *upper endpoints*, rather than of lengths, controls the
number of times the pointwise error in `SmallInner` must be paid. -/
lemma summed_error (hR : 1 < R) (p : Params C R y z U V)
    (hV : (V:ℝ) ≤ y^100) (hU : |(U:ℝ)| ≤ R*y^1000) :
    (hiP R y U V + hiN R U) * (R / (log R)^(C*1000)) ≤ 3*R := by
  have hR0 := zero_lt_one.trans hR
  have hy := zero_lt_one.trans p.hy
  have hL := log_pos hR
  have hu : |(U:ℝ) / R| ≤ y^1000 := by
    rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0, mul_comm]
    exact hU
  obtain ⟨hul, hur⟩ := abs_le.mp hu
  have hv : (V:ℝ) * y ≤ y^1000 := calc
    _ ≤ y^100 * y := mul_le_mul_of_nonneg_right hV hy.le
    _ = y^101 := (pow_succ y 100).symm
    _ ≤ _ := pow_le_pow_right₀ p.hy.le (by decide)
  have hb : hiP R y U V + hiN R U ≤ 3 * (log R)^(C*1000) := calc
    _ ≤ 2*y^1000 + y^1000 := add_le_add
      (max_le (by positivity) (by linarith only [hv, hul])) (max_le (by positivity) hur)
    _ = 3 * y^1000 := by ring
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le p.hhi _) (by norm_num)
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ R / (log R)^(C*1000))).trans
  exact le_of_eq (by field_simp)

/-- The extra term in switching (cofactor zero) costs only `O(R)`.
On this block one may simply use `r ≤ R²`. -/
lemma block_sum (hR : 2 ≤ R) (hb : ((block R).card:ℝ) * log R ≤ 1.01*R) :
    ∑ r ∈ block R, log r ≤ 3*R := by
  have hR0 : 0 < R := by linarith
  calc
    _ ≤ ∑ _r ∈ block R, 2 * log R := by
      refine sum_le_sum fun r hr ↦ ?_
      obtain ⟨_, h₁, h₂⟩ := mem_pr.mp hr
      have h := log_le_log (hR0.trans h₁) (h₂.trans (show 2*R ≤ R^2 by nlinarith))
      simpa only [log_pow, Nat.cast_ofNat] using h
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; linarith only [hb, hR0]

end E970.RatCol.Small
