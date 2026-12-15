import Submission.Base
import Submission.RLargeDef
import Submission.Cov
import Submission.RLVarPair

/-!
# Variance of the extended test at large heights

For moduli up to `y³`, the joint period is at most `y⁶`. Thus `Uniform`
applies to every pair, and the sum of the errors from replacing the frequencies
by a constant is small. To bound the main terms we use the covariance estimate
with independent arguments for the interval length `1.05*y` and cutoff `y³`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

namespace VarAux

/-- Expand the square and bring the sum over `r` inside *before* taking
absolute values, to preserve cancellation between the translates. -/
private lemma second_moment {I S : Finset ℕ} (f : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    {W : ℝ} (hw : ∀ m ∈ S, |w m| ≤ W) :
    ∑ r ∈ I, (∑ m ∈ S, w m * f r m)^2 ≤
      W^2 * ∑ m ∈ S, ∑ n ∈ S, |∑ r ∈ I, f r m * f r n| := by
  calc
    _ = ∑ m ∈ S, ∑ n ∈ S, (w m * w n) * ∑ r ∈ I, f r m * f r n := by
      simp_rw [sq, sum_mul_sum, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun n _ ↦ sum_congr rfl fun r _ ↦ mul_mul_mul_comm _ _ _ _
    _ ≤ _ := by
      conv_rhs => simp only [mul_sum]
      refine sum_le_sum fun m hm ↦ sum_le_sum fun n hn ↦ le_of_abs_le ?_
      rw [abs_mul, abs_mul, sq]
      have hW : 0 ≤ W := (abs_nonneg _).trans (hw m hm)
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw m hm) (hw n hn) (abs_nonneg _) hW)
        (abs_nonneg _)

private lemma lcm_mem {y : ℝ} {m n : ℕ} (hm : m ∈ seg (y^3)) (hn : n ∈ seg (y^3)) :
    Nat.lcm m n ∈ seg (y^6) := by
  obtain ⟨hm0, hmy⟩ := mem_seg.mp hm
  obtain ⟨hn0, hny⟩ := mem_seg.mp hn
  refine mem_seg.mpr ⟨Nat.lcm_pos hm0 hn0, ?_⟩
  calc
    _ ≤ ((m*n:ℕ):ℝ) := Nat.cast_le.mpr (Nat.lcm_le_mul hm0 hn0)
    _ ≤ y^3 * y^3 := by
      rw [Nat.cast_mul]
      exact mul_le_mul hmy hny (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hmy)
    _ = _ := by ring

/-- There are at most `y⁶` pairs, each with at most `y⁶` residue errors. -/
private lemma sum_error {R y : ℝ} (hR : 0 ≤ R) (hy : 1 ≤ y) :
    ∑ _m ∈ seg (y^3), ∑ _n ∈ seg (y^3), y^6 * (R/y^30) ≤ R := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hc := MassAux.card_seg_le (show 0 ≤ y^3 by positivity)
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ y^3 * (y^3 * (y^6 * (R/y^30))) := by gcongr
    _ = R * y^12 / y^30 := by ring
    _ ≤ R := (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) hR)

private lemma sum_pair_bound (hm : Matching) {R x y : ℝ} (hR : 2 ≤ R)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (U η : ℤ) {V : ℕ} (hV : 0 < V)
    (hu : ∀ d ∈ seg (y^6), ∀ j k : ℕ, j < d → k < d →
      |freq R U η V d j - freq R U η V d k| ≤ R/y^30) :
    ∑ m ∈ seg (y^3), ∑ n ∈ seg (y^3),
      |∑ r ∈ initial R, fluct x U η V r m * fluct x U η V r n| ≤
    R * (x * (1 + log (y^3))^3) + R := by
  have hR0 : 0 ≤ R := by linarith
  calc
    _ ≤ ∑ m ∈ seg (y^3), ∑ n ∈ seg (y^3), (R * |cov x m n| + y^6 * (R/y^30)) := by
      refine sum_le_sum fun m hm' ↦ sum_le_sum fun n hn ↦ ?_
      have hd := lcm_mem hm' hn
      refine (pair_bound hm hR x U η hV (mem_seg.mp hm').1 (mem_seg.mp hn).1 (hu _ hd)).trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mem_seg.mp hd).2 (by positivity))
    _ = R * (∑ m ∈ seg (y^3), ∑ n ∈ seg (y^3), |cov x m n|) +
        ∑ _m ∈ seg (y^3), ∑ _n ∈ seg (y^3), y^6 * (R/y^30) := by
      simp_rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (CovAux.sum_cov_le_log hx (one_le_pow₀ hy)) hR0)
      (sum_error hR0 hy)

/-- Charge three powers of `y^0.17` for the logarithms and one for all
constants and the additive error. With the weights this costs `y^0.70`. -/
private lemma absorb : ∀ᶠ y : ℝ in atTop,
    (y^(0.01:ℝ))^2 * (1.05*y * (1 + log (y^3))^3 + 1) ≤ y^(1.7:ℝ) := by
  have he : (0:ℝ) < 0.17 := by norm_num
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop he).bound (show (0:ℝ) < 1/6 by norm_num),
    (tendsto_rpow_atTop he).eventually_ge_atTop 3] with y hy hl ht
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  let t := y^(0.17:ℝ)
  change 3 ≤ t at ht
  have hlog : 1 + log (y^3) ≤ t := by
    rw [Real.norm_of_nonneg (log_nonneg hy), Real.norm_of_nonneg (rpow_nonneg hy0.le _)] at hl
    change log y ≤ 1/6 * t at hl
    rw [log_pow, Nat.cast_ofNat]
    linarith
  have hlog0 : 0 ≤ 1 + log (y^3) := add_nonneg zero_le_one (log_nonneg (one_le_pow₀ hy))
  have ht1 : 1 ≤ t := by linarith
  have hyt : 1 ≤ y * t^3 := one_le_mul_of_one_le_of_one_le hy (one_le_pow₀ ht1)
  calc
    _ ≤ (y^(0.01:ℝ))^2 * (y * t^4) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc
        _ ≤ 1.05*y * t^3 + 1 := by gcongr
        _ ≤ 3 * (y * t^3) := by linarith
        _ ≤ t * (y * t^3) := mul_le_mul_of_nonneg_right ht (zero_le_one.trans hyt)
        _ = y * t^4 := by ring
    _ = _ := by
      dsimp [t]
      rw [← rpow_mul_natCast hy0.le, ← rpow_mul_natCast hy0.le,
        show (1.7:ℝ) = 0.01 * (↑(2:ℕ) : ℝ) + (1 + 0.17 * (↑(4:ℕ) : ℝ)) by norm_num,
        rpow_add hy0, rpow_add hy0, rpow_one]

end VarAux

open VarAux

/-- Uniform residue frequencies imply the variance bound for every admissible
choice of weights, including the Selberg weights used for detection. -/
theorem variance (hm : Matching) (hu : Uniform) : Variance := by
  intro C
  obtain ⟨Y, hY⟩ := eventually_atTop.1 absorb
  have ht : Tendsto (fun R : ℝ ↦ (log R)^50) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 50 ≠ 0)).comp tendsto_log_atTop
  filter_upwards [hu C, eventually_ge_atTop (2:ℝ), ht.eventually_ge_atTop Y] with R hf hR hlo
  intro y z a U V h hlarge w hw
  have hx : 0 ≤ 1.05*y := mul_nonneg (by norm_num) (zero_le_one.trans h.hy.le)
  have hp := sum_pair_bound hm hR hx h.hy.le U (V*a-U) h.hv (hf y z a U V h hlarge)
  refine (second_moment (I := initial R) (fluct (1.05*y) U (V*a-U) V) w hw).trans ?_
  calc
    _ ≤ (y^(0.01:ℝ))^2 * (R * (1.05*y * (1 + log (y^3))^3) + R) :=
      mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = R * ((y^(0.01:ℝ))^2 * (1.05*y * (1 + log (y^3))^3 + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hY y (hlo.trans h.hlo)) (by linarith)

end E970.RatCol
