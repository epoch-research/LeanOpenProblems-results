import Submission.Base
import Submission.RLargeDef
import Submission.Mass

/-!
# Uniformity for the extended congruences

Compare the two complete-period approximations furnished by `Flat`.  For a
large denominator we use the divisor estimate to make `UnitDiff` small
pointwise. Otherwise the numerator must be large and the translation from
one residue to the other is small enough for `ShiftFlat`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

namespace FinalUniform

/-- A single polylogarithmic estimate will control the modulus, the range
needed by `ShiftFlat`, and the final square-root errors. -/
private lemma polylog_small (C : ℕ) : ∀ᶠ R : ℝ in atTop,
    ((log R)^C)^200 ≤ R^(0.03:ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop ((C*200:ℕ):ℝ) (show (0:ℝ) < 0.03 by norm_num)).bound
      zero_lt_one] with R hR hl
  rw [← pow_mul]
  simpa only [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (log_nonneg hR.le) _),
    Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hR.le) _), one_mul] using hl

private def avgReads (R : ℝ) (U η : ℤ) (V d j : ℕ) : ℝ :=
  ∑ r ∈ initial R, periodSum η V d (shift U r - (V:ℤ)*j) / (V*d:ℕ)

/-- Numerical form of the saving from dividing by the period `M`.
Here `t` is the divisor count, whose square costs only `M^0.2`. -/
private lemma divisor_error {y M d t : ℝ} (hy : 10 ≤ y) (hd : 0 ≤ d)
    (hdy : d ≤ y^6) (hM : y^100 ≤ M) (ht0 : 0 ≤ t) (ht : t ≤ M^(0.1:ℝ)) :
    4 * d * t^2 * y^40 ≤ M := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 := zero_lt_one.trans_le hy1
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hpow : 4 * d * y^40 ≤ M^(0.8:ℝ) := by
    calc
      _ ≤ y * y^6 * y^40 := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith : 4 ≤ y) hdy hd hy0.le) (by positivity)
      _ = y^47 := by ring
      _ ≤ y^80 := pow_le_pow_right₀ hy1 (by decide)
      _ = (y^100)^(0.8:ℝ) := by
        rw [← rpow_natCast_mul hy0.le, ← rpow_natCast y 80]
        congr 1
        norm_num
      _ ≤ _ := rpow_le_rpow (by positivity) hM (by norm_num)
  calc
    _ = 4 * d * y^40 * t^2 := by ring
    _ ≤ M^(0.8:ℝ) * (M^(0.1:ℝ))^2 :=
      mul_le_mul hpow (pow_le_pow_left₀ ht0 ht _) (sq_nonneg t) (by positivity)
    _ = M := by
      rw [← rpow_mul_natCast hM0.le, ← rpow_add hM0,
        show (0.8:ℝ) + 0.1 * (↑(2:ℕ):ℝ) = 1 by norm_num, rpow_one]

private lemma large_denominator (hu : UnitDiff) {R y : ℝ} {V d : ℕ}
    (hR : 0 < R) (hy : 10 ≤ y) (hv : 0 < V) (hd : 0 < d) (hdy : (d:ℝ) ≤ y^6)
    (hM : y^100 ≤ ((V*d:ℕ):ℝ))
    (ht : ((V*d).divisors.card:ℝ) ≤ ((V*d:ℕ):ℝ)^(0.1:ℝ))
    (U η : ℤ) (hc : V.Coprime η.natAbs) (j k : ℕ) :
    |avgReads R U η V d j - avgReads R U η V d k| ≤ 2 * (R/y^40) := by
  have hy0 : 0 < y := by linarith
  have hM0 : 0 < ((V*d:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hv hd)
  have he := divisor_error hy (Nat.cast_nonneg _) hdy hM (Nat.cast_nonneg _) ht
  have hcard : ((initial R).card:ℝ) ≤ 2 * R := by
    have hsub : initial R ⊆ seg (1.2*R) := sdiff_subset
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      ((MassAux.card_seg_le (by positivity)).trans (by linarith))
  unfold avgReads
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _r ∈ initial R, 1/y^40 := by
      refine sum_le_sum fun r _ ↦ ?_
      rw [← sub_div, abs_div, abs_of_pos hM0, div_le_div_iff₀ hM0 (by positivity), one_mul]
      exact (mul_le_mul_of_nonneg_right (hu η V d hv hd hc _ _) (by positivity)).trans he
    _ = ((initial R).card:ℝ) / y^40 := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcard (by positivity)

/-- A difference between the two starts is an allowed translation when
`V` is in the complementary range. -/
private lemma small_translation {y : ℝ} {V d j k : ℕ} (hy : 1 ≤ y) (hV : (V:ℝ) ≤ y^100)
    (hd : (d:ℝ) ≤ y^6) (hj : j < d) (hk : k < d) :
    |(((V:ℤ)*k - (V:ℤ)*j : ℤ):ℝ)| ≤ y^110 := by
  have h (i : ℕ) (hi : i < d) : (V:ℝ)*i ≤ y^110 := by
    calc
      _ ≤ y^100 * y^6 := mul_le_mul hV ((Nat.cast_le.mpr hi.le).trans hd)
        (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hy (by decide)
  push_cast
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (by positivity)).trans (h k hk),
    (sub_le_self _ (by positivity)).trans (h j hj)⟩

private lemma period_range (η : ℤ) (V d : ℕ) (hv : 0 < V) (hd : 0 < d) (s : ℤ) :
    0 ≤ periodSum η V d s / (V*d:ℕ) ∧ periodSum η V d s / (V*d:ℕ) ≤ 1 := by
  have hM : 0 < ((V*d:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hv hd)
  unfold periodSum
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hM, one_mul]
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))

/-- Both `Flat` errors are absorbed along with the period comparison. -/
private lemma total_error {R y a b c d : ℝ} (hR : 0 < R) (hy : 10 ≤ y)
    (hY : y^200 ≤ √R) (ha : |a-c| ≤ √R) (hb : |b-d| ≤ √R)
    (hcd : |c-d| ≤ 2 * (R/y^40)) : |a-b| ≤ R/y^30 := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 := zero_lt_one.trans_le hy1
  have hS : √R ≤ R/y^40 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hy1 (show 40 ≤ 200 by decide)).trans hY)
      (sqrt_nonneg R)).trans_eq (mul_self_sqrt hR.le)
  calc
    _ ≤ 4 * (R/y^40) := by
      rw [abs_le] at ha hb hcd ⊢
      constructor <;> linarith only [ha, hb, hcd, hS]
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = R * (4 * y^30) := by ring
        _ ≤ R * (y * y^30) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ y) (by positivity)) hR.le
        _ = R * y^31 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by decide)) hR.le

end FinalUniform

open FinalUniform

/-- The extended frequencies are insensitive to the chosen residue, either
by a pointwise estimate for long periods or by averaging the starts. -/
theorem uniform (hu : UnitDiff) (hf : Flat) (hs : ShiftFlat) : Uniform := by
  intro C
  obtain ⟨T, hT⟩ := eventually_atTop.mp (log_divs 0.1 (by norm_num))
  have ht : Tendsto (fun R : ℝ ↦ (log R)^50) atTop atTop :=
    (tendsto_pow_atTop (by decide : 50 ≠ 0)).comp tendsto_log_atTop
  filter_upwards [hf, hs, eventually_gt_atTop (1:ℝ), ht.eventually_ge_atTop (max 10 T),
    polylog_small C] with R hflat hshift hR hlog hp
  intro y z a U V h hlarge d hd j k hj hk
  obtain ⟨hd0, hdy⟩ := mem_seg.mp hd
  have hR0 := zero_lt_one.trans hR
  have hy0 := zero_lt_one.trans h.hy
  obtain ⟨hy, hTy⟩ := max_le_iff.mp (hlog.trans h.hlo)
  have hpow := (pow_le_pow_left₀ hy0.le h.hhi 200).trans hp
  have hY : y^200 ≤ √R := by
    rw [sqrt_eq_rpow]
    exact hpow.trans (rpow_le_rpow_of_exponent_le hR.le (by norm_num))
  have hM : ((V*d:ℕ):ℝ) ≤ R^(0.04:ℝ) := by
    rw [Nat.cast_mul]
    have hdR := hdy.trans ((pow_le_pow_right₀ h.hy.le (show 6 ≤ 200 by decide)).trans hpow)
    exact (mul_le_mul h.hV hdR (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← rpow_add hR0]; norm_num)
  refine total_error hR0 hy hY (hflat U _ V d j h.hv hd0 hM h.hU)
    (hflat U _ V d k h.hv hd0 hM h.hU) ?_
  by_cases hV : y^100 < (V:ℝ)
  · -- Here `M` itself is large enough for the divisor estimate.
    have hMy : y^100 ≤ ((V*d:ℕ):ℝ) :=
      hV.le.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right V hd0))
    have hTM : T ≤ ((V*d:ℕ):ℝ) := by
      have h1 : y ≤ y^100 := by
        simpa using pow_le_pow_right₀ h.hy.le (show 1 ≤ 100 by decide)
      exact hTy.trans (h1.trans hMy)
    have hdiv := hT _ hTM (V*d) (mem_seg.mpr ⟨Nat.mul_pos h.hv hd0, le_rfl⟩)
    have hc : IsCoprime (V:ℤ) U := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact h.hc
    refine large_denominator hu hR0 hy h.hv hd0 hdy hMy hdiv U _ ?_ j k
    simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, sub_eq_add_neg]
      using hc.neg_right.mul_add_left_right a
  · -- Translate the start for `k` into the one for `j`.
    let f := fun s : ℤ ↦ periodSum (V*a-U) V d (s - (V:ℤ)*k) / (V*d:ℕ)
    have hD := small_translation h.hy.le (not_lt.mp hV) hdy hj hk
    have hs' := hshift y hy hY U _ (hlarge.resolve_left hV) h.hU hD f
      (fun s ↦ period_range _ V d h.hv hd0 (s - (V:ℤ)*k))
    dsimp only [f] at hs'
    simp_rw [show ∀ s : ℤ, s + ((V:ℤ)*k - (V:ℤ)*j) - (V:ℤ)*k = s - (V:ℤ)*j by
      intro s; abel] at hs'
    apply hs'.trans
    have hdiv := div_le_div_of_nonneg_left hR0.le (by positivity : 0 < y^40)
      (pow_le_pow_right₀ h.hy.le (show 40 ≤ 100 by decide))
    exact hdiv.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

end E970.RatCol
