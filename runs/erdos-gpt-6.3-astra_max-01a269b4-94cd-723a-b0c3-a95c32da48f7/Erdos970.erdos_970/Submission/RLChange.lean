import Submission.RLargeDef
import Submission.Col
import Submission.RLChangeInterval

/-!
# Translation invariance of the large-height shift distribution

Use the transported intervals from `RLChangeInterval` to compare the old
fibre of `z` in the trimmed block with the fibre of `z + D` in the full
block. The rounding cost is charged only once per distinct `z`. We can
use `√R` as a coarse bound for the scale of the shifts since `y^200 ≤ √R`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

namespace ChangeAux

/-- The number of rounding errors is small compared to the available budget. -/
private lemma image_bound {R ε : ℝ} {U : ℤ} (hR : 1 ≤ R) (he : 0 < ε)
    (hU : |(U:ℝ)| ≤ R^(1.03:ℝ)) :
    (((middle R ε).image (shift U)).card:ℝ) ≤ 5 * √R := by
  have hR0 := zero_lt_one.trans_le hR
  let K : ℤ := ⌈√R⌉
  have hK : √R ≤ (K:ℝ) := Int.le_ceil _
  have hK0 : 0 ≤ K := by exact_mod_cast (Real.sqrt_nonneg _).trans hK
  have hsub : (middle R ε).image (shift U) ⊆ Icc (-K) K := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    have hrR := ((mem_initial hR0).mp (middle_subset hR0 he hr)).1
    have hr0 := hR0.trans hrR
    have hq : |(U:ℝ)/r| ≤ √R := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
      calc
        _ ≤ R^(1.03:ℝ) := hU
        _ ≤ R^((1:ℝ) + 1/2) := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
        _ = √R * R := by rw [Real.rpow_add hR0, Real.rpow_one, Real.sqrt_eq_rpow, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hrR.le (Real.sqrt_nonneg _)
    rw [shift_ceil U (Nat.cast_pos.mp hr0), mem_Icc]
    refine ⟨(Int.cast_le (R := ℝ)).mp ?_, Int.ceil_le.mpr ((abs_le.mp hq).2.trans hK)⟩
    rw [Int.cast_neg]
    exact ((neg_le_neg hK).trans (abs_le.mp hq).1).trans (Int.le_ceil _)
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
  push_cast
  have hk : (K:ℝ) < √R + 1 := Int.ceil_lt_add_one _
  linarith [Real.one_le_sqrt.mpr hR]

/-- Both summands on the matched fibres are constant with value `f (z+D)`. -/
private lemma fibre_sum {R ε : ℝ} {U D z : ℤ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hU : (U:ℝ) ≠ 0) (hk : |(D:ℝ)/U| * (2*R) ≤ ε) (hz : z ∈ (middle R ε).image (shift U))
    (f : ℤ → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    ∑ r ∈ middle R ε with shift U r = z, f (shift U r + D) ≤
      (1 + 3*ε) * (∑ r ∈ initial R with shift U r - D = z, f (shift U r)) + 3 := by
  have h₁ (r : ℕ) (hr : r ∈ (middle R ε).filter fun r ↦ shift U r = z) :
      f (shift U r + D) = f (z + D) := by rw [(mem_filter.mp hr).2]
  have h₂ (r : ℕ) (hr : r ∈ (initial R).filter fun r ↦ shift U r - D = z) :
      f (shift U r) = f (z + D) := by rw [sub_eq_iff_eq_add.mp (mem_filter.mp hr).2]
  rw [sum_congr rfl h₁, sum_congr rfl h₂, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_right (fibre_count hR he he' hU hk hz) (hf (z+D)).1
  linarith only [h, (hf (z+D)).2]

private lemma middle_sum {R ε : ℝ} {U D : ℤ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hU : (U:ℝ) ≠ 0) (hk : |(D:ℝ)/U| * (2*R) ≤ ε)
    (f : ℤ → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    ∑ r ∈ middle R ε, f (shift U r + D) ≤
      (1 + 3*ε) * (∑ r ∈ initial R, f (shift U r)) + (((middle R ε).image (shift U)).card:ℝ)*3 := by
  let Z := (middle R ε).image (shift U)
  have hm (r : ℕ) (hr : r ∈ middle R ε) : shift U r ∈ Z := mem_image_of_mem _ hr
  calc
    _ = ∑ z ∈ Z, ∑ r ∈ middle R ε with shift U r = z, f (shift U r + D) :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ z ∈ Z, ((1 + 3*ε) * (∑ r ∈ initial R with shift U r - D = z, f (shift U r)) + 3) :=
      sum_le_sum fun _ hz ↦ fibre_sum hR he he' hU hk hz f hf
    _ ≤ _ := by
      -- Extra fibres in the untrimmed block only contribute nonnegative terms.
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
      exact sum_fiberwise_le_sum_of_sum_fiber_nonneg (g := fun r ↦ shift U r - D)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ (hf _).1)

/-- Add back the endpoints. The length distortion, rounding and trimming
all cost `O(εR)` when `√R ≤ εR`. -/
private lemma one_sided {R ε : ℝ} {U D : ℤ} (hR : 1 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hbig : √R ≤ ε*R) (hU : (U:ℝ) ≠ 0) (hU' : |(U:ℝ)| ≤ R^(1.03:ℝ))
    (hk : |(D:ℝ)/U| * (2*R) ≤ ε) (f : ℤ → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    (∑ r ∈ initial R, f (shift U r + D)) - (∑ r ∈ initial R, f (shift U r)) ≤ 33*(ε*R) := by
  have hR0 := zero_lt_one.trans_le hR
  have hs : (∑ r ∈ initial R, f (shift U r)) ≤ 2*R := by
    refine (sum_le_card_nsmul _ _ 1 (fun _ _ ↦ (hf _).2)).trans ?_
    rw [nsmul_eq_mul, mul_one]
    linarith [initial_bound hR0]
  have hb : (∑ r ∈ initial R \ middle R ε, f (shift U r + D)) ≤ 10*(ε*R) + 2 := by
    refine (sum_le_card_nsmul _ _ 1 (fun _ _ ↦ (hf _).2)).trans ?_
    rw [nsmul_eq_mul, mul_one]
    exact trim_bound hR0 he
  rw [← sum_sdiff (middle_subset hR0 he)]
  linarith only [hb, middle_sum hR0 he he' hU hk f hf, mul_le_mul_of_nonneg_left hs he.le,
    image_bound hR he hU', Real.one_le_sqrt.mpr hR, hbig]

/-- The smallness of `D/U` after multiplying by the length scale `R`.
Combine powers by adding exponents rather than expanding them. -/
private lemma step_scale {R y : ℝ} {U D : ℤ} (hR : 0 < R) (hy : 10 ≤ y)
    (hU : R*y^1000 < |(U:ℝ)|) (hD : |(D:ℝ)| ≤ y^110) :
    |(D:ℝ)/U| * (2*R) ≤ 1/y^200 := by
  have hy1 : 1 ≤ y := by linarith only [hy]
  have hy0 := zero_lt_one.trans_le hy1
  have hx : 0 < |(U:ℝ)| := lt_trans (by positivity) hU
  rw [abs_div, div_mul_eq_mul_div, div_le_div_iff₀ hx (by positivity), one_mul]
  calc
    _ ≤ y^110*(2*R)*y^200 := by gcongr
    _ = R * (2 * (y^110*y^200)) := by ac_rfl
    _ ≤ R * (y * (y^110*y^200)) := by gcongr; linarith only [hy]
    _ ≤ R * y^1000 := by
      rw [← pow_add, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by norm_num)) hR.le
    _ ≤ _ := hU.le

private lemma scales {R y : ℝ} (hR : 0 < R) (hy : 10 ≤ y) (hyR : y^200 ≤ √R) :
    0 < 1/y^200 ∧ 1/y^200 ≤ 1/10 ∧ √R ≤ 1/y^200 * R ∧ 33*(1/y^200 * R) ≤ R/y^100 := by
  have hy1 : 1 ≤ y := by linarith only [hy]
  have hy0 := zero_lt_one.trans_le hy1
  have h100 : 100 ≤ y^100 := calc
    _ = (10:ℝ)^2 := by norm_num
    _ ≤ y^2 := pow_le_pow_left₀ (by norm_num) hy _
    _ ≤ _ := pow_le_pow_right₀ hy1 (by norm_num)
  have h200 : 10 ≤ y^200 :=
    (by norm_num : (10:ℝ) ≤ 100).trans (h100.trans (pow_le_pow_right₀ hy1 (by norm_num)))
  refine ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by norm_num) h200, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < y^200)]
    exact (mul_le_mul_of_nonneg_left hyR (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hR.le)
  · have h33 := (by norm_num : (33:ℝ) ≤ 100).trans h100
    refine (mul_le_mul_of_nonneg_right h33 (by positivity : 0 ≤ 1/y^200 * R)).trans_eq ?_
    rw [div_mul_eq_mul_div, one_mul, show y^200 = y^100 * y^100 from pow_add y 100 100,
      div_mul_eq_div_div, mul_div_cancel₀ _ (by positivity : y^100 ≠ 0)]

end ChangeAux
open ChangeAux

theorem shift_flat : ShiftFlat := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  intro y hy hyR U D hU hU' hD f hf
  have hR0 := zero_lt_one.trans_le hR
  have hy0 : 0 < y := by linarith only [hy]
  have hu : (U:ℝ) ≠ 0 := abs_pos.mp (lt_trans (by positivity) hU)
  obtain ⟨he, he', hbig, hbudget⟩ := scales hR0 hy hyR
  have h := one_sided hR he he' hbig hu hU' (step_scale hR0 hy hU hD)
  refine abs_le.mpr ⟨?_, (h f hf).trans hbudget⟩
  -- Apply the same upper bound to the complement for the reverse inequality.
  have hrev := (h (fun s ↦ 1 - f s) (fun s ↦ by constructor <;> linarith [hf s])).trans hbudget
  rw [sum_sub_distrib, sum_sub_distrib] at hrev
  linarith only [hrev]

end E970.RatCol
