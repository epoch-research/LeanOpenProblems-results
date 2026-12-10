import Submission.InvParam

/-!
# Growth estimates for the inverse parameters

Taking a natural ceiling does not change the asymptotic equivalent of a growing
power. We compare these powers before converting the little-o estimates back to
inequalities in `ℕ`; in particular no natural division or truncation is needed.
-/

namespace Inv713

open Asymptotics Filter
open scoped Topology

private abbrev HasExponent (f : ℕ → ℝ) (a : ℝ) : Prop :=
  f ~[atTop] (fun n : ℕ ↦ (n : ℝ) ^ a)

private theorem ceil_exp {a : ℝ} (ha : 0 < a) :
    HasExponent (fun n ↦ (⌈(n : ℝ) ^ a⌉₊ : ℝ)) a :=
  (isEquivalent_nat_ceil (R := ℝ)).comp_tendsto
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)

private theorem L_exp : HasExponent (fun n ↦ (invL n : ℝ)) (1 / 16) := ceil_exp (by norm_num)
private theorem K_exp : HasExponent (fun n ↦ (invK n : ℝ)) (3 / 1000) := ceil_exp (by norm_num)
private theorem D_exp : HasExponent (fun n ↦ (invD n : ℝ)) (505 / 1000) := ceil_exp (by norm_num)
private theorem S_exp : HasExponent (fun n ↦ (invS n : ℝ)) (499 / 1000) := ceil_exp (by norm_num)
private theorem B_exp : HasExponent (fun n ↦ (invB n : ℝ)) (1 / 50) := ceil_exp (by norm_num)

private theorem one_exp : HasExponent (fun _ ↦ 1) 0 := by
  simp only [HasExponent, Real.rpow_zero, IsEquivalent.refl]

private theorem sqrt_exp : HasExponent (fun n ↦ Real.sqrt n) (1 / 2) := by
  simp only [HasExponent, Real.sqrt_eq_rpow, IsEquivalent.refl]

private theorem mul_exp {f g : ℕ → ℝ} {a b : ℝ} (hf : HasExponent f a) (hg : HasExponent g b) :
    HasExponent (fun n ↦ f n * g n) (a + b) := by
  refine (hf.mul hg).congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (Real.rpow_add (Nat.cast_pos.mpr hn) a b).symm

private theorem pow_exp {f : ℕ → ℝ} {a : ℝ} (hf : HasExponent f a) (k : ℕ) :
    HasExponent (fun n ↦ f n ^ k) (a * k) :=
  (hf.pow k).congr_right (.of_forall fun n ↦ (Real.rpow_mul_natCast (Nat.cast_nonneg n) a k).symm)

/-- A strict gap in the exponents absorbs arbitrary fixed constants. -/
private theorem smaller {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasExponent f a) (hg : HasExponent g b) (hab : a < b) : f =o[atTop] g := by
  refine (hf.trans_isLittleO ?_).trans_isEquivalent hg.symm
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun hz ↦ ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) b).ne' hz).elim
  · refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun n ↦ ?_
    change (n : ℝ) ^ (-(b - a)) = (n : ℝ) ^ a / (n : ℝ) ^ b
    rw [neg_sub, Real.rpow_sub' (Nat.cast_nonneg _) (sub_ne_zero.mpr hab.ne)]

private theorem eventually_nat_mul_le (N : ℕ) {f g : ℕ → ℕ}
    (h : (fun n ↦ (f n : ℝ)) =o[atTop] (fun n ↦ (g n : ℝ))) :
    ∀ᶠ n in atTop, N * f n ≤ g n := by
  filter_upwards [(h.const_mul_left (N : ℝ)).eventuallyLE] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  exact_mod_cast hn

/-- The four division-free inequalities for the fresh-root thresholds, in field order. -/
theorem inv_thresholds (N : ℕ) : ∀ᶠ n in atTop,
    N ≤ invL n ∧ N * (invK n + 1) ≤ invS n ∧ N * invL n ≤ invS n ∧
      N * (invS n + invK n * invD n) ≤ invB n * invS n := by
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
  · simpa only [mul_one] using eventually_nat_mul_le N (f := fun _ ↦ 1) (g := invL)
      (by simpa only [Nat.cast_one] using smaller one_exp L_exp (by norm_num))
  · apply eventually_nat_mul_le N (f := fun n ↦ invK n + 1)
    simp only [Nat.cast_add, Nat.cast_one]
    exact (smaller K_exp S_exp (by norm_num)).add (smaller one_exp S_exp (by norm_num))
  · exact eventually_nat_mul_le N (smaller L_exp S_exp (by norm_num))
  · apply eventually_nat_mul_le N (f := fun n ↦ invS n + invK n * invD n)
      (g := fun n ↦ invB n * invS n)
    simp only [Nat.cast_add, Nat.cast_mul]
    have hBS := mul_exp B_exp S_exp
    exact (smaller S_exp hBS (by norm_num)).add (smaller (mul_exp K_exp D_exp) hBS (by norm_num))

/-- `4 * (3/1000) + 1/50 < 1/2`. All powers in the numerator are taken after casting. -/
theorem inv_pow_K4B :
    Tendsto (fun n : ℕ ↦ (invK n : ℝ) ^ 4 * (invB n : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
  (smaller (mul_exp (pow_exp K_exp 4) B_exp) sqrt_exp (by norm_num)).tendsto_div_nhds_zero

/-- `2 * (3/1000) < 1/16`. -/
theorem inv_pow_K2L :
    Tendsto (fun n : ℕ ↦ (invK n : ℝ) ^ 2 / (invL n : ℝ)) atTop (𝓝 0) :=
  (smaller (pow_exp K_exp 2) L_exp (by norm_num)).tendsto_div_nhds_zero

/-- `499/1000 < 1/2`. -/
theorem inv_pow_S :
    Tendsto (fun n : ℕ ↦ (invS n : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
  (smaller S_exp sqrt_exp (by norm_num)).tendsto_div_nhds_zero

theorem inv_one_div_sqrt : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
  (smaller one_exp sqrt_exp (by norm_num)).tendsto_div_nhds_zero

/-- The normalizing scale in square-root form, including `n = 0`. -/
theorem invP_eq (n : ℕ) : invP n = (n : ℝ) * Real.sqrt n := by
  rw [invP, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg n) zero_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem invP_sq (n : ℕ) : (invP n) ^ 2 = (n : ℝ) ^ 3 := by
  rw [invP_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem invP_mul_sqrt (n : ℕ) : invP n * Real.sqrt n = (n : ℝ) ^ 2 := by
  rw [invP_eq, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n), pow_two]

end Inv713
