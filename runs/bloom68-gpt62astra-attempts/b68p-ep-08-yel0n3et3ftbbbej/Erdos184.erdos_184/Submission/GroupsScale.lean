import Submission.GroupsCount

/-!
# Uniform scale bounds for the 55-root count

For `s / 10 ≤ y ≤ s`, the two terms to pay are at most `2 s^55.976`
(rounding the group size up) and `s^54.8` (deficient ordered pairs).
Even after subtracting 54 for sampling without replacement, the effective
degree is at least `s^.99959`, so the budget is at least `s^55.97745 / 10`.
-/
namespace EG.Grouping
open Filter

/-- One absolute cutoff pays for the root count and for discarding the
exceptional high-degree vertices. -/
theorem scales : ∃ N : ℕ, ∀ s ≥ N, 55 ≤ s ∧ 40 ≤ (s : ℝ)^(3/100 : ℝ) ∧
    ∀ y : ℕ, y ≤ s → s ≤ 10*y → s^55 * groupSize s + y^2 * (badCut s)^55 ≤
      y * (degreeCut s + 1 - 55)^55 := by
  have grow : ∀ᶠ s : ℕ in atTop, 110 < (s : ℝ)^(1/100000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100000)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 55, grow] with s hs hg
  let t := (s : ℝ)
  have ht : 1 ≤ t := by dsimp only [t]; exact_mod_cast (show 1 ≤ s by omega)
  have hp : 0 < t := zero_lt_one.trans_le ht
  have absorb (a b C : ℝ) (hC : C ≤ 110) (hab : 1/100000 + a ≤ b) : C*t^a ≤ t^b := calc
    _ ≤ t^(1/100000 : ℝ)*t^a := mul_le_mul_of_nonneg_right (hC.trans hg.le) (Real.rpow_nonneg hp.le _)
    _ = _ := (Real.rpow_add hp ..).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht hab
  refine ⟨hs, ?_, ?_⟩
  · simpa only [Real.rpow_zero, mul_one] using absorb 0 (3/100) 40 (by norm_num) (by norm_num)
  intro y hy hsy
  let p : ℝ := 55 + 976/1000
  let e : ℝ := 99959/100000
  have h54 : 54 ≤ t^e := by
    simpa only [Real.rpow_zero, mul_one] using absorb 0 e 54 (by norm_num) (by norm_num [e])
  have hd : t^e + 54 ≤ (degreeCut s : ℝ) := calc
    _ ≤ 2*t^e := by linarith only [h54]
    _ ≤ t^(9996/10000 : ℝ) := absorb _ _ _ (by norm_num) (by norm_num [e])
    _ ≤ _ := Nat.le_ceil _
  let D := degreeCut s + 1 - 55
  have hclip : (degreeCut s : ℝ) ≤ (D : ℝ) + 54 := by
    exact_mod_cast (show degreeCut s ≤ D + 54 by dsimp only [D]; omega)
  have hD : t^e ≤ (D : ℝ) := by linarith only [hd, hclip]
  have hm : (groupSize s : ℝ) ≤ 2*t^(976/1000 : ℝ) :=
    Nat.ceil_le_two_mul ((by norm_num : (2 : ℝ)⁻¹ ≤ 1).trans (Real.one_le_rpow ht (by norm_num)))
  have ha : (badCut s : ℝ) ≤ t^(96/100 : ℝ) := Nat.floor_le (Real.rpow_nonneg hp.le _)
  have h₁ : t^55 * (groupSize s : ℝ) ≤ 2*t^p := calc
    _ ≤ t^55 * (2*t^(976/1000 : ℝ)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [show p = (55 : ℝ) + 976/1000 from rfl, Real.rpow_add hp, Real.rpow_ofNat]; ring
  have hyr : (y : ℝ) ≤ t := by dsimp only [t]; exact_mod_cast hy
  have h₂ : (y : ℝ)^2 * (badCut s : ℝ)^55 ≤ t^p := calc
    _ ≤ t^2 * (t^(96/100 : ℝ))^55 := by gcongr
    _ = t^(2 + (96/100 : ℝ)*(55 : ℕ)) := by
      rw [Real.rpow_add hp, Real.rpow_two, Real.rpow_mul_natCast hp.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by norm_num [p])
  have hsyr : t ≤ 10 * (y : ℝ) := by dsimp only [t]; exact_mod_cast hsy
  have budget : 10 * (t^55 * (groupSize s : ℝ) + (y : ℝ)^2 * (badCut s : ℝ)^55) ≤
      10 * ((y : ℝ) * (D : ℝ)^55) := calc
    _ ≤ 30*t^p := by linarith only [h₁,h₂]
    _ ≤ t^(1 + e*(55 : ℕ)) := absorb _ _ _ (by norm_num) (by norm_num [p,e])
    _ = t * (t^e)^55 := by rw [Real.rpow_add hp, Real.rpow_one, Real.rpow_mul_natCast hp.le]
    _ ≤ (10*(y : ℝ)) * (D : ℝ)^55 := mul_le_mul hsyr
      (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hD 55) (by positivity) (by positivity)
    _ = _ := mul_assoc ..
  have h := le_of_mul_le_mul_left budget (by norm_num : (0 : ℝ) < 10)
  dsimp only [t] at h
  exact_mod_cast h

end EG.Grouping
