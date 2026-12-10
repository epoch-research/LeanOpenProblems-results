import Mathlib

/-! Scaling the heights of a finite point-line incidence diagram. -/

namespace E97D

/-- A finite list of real abscissae with no repeats admits a common positive
scale making the prescribed ordinates uniformly small relative to squared gaps. -/
theorem small_anchor_scale {I : Type*} [Finite I] (x t : I → ℝ)
    (hx : Function.Injective x) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ i j : I, i ≠ j →
      |(c / (2 * (1 + c))) * t i - (c / (2 * (1 + c))) * t j| <
        (x i - x j) ^ 2 / 2 := by
  classical
  let _ := Fintype.ofFinite I
  let w : I → I → ℝ := fun i j ↦ |t i - t j| / (x i - x j) ^ 2
  let W : ℝ := ∑ i, ∑ j, w i j
  have hw (i j : I) : 0 ≤ w i j := by dsimp [w]; positivity
  have hW : 0 ≤ W := by exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hw i j
  have hle (i j : I) : w i j ≤ W :=
    (Finset.single_le_sum (fun s (_ : s ∈ Finset.univ) ↦ hw i s) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (fun s (_ : s ∈ Finset.univ) ↦ Finset.sum_nonneg fun v _ ↦ hw s v) (Finset.mem_univ i))
  let c := 1 / (W + 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc_lt : c < 1 := by
    change 1 / (W + 2) < _
    rw [div_lt_iff₀ (by positivity : 0 < W + 2)]
    linarith
  have hcW : c * W < 1 := by
    change (1 / (W + 2)) * W < _
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < W + 2)]
    linarith
  have ha : 0 < c / (2 * (1 + c)) := by positivity
  have haW : c / (2 * (1 + c)) * W < 1 / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨c, hc, hc_lt, ?_⟩
  intro i j hij
  have hsq : 0 < (x i - x j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hx.ne hij))
  have he : |t i - t j| ≤ W * (x i - x j) ^ 2 :=
    (div_le_iff₀ hsq).mp (hle i j)
  rw [← mul_sub, abs_mul, abs_of_pos ha]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left he ha.le
    _ = (c / (2 * (1 + c)) * W) * (x i - x j) ^ 2 := by ring
    _ < (1 / 2) * (x i - x j) ^ 2 := mul_lt_mul_of_pos_right haW hsq
    _ = _ := by ring

/-- From a self-polar edge seed, produces the abscissa and scaled height
conditions required by the rowwise perturbation. -/
theorem anchor_parameters {I : Type*} [Finite I] (X g : I → ℝ)
    (hx : Function.Injective X) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∃ U V : I → ℝ,
      (∀ i j : I, i ≠ j → |U i - U j| < (X i - X j)^2 / 2) ∧
      ∀ i j : I, g i + g j = -(X i * X j) →
        U j - V i = c / (2 * (1 + c)) * (X j - X i)^2 := by
  let t : I → ℝ := fun i ↦ (X i)^2 + 2 * g i
  obtain ⟨c, hc, hc1, h⟩ := small_anchor_scale X t hx
  let U : I → ℝ := fun i ↦ c / (2 * (1 + c)) * t i
  refine ⟨c, hc, hc1, U, fun i ↦ -U i, h, ?_⟩
  intro i j hij
  dsimp [U, t]
  rw [sub_neg_eq_add, ← mul_add]
  congr 1
  nlinarith only [hij]

end E97D
