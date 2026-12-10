import Submission.BidWeightExtras

/-! # Dyadic limits of scaled bidiagonal weights -/

namespace Erdos1

open Filter
open scoped Matrix Topology BigOperators

private theorem dyadic_step_tendsto_zero :
    Tendsto (fun k : ℕ => 1 / (2 : ℚ) ^ k) atTop (𝓝 0) := by
  simpa only [div_pow, one_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℚ) / 2) (by norm_num) (by norm_num))

/-- After normalization, only the last (degree `d`) bidiagonal weight contributes. -/
theorem bidLimit {d : ℕ} (s : Fin d → ℤ) (R : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hR : ∀ j, R (Fin.last d) j = 1) (q : ℕ → ℤ) (r : ℚ)
    (hq : Tendsto (fun k => (q k : ℚ) / (2 : ℚ) ^ k) atTop (𝓝 r)) (i : Fin (d+1)) :
    Tendsto (fun k => (((bidWt (fun j => q k * s j) ᵥ* R) i : ℤ) : ℚ) / (2 : ℚ) ^ (k*d))
      atTop (𝓝 (r ^ d * (bidWt s (Fin.last d) : ℚ))) := by
  let C (j : Fin (d+1)) : ℚ := (bidWt s j : ℚ) * (R j i : ℚ)
  let P (x y : ℚ) := ∑ j : Fin (d+1), x ^ j.val * y ^ (d - j.val) * C j
  have hP : Tendsto (fun k => P ((q k : ℚ) / 2 ^ k) (1 / 2 ^ k)) atTop (𝓝 (P r 0)) :=
    tendsto_finsetSum Finset.univ fun j _ =>
      ((hq.pow j.val).mul (dyadic_step_tendsto_zero.pow (d - j.val))).mul_const (C j)
  have hlast : P r 0 = r ^ d * (bidWt s (Fin.last d) : ℚ) := by
    have hz (j : Fin d) : (0 : ℚ) ^ (d - j.val) = 0 := zero_pow (Nat.sub_pos_of_lt j.isLt).ne'
    simp [P, Fin.sum_univ_castSucc, hz, C, hR]
  rw [← hlast]
  refine hP.congr fun k => ?_
  simp only [P, C, Matrix.vecMul_apply_eq_sum, bidWt_scale, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Finset.sum_div, pow_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_of_le j.is_le,
    div_mul_eq_mul_div, mul_assoc]

/-- Rounding down to the grid of mesh `2⁻ᵏ` gives a dyadic approximation from below. -/
theorem exists_dyadic_round (r : ℚ) :
    ∃ q : ℕ → ℤ, Tendsto (fun k => (q k : ℚ) / (2 : ℚ) ^ k) atTop (𝓝 r) := by
  refine ⟨fun k => ⌊r * (2 : ℚ) ^ k⌋, ?_⟩
  have hlow : Tendsto (fun k : ℕ => r - 1 / (2 : ℚ) ^ k) atTop (𝓝 r) := by
    simpa only [sub_zero] using dyadic_step_tendsto_zero.const_sub r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro k
    have hpos : 0 < (2 : ℚ) ^ k := by positivity
    apply (le_div_iff₀ hpos).2
    simpa only [sub_mul, div_mul_cancel₀ _ hpos.ne'] using
      (Int.sub_one_lt_floor (r * (2 : ℚ) ^ k)).le
  · intro k
    exact (div_le_iff₀ (by positivity)).2 (Int.floor_le _)

end Erdos1
