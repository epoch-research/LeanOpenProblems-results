import Submission.Proof.CoreSampling

/-! No-cover variants of the pinned R124 bounds. Their proofs use precisely
R124's kernel dense cubic/fourth-power theorems, still with constant 256.
Uncovered isolates are not assigned to either shore. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open SimpleGraph Finset Fintype UnbalancedCycle
namespace SquareCore.CycleBounds
universe u
variable {V : Type u}
noncomputable section
open scoped Classical
theorem c6_bound [Fintype V] (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W)
    (hfree : ¬ Nonempty (Copy (cycleGraph 6) G)) :
    (G.edgeFinset.card : ℝ) ≤
      256 * (((U.card : ℝ) * (W.card : ℝ)) ^ (2 / 3 : ℝ) + U.card + W.card) := by
  by_cases hs : G.edgeFinset.card ≤ 256 * (U.card + W.card)
  · have hs' : (G.edgeFinset.card : ℝ) ≤ 256 * ((U.card : ℝ) + W.card) := by exact_mod_cast hs
    have hpos : 0 ≤ ((U.card : ℝ) * (W.card : ℝ)) ^ (2 / 3 : ℝ) := by positivity
    linarith
  · have hpow : (G.edgeFinset.card : ℝ) ^ 3 ≤
        (256 : ℝ) ^ 3 * (U.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
      exact_mod_cast c6free_dense_edges_cubic G U W hparts hfree (Nat.lt_of_not_ge hs)
    have hroot : (((U.card : ℝ) * (W.card : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 =
        ((U.card : ℝ) * (W.card : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (U.card : ℝ) * W.card) (2 / 3 : ℝ) 3]
      norm_num [Real.rpow_natCast]
    have he : (G.edgeFinset.card : ℝ) ≤
        256 * (((U.card : ℝ) * (W.card : ℝ)) ^ (2 / 3 : ℝ)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
      simpa only [mul_pow, hroot, mul_assoc] using hpow
    have hU : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    have hW : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    linarith

/-- Oriented C8 bound: the 3/4 exponent belongs to the root shore U. It is
valid for either orientation, with no relative shore-size assumption. -/
theorem c8_bound [Fintype V] (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W)
    (hfree : ¬ Nonempty (Copy (cycleGraph 8) G)) :
    (G.edgeFinset.card : ℝ) ≤
      256 * ((U.card : ℝ) ^ (3 / 4 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + U.card + W.card) := by
  by_cases hs : G.edgeFinset.card ≤ 256 * (U.card + W.card)
  · have hs' : (G.edgeFinset.card : ℝ) ≤ 256 * ((U.card : ℝ) + W.card) := by exact_mod_cast hs
    have hpos : 0 ≤ (U.card : ℝ) ^ (3 / 4 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) := by positivity
    linarith
  · have hpow : (G.edgeFinset.card : ℝ) ^ 4 ≤
        (256 : ℝ) ^ 4 * (U.card : ℝ) ^ 3 * (W.card : ℝ) ^ 2 := by
      exact_mod_cast c8free_dense_edges_fourth G U W hparts hfree (Nat.lt_of_not_ge hs)
    have hrootU : ((U.card : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (U.card : ℝ) ^ 3 := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (3 / 4 : ℝ) 4]
      norm_num [Real.rpow_natCast]
    have hrootW : ((W.card : ℝ) ^ (1 / 2 : ℝ)) ^ 4 = (W.card : ℝ) ^ 2 := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (1 / 2 : ℝ) 4]
      norm_num [Real.rpow_natCast]
    have he : (G.edgeFinset.card : ℝ) ≤
        256 * ((U.card : ℝ) ^ (3 / 4 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
      simpa only [mul_pow, hrootU, hrootW, mul_assoc] using hpow
    have hU : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    have hW : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    linarith


end
end SquareCore.CycleBounds
