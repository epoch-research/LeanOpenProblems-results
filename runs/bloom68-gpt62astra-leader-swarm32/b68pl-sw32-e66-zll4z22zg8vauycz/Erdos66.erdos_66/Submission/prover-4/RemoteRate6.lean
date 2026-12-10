import Submission.RemoteReady6
import Submission.RollRate25

/-! # The canonical rate satisfies the remote square-intensity estimate -/

namespace Erdos66.Roll.RemoteMass
open Erdos66.ArchWeights

lemma canonical_rateBound (M : Model) : RateBound M M.rate := by
  refine ⟨M.rate_nonneg, fun K => ?_⟩
  let z := K.hi * M.U K.t
  have hm : M.rate K ≤ (M.den K.t:ℝ)*weight z := M.rate_le_den_weight K
  have hn : (0:ℝ) ≤ z := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log (z+1:ℝ) := Real.log_nonneg (by linarith)
  have hu := a_sq_upper z
  have hA : a z^2*(z:ℝ) ≤ 1 := by nlinarith only [hu,sq_nonneg (a z)]
  have he : (K.hi:ℝ) * (M.U K.t:ℝ)+1 = (z:ℝ)+1 := by dsimp [z]; push_cast; rfl
  rw [he]
  calc
    _ ≤ ((M.den K.t:ℝ)*weight z)^2*(z:ℝ) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (M.rate_nonneg K) hm 2) hn
    _ = ((M.den K.t:ℝ)^2*Real.log (z+1:ℝ))*(a z^2*(z:ℝ)) := by rw [weight,mul_pow,mul_pow,Real.sq_sqrt hL]; ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hA (mul_nonneg (sq_nonneg (M.den K.t:ℝ)) hL)

end Erdos66.Roll.RemoteMass
