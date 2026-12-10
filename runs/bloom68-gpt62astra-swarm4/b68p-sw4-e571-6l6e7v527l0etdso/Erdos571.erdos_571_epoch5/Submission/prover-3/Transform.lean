import Submission.HeavyEmbedding
import Submission.LightTransfer
import Submission.FramePort
import Submission.FrameComplete
import Submission.Realization

/-! # Closure of rational Turán exponents under the anchored subdivision -/
namespace Erdos571
open Fintype SimpleGraph Asymptotics Filter

/-- The old edges are replaced by paths of length `l+1`, and two new roots are
adjacent to the old nonroots of the respective old bipartition classes. -/
theorem upperTransform : UpperTransform := by
  intro R U E _ _ _ P hP ha hab hupper l t ht
  let J := P.power (Fin t)
  let H := (P.subdiv l).power (Fin t)
  let x := 1 - (card U : ℝ) / card E
  have hb : 0 < card E := ha.trans_le hab
  have hb' : 0 < (card E : ℝ) := by exact_mod_cast hb
  have hx₀ : 0 ≤ x := sub_nonneg.mpr ((div_le_one hb').mpr (by exact_mod_cast hab))
  have hx : x < 1 := sub_lt_self _ (div_pos (by exact_mod_cast ha) hb')
  have hJ : (fun n : ℕ => (extremalNumber n J : ℝ)) =O[atTop] (fun n => (n:ℝ)^(1+x)) := by
    simpa only [J,x, show 1 + (1 - (card U : ℝ) / card E) = 2 - (card U : ℝ) / card E by ring] using hupper t ht
  let s := card (Frame.Sites R U (Fin t))
  have hs : Routes.HeavySparse H (l+1) := Heavy.heavySparse_of_port H s l
    (fun _ _ M => hP.subdiv_contained M (hP.completeCopy (Fin t)))
  have hnew := upper_of_ports H J l hx₀ hx hJ hs (fun _ _ _ _ _ M hc => hP.subdiv_contained M hc)
  have hnon : card (Frame.NewU U E l) = card U + l * card E := by simp [Frame.NewU,Nat.mul_comm]
  have hed : card (Frame.NewE U E l) = card U + (l + 1) * card E := by simp [Frame.NewE,Nat.mul_comm]
  have heps := RationalStep.epsilon_step (card U) (card E) l hb
  have heq : 1 + 1/((l:ℝ)+2-x) = 2 - (card (Frame.NewU U E l) : ℝ) / card (Frame.NewE U E l) := by
    dsimp only [x]; rw [hnon,hed,← heps]; ring
  simpa only [H,heq] using hnew

end Erdos571
