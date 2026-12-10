import Submission.GraphWeight
import Submission.Lubell

/-! # The cut-prefix mass satisfies the rooted-mass laws -/
namespace Erdos548.Rank
open Finset
noncomputable def prefixMass (V : Type*) [DecidableEq V] : Mass V where
  h := loss
  zero X P h := by
    classical
    exact (avg_congr X (bad P) (fun _ => 0) (fun s hs => by simp [bad,h _ hs])).trans (avg_const X 0)
  one X P h := by
    classical
    exact (avg_congr X (bad P) (fun _ => 1) (fun s hs => by simp [bad,h _ hs])).trans (avg_const X 1)
  anti X P R h := by
    classical
    apply avg_mono
    intro s hs
    by_cases p : P s
    · simp [bad, p, h s hs p]
    · by_cases q : R s <;> simp [bad,p,q]
  glue X P Q R _ _ _ h := loss_subadd X P Q R h
  pivot X P _ := by
    classical
    change (∑ v ∈ X, (avg (X.erase v) (bad P) - avg (X.erase v) (fun s => bad P (insert v s)))) ≤ 1
    rw [Rank.pivot]; unfold bad; split <;> split <;> norm_num
end Erdos548.Rank
