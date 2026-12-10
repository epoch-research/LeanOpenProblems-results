import Submission.Erdos713.Middle
import Submission.Erdos713.Bigs
import Submission.Erdos713.CompareLinks

/-! # The sharp book bound gives the bag recovery interface -/
namespace Lac713
open Erdos713.BoolNet
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]

theorem bool_dg_eq (Q : SimpleGraph X) [DecidableRel Q.Adj] (x : X) :
    Dg Q x = Q.degree x := by
  have h : N Q x = Q.neighborFinset x := by ext y; simp [N]
  exact congrArg _ h

variable [DecidableEq X]
theorem bool_coDg_eq (Q : SimpleGraph X) [DecidableRel Q.Adj] (x y : X) :
    CoDg Q x y = qcCodeg Q x y := by
  unfold CoDg qcCodeg
  congr 1
  ext z; simp [N]

private theorem abs_nat_sub_one (n : ℕ) : |(n : ℝ)-1| ≤ (Nat.dist n 1 : ℝ) := by
  rcases n with _ | n
  · norm_num [Nat.dist]
  · simp [Nat.dist, Nat.cast_add, abs_of_nonneg]

theorem bool_defect_le (Q : SimpleGraph X) [DecidableRel Q.Adj] :
    defect Q ≤ (pairDefect Q 1 : ℝ) := by
  unfold defect pairDefect
  push_cast
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro y _
  split_ifs
  · positivity
  · rw [bool_coDg_eq]
    exact abs_nat_sub_one _
end
end Lac713

namespace Erdos713.BoolNet
open SimpleGraph E713 Lac713 Lac713.Stability
open scoped Classical

theorem reduce_checked {K : ℕ} {δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) : CanReduce K δ := by
  obtain ⟨M,hM,ε,hε,_,T,hT⟩ := bigs_of_small_books K hK hδ
  have hp : 0 < M := by omega
  refine ⟨M^20,pow_pos hp _,ε,hε,T,?_⟩
  intro t ht hm hk
  obtain ⟨q₀,hq₀⟩ := hT t ht hk hm
  refine ⟨q₀,?_⟩
  intro q hq _ _ G books vol
  have hb : Bigs G K t q δ := hq₀ q hq G (fun x y hxy r B str =>
    books x y hxy r <| (many_iff_link _ _ _ _).mpr ⟨⟨B.left,B.right,B.left.injective,
      B.right.injective,str,B.adj_left,B.cross,B.adj_right,B.left_ne,B.right_ne⟩⟩)
    (by simpa only [Fintype.card_fin,degSum] using vol)
  obtain ⟨I,C,Q,instQ,sep,room,miss,lo,hi,hd,hv,hdist⟩ := hb
  refine ⟨I,Q,C,sep,room,miss,lo,hi,?_,?_,(bool_defect_le Q).trans hdist⟩
  · intro i
    simpa only [bool_dg_eq] using hd i
  · simpa only [bool_dg_eq,Nat.cast_sum] using hv
end Erdos713.BoolNet
