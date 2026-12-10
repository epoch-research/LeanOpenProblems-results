import Submission.FoldPartition
import Submission.HamBisect
/-! # Homogeneous ham-sandwich bisection for the partition engine -/
namespace Erdos104.FoldPartition
open Finset
/-- Simultaneous hyperplane bisection, even for ties and empty rosters. -/
theorem hamOracle (α : Type*) : Bisector α := by
  classical
  intro m s v
  obtain ⟨a,ha,h⟩ := HamBisect.hyperplane m (fun i (x : s i) => v x.val)
  refine ⟨a,ha,fun i b => ?_⟩
  let f (x:α) := ∑ j, a j * v x j
  have h' : HamBisect.weak (fun x : s i => f x.val) := by
    simpa only [f, dotProduct,mul_comm] using h i
  simp only [HamBisect.weak,HamBisect.pos,Pi.neg_apply,neg_pos,card_filter,Fintype.card_coe] at h'
  cases b
  · change 2*((s i).filter (fun x => f x<0)).card ≤ (s i).card
    rw [card_filter,←sum_coe_sort (s i) (fun x => if f x<0 then (1:ℕ) else 0)]
    exact h'.2
  · change 2*((s i).filter (fun x => 0<f x)).card ≤ (s i).card
    rw [card_filter,←sum_coe_sort (s i) (fun x => if 0<f x then (1:ℕ) else 0)]
    exact h'.1
end Erdos104.FoldPartition
