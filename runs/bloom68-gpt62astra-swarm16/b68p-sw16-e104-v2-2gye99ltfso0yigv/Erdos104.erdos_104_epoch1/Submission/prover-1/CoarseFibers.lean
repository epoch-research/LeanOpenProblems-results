import Submission.CoarseLayout
namespace Erdos104.Coarse.Layout
open Function Finset CircleRadChart
variable {E U V : Type*} [DecidableEq U] [DecidableEq V] {D : Layout E U V}
variable {S T : Finset E} {K N : ℕ}
theorem Fibers.mono (h : D.Fibers S K) (hs : T ⊆ S) : D.Fibers T K :=
  fun i j ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (h i j)
theorem Fibers.row_cap (h : D.Fibers S K) (hc : (S.image D.col).card ≤ N) (i : U) :
    (S.filter fun e ↦ D.row e = i).card ≤ K*N := by
  refine (Finset.card_le_mul_card_image_of_maps_to (f := D.col) (t := S.image D.col)
    (fun e he ↦ mem_image_of_mem _ (mem_filter.mp he).1) K ?_).trans (Nat.mul_le_mul_left _ hc)
  exact fun j _ ↦ by simpa only [filter_filter] using h i j
theorem Fibers.col_cap (h : D.Fibers S K) (hr : (S.image D.row).card ≤ N) (j : V) :
    (S.filter fun e ↦ D.col e = j).card ≤ K*N := by
  refine (Finset.card_le_mul_card_image_of_maps_to (f := D.row) (t := S.image D.row)
    (fun e he ↦ mem_image_of_mem _ (mem_filter.mp he).1) K ?_).trans (Nat.mul_le_mul_left _ hr)
  intro i _
  rw [filter_filter]; simpa only [and_comm] using h i j
theorem Fibers.total (h : D.Fibers S K) {W} (f : D.Fits S W N) : S.card ≤ K*N^2 := by
  calc
    S.card ≤ (K*N)*(S.image D.row).card :=
      Finset.card_le_mul_card_image _ _ fun i _ ↦ h.row_cap f.cols i
    _ ≤ (K*N)*N := Nat.mul_le_mul_left _ f.rows
    _ = K*N^2 := by ring
end Erdos104.Coarse.Layout
