import Submission.Tree
import Submission.Leaf
import Submission.CountBase

/-! # The Lubell deficit satisfies all marked-edge frontier laws. -/

open Finset SimpleGraph
namespace Erdos548

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

private theorem badCount_edge (P : DartPred W)
    (h : ∀ u v, G.Adj u v → ∀ S, P u v S) : badCount G P = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.sum_eq_zero
  intro u hu
  have ha := ((G.mem_neighborFinset v u).mp hu).symm
  simp [lubCount, h u v ha]

private theorem badCount_flip (P : DartPred W) : badCount G (fun u v => P v u) = badCount G P := by
  classical
  unfold badCount
  simp_rw [neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.erase_right_comm (a := v)]
  by_cases ha : G.Adj u v
  · simp only [if_pos ha, if_pos ha.symm]
  · simp only [if_neg ha, if_neg (mt Adj.symm ha)]

private theorem badCount_glue (A B C : DartPred W)
    (h : ∀ u v S R, Disjoint S R → A u v S → B u v R → C u v (S ∪ R))
    (hm : ∀ u v, Monotone (C u v)) : badCount G C ≤ badCount G A + badCount G B := by
  classical
  unfold badCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  let X := (Finset.univ.erase u).erase v
  have hg := lub_good_glue X (A u v) (B u v) (C u v) (h u v) (hm u v)
  have hA := lubCount_not_add X (A u v)
  have hB := lubCount_not_add X (B u v)
  have hC := lubCount_not_add X (C u v)
  change lubCount X _ ≤ lubCount X _ + lubCount X _
  omega

/-- Root-reversal, single-leaf extension, and branch gluing apply to `badCount`. -/
theorem frontierLaws_badCount : FrontierLaws G (badCount G)
    (Fintype.card W * (Fintype.card W - 1).factorial) where
  edge := badCount_edge G
  flip := badCount_flip G
  leaf := badCount_leaf G
  glue := badCount_glue G

/-- If no dart admits a copy, the deficit equals the total mass of all darts. -/
theorem badCount_full (P : DartPred W) (h : ∀ u v S, ¬ P u v S) :
    badCount G P = 2 * G.edgeFinset.card * (Fintype.card W - 1).factorial := by
  classical
  let K := (Fintype.card W - 1).factorial
  calc
    _ = ∑ v, ∑ _u ∈ G.neighborFinset v, K := by
      unfold badCount
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u hu
      have ha : v ≠ u := ((G.mem_neighborFinset v u).mp hu).ne
      have hp : (fun S => ¬ P u v S) = (fun _ => True) := by
        funext S; simp [h u v S]
      rw [hp, lubCount_true, Finset.card_erase_add_one (by simp [ha]),
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    _ = (∑ v, G.degree v) * K := by simp [Finset.sum_mul]
    _ = _ := by rw [G.sum_degrees_eq_twice_card_edges]

end Erdos548
