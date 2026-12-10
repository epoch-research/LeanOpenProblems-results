import Submission.Order

/-! A bound on the total failure rank from inserting a vertex into a monotone family. -/

namespace ES548

open Finset

/-- Inserting a vertex can change a monotone family from failure to success
at most once along an order of `X`. -/
lemma rank_pivot {V : Type*} [DecidableEq V] (m : OrderMean V) (X N : Finset V)
    (hN : N ⊆ X) (C : Finset V → Prop) (D : V → Finset V → Prop) (hm : Monotone C)
    (h : ∀ v ∈ N, ∀ I ⊆ X.erase v, D v I → C (insert v I)) :
    (∑ v ∈ N, rank m (X.erase v) C) ≤ 1 + ∑ v ∈ N, rank m (X.erase v) (D v) := by
  classical
  let f := fail C
  let preRank (v : V) := rank m (X.erase v) C
  let postRank (v : V) := rank m (X.erase v) (fun I => C (insert v I))
  -- Reversing the order on `X.erase v` turns a complement in `X` into insertion of `v`.
  have hpost : (∑ v ∈ X, m.avg (X.erase v) (fun I => f (X \ I))) =
      ∑ v ∈ X, postRank v := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [← m.reverse (X.erase v) (fun I => f (X \ I))]
    apply m.congr
    intro I hI
    change f (X \ ((X.erase v) \ I)) = f (insert v I)
    rw [Finset.sdiff_sdiff_eq_sdiff_union (hI.trans (Finset.erase_subset _ _)),
      Finset.sdiff_erase_self hv, Finset.singleton_union]
  -- The two last-vertex identities have the same left-hand side.
  have htotal : (∑ v ∈ X, (preRank v - postRank v)) = f ∅ - f X := by
    have hpre := m.last X f
    change ((X.card : ℚ) + 1) * m.avg X f = f X + ∑ v ∈ X, preRank v at hpre
    have hrev := m.last X (fun I => f (X \ I))
    rw [m.reverse X f, Finset.sdiff_self, hpost] at hrev
    rw [Finset.sum_sub_distrib]
    linarith only [hpre, hrev]
  have hnonneg (v : V) : 0 ≤ preRank v - postRank v :=
    sub_nonneg.mpr (rank_anti m (X.erase v) (A := C) (B := fun I => C (insert v I))
      (fun I _ => hm (Finset.subset_insert v I)))
  have hdrop : (∑ v ∈ N, (preRank v - postRank v)) ≤ 1 := calc
    _ ≤ ∑ v ∈ X, (preRank v - postRank v) :=
      Finset.sum_le_sum_of_subset_of_nonneg hN (fun v _ _ => hnonneg v)
    _ = f ∅ - f X := htotal
    _ ≤ 1 := by simp only [f, fail]; split_ifs <;> norm_num
  have hpostN : (∑ v ∈ N, postRank v) ≤ ∑ v ∈ N, rank m (X.erase v) (D v) :=
    Finset.sum_le_sum fun v hv =>
      rank_anti m (X.erase v) (B := fun I => C (insert v I)) (h v hv)
  calc
    (∑ v ∈ N, rank m (X.erase v) C) =
        (∑ v ∈ N, (preRank v - postRank v)) + ∑ v ∈ N, postRank v := by
      rw [Finset.sum_sub_distrib, sub_add_cancel]
    _ ≤ _ := add_le_add hdrop hpostN

end ES548
