import Submission.Proof.ContextCommon
import Submission.Proof.OrdinarySquares

/-! The H-pair bill depends on LOCAL rank, not on any auxiliary degree. -/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Number of actual H-edges in the actual J-neighborhood. -/
def localHEdges (x : V) : ℕ := (H.induce (J.neighborSet x)).edgeFinset.card

/-- Ordered H-root-pair codegree bill. -/
def orderedHCharge : ℕ := ∑ u : V, ∑ v : V, if H.Adj u v then codeg J u v else 0

omit [DecidableEq V] in
theorem two_mul_localHEdges (x : V) :
    2 * localHEdges J H x =
      ∑ u ∈ J.neighborFinset x, ∑ v ∈ J.neighborFinset x, if H.Adj u v then 1 else 0 := by
  have hs (f : V → ℕ) : (∑ u : J.neighborSet x, f u.val) = ∑ u ∈ J.neighborFinset x, f u :=
    (Finset.sum_subtype (J.neighborFinset x) (fun u => SimpleGraph.mem_neighborFinset J x u) f).symm
  unfold localHEdges
  rw [SimpleGraph.two_mul_card_edgeFinset, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type]
  change (∑ u : J.neighborSet x, ∑ v : J.neighborSet x, if H.Adj u.val v.val then 1 else 0) = _
  rw [hs (fun u => ∑ v : J.neighborSet x, if H.Adj u v.val then 1 else 0)]
  apply Finset.sum_congr rfl
  intro u _
  exact hs (fun v => if H.Adj u v then 1 else 0)

theorem codeg_eq_sum (u v : V) :
    codeg J u v = ∑ x : V, if J.Adj u x ∧ J.Adj v x then 1 else 0 := by
  unfold codeg
  rw [Finset.sum_boole]
  congr 1
  ext x
  simp

theorem orderedHCharge_double_count :
    orderedHCharge J H = ∑ x, 2 * localHEdges J H x := by
  have he (u v : V) : (if H.Adj u v then codeg J u v else 0) =
      ∑ x : V, if H.Adj u v ∧ J.Adj u x ∧ J.Adj v x then 1 else 0 := by
    rw [codeg_eq_sum]
    by_cases hh : H.Adj u v <;> simp [hh]
  unfold orderedHCharge
  simp_rw [he]
  calc
    _ = ∑ u : V, ∑ x : V, ∑ v : V,
        if H.Adj u v ∧ J.Adj u x ∧ J.Adj v x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = ∑ x : V, ∑ u : V, ∑ v : V,
        if H.Adj u v ∧ J.Adj u x ∧ J.Adj v x then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [two_mul_localHEdges]
      simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : J.Adj x u
      · simp only [hu, J.adj_comm u x, true_and, if_true]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : J.Adj x v <;> simp [hv, J.adj_comm v x]
      · simp [hu, J.adj_comm u x]

/-- A local H-degree is exactly the local cell size minus the root neighbor
itself, before applying the cap. -/
theorem cell_card_eq_one_add_Hdegree {x y : V} (hy : J.Adj x y) :
    (cell J H x y).card = 1 + ∑ z ∈ J.neighborFinset x, if H.Adj y z then 1 else 0 := by
  have he : cell J H x y = insert y ((J.neighborFinset x).filter (H.Adj y)) := by
    ext z
    simp only [mem_cell, Related, Finset.mem_insert, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hz, he | ha⟩
      · exact Or.inl he.symm
      · exact Or.inr ⟨hz, ha⟩
    · rintro (rfl | ⟨hz, ha⟩)
      · exact ⟨hy, Or.inl rfl⟩
      · exact ⟨hz, Or.inr ha⟩
  rw [he, Finset.card_insert_of_notMem (by simp), Finset.card_eq_sum_ones, Finset.sum_filter]
  omega

theorem local_Hdegree_le {R : ℕ} (hr : RankBound J H R) {x y : V} (hy : J.Adj x y) :
    (∑ z ∈ J.neighborFinset x, if H.Adj y z then 1 else 0) ≤ R - 1 := by
  have hc := hr x (cell J H x y) ((mem_parts _ _ _ _).mpr ⟨y, hy, rfl⟩)
  rw [cell_card_eq_one_add_Hdegree J H hy] at hc
  omega

theorem localHEdges_bound {R : ℕ} (hr : RankBound J H R) (x : V) :
    2 * localHEdges J H x ≤ (R - 1) * J.degree x := by
  rw [two_mul_localHEdges]
  calc
    _ ≤ ∑ _y ∈ J.neighborFinset x, (R - 1) := Finset.sum_le_sum fun y hy =>
      local_Hdegree_le J H hr ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
    _ = _ := by simp [mul_comm]

theorem orderedHCharge_bound {R : ℕ} (hr : RankBound J H R) :
    orderedHCharge J H ≤ 2 * (R - 1) * J.edgeFinset.card := by
  rw [orderedHCharge_double_count]
  calc
    _ ≤ ∑ x, (R - 1) * J.degree x := Finset.sum_le_sum fun x _ => localHEdges_bound J H hr x
    _ = 2 * (R - 1) * J.edgeFinset.card := by
      rw [← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
      ring

section Ordered
variable [LinearOrder V]

/-- The unordered H-root-pair codegree sum, with each pair taken once. -/
def hPairCharge : ℕ := ∑ u : V, ∑ v : V,
  if u < v ∧ H.Adj u v then codeg J u v else 0

theorem orderedHCharge_eq_two_unordered : orderedHCharge J H = 2 * hPairCharge J H := by
  have hs (u v : V) : (if H.Adj u v then codeg J u v else 0) =
      if u ≠ v then (if H.Adj u v then codeg J u v else 0) else 0 := by
    by_cases he : u = v
    · subst v; simp
    · simp [he]
  unfold orderedHCharge hPairCharge
  conv_lhs => arg 2; ext u; arg 2; ext v; rw [hs u v]
  simpa [ite_and, nsmul_eq_mul] using
    sum_ne_eq_twice_lt (fun u v => if H.Adj u v then codeg J u v else 0)
      (fun u v => by simp only [H.adj_comm u v, codeg, commonNeighbors, Finset.inter_comm])

/-- The exact unordered H-pair double count, using induced Mathlib edges. -/
theorem hPairCharge_double_count : hPairCharge J H = ∑ x, localHEdges J H x := by
  have h1 := orderedHCharge_eq_two_unordered J H
  have h2 := orderedHCharge_double_count J H
  rw [← Finset.mul_sum] at h2
  omega

theorem hPairCharge_bound {R : ℕ} (hr : RankBound J H R) :
    hPairCharge J H ≤ (R - 1) * J.edgeFinset.card := by
  have h1 := orderedHCharge_bound J H hr
  rw [orderedHCharge_eq_two_unordered] at h1
  nlinarith

end Ordered
end ActualContext
