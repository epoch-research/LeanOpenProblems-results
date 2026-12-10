import Submission.Interface

/-! Elementary ordered cut identities for the router construction. -/

namespace EG.Clustering
open Finset
variable {V : Type*} (G : SimpleGraph V)

open Classical in
theorem degree_sum (A : Finset V) (v : V) :
    degIn G A v = ∑ w ∈ A, if G.Adj v w then 1 else 0 := by
  classical
  simp [degIn]

theorem degree_le_card (A : Finset V) (v : V) : degIn G A v ≤ A.card := by
  classical
  exact card_le_card (filter_subset _ _)

open Classical in
theorem degree_insert {A : Finset V} {a : V} (ha : a ∉ A) (v : V) :
    degIn G (insert a A) v = (if G.Adj v a then 1 else 0) + degIn G A v := by
  classical
  simp [degree_sum, sum_insert ha]

theorem cut_comm (A B : Finset V) : cutSize G A B = cutSize G B A := by
  classical
  unfold cutSize
  simp_rw [degree_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro a ha
  rw [G.adj_comm a b]

open Classical in
theorem cut_union_left {A B : Finset V} (hab : Disjoint A B) (C : Finset V) :
    cutSize G (A ∪ B) C = cutSize G A C + cutSize G B C := by
  classical
  exact sum_union hab

open Classical in
theorem cut_union_right (C : Finset V) {A B : Finset V} (hab : Disjoint A B) :
    cutSize G C (A ∪ B) = cutSize G C A + cutSize G C B := by
  rw [cut_comm G C, cut_union_left G hab, cut_comm G A, cut_comm G B]

theorem cut_mono_left {A B : Finset V} (h : A ⊆ B) (C : Finset V) :
    cutSize G A C ≤ cutSize G B C := by
  classical
  exact sum_le_sum_of_subset h

theorem cut_mono_right (C : Finset V) {A B : Finset V} (h : A ⊆ B) :
    cutSize G C A ≤ cutSize G C B := by
  rw [cut_comm G C A, cut_comm G C B]
  exact cut_mono_left G h C

end EG.Clustering
