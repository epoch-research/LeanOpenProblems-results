import Submission.Balance

/-! Side information and conditional ranks in a generic track. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {r : Route V} {k i j : ℕ} {w : ℝ}

lemma IsDim.cut_rel (D : IsDim d) {A B T : Finset V} {v : V}
    (h : d (A ∪ B) + d {v} = d A + d B) (hA : v ∈ A) (hB : v ∈ B)
    (hT : T ⊆ A) : relD d B T = relD d {v} T := by
  have hi : T ∪ {v} ⊆ A := union_subset hT (singleton_subset_iff.mpr hA)
  have h' := D.dr B hi
  rw [show B ∪ (T ∪ {v}) = B ∪ T by rw [← union_assoc,union_singleton,insert_eq_of_mem (mem_union_left _ hB)]] at h'
  dcalc [h,D.dr T (singleton_subset_iff.mpr hB),h']

lemma Route.left_sub (r : Route V) (k : ℕ) : r.front k ⊆ r.support k := by
  refine Subset.trans ?_ (r.boundary_sub k)
  unfold Route.front Route.boundary; dsub
lemma Route.right_sub (r : Route V) (k : ℕ) : r.back k ⊆ r.support k := by
  refine Subset.trans ?_ (r.boundary_sub k)
  unfold Route.back Route.boundary; dsub

lemma Route.source_mem (r : Route V) (k : ℕ) : r.p 0 ∈ r.support k :=
  mem_union_left _ (r.p_mem (Nat.zero_le k))
lemma Route.end_mem (r : Route V) (k : ℕ) : r.p k ∈ r.support k :=
  mem_union_left _ (r.p_mem le_rfl)

lemma Route.excess_zero (r : Route V) (d : Finset V → ℝ) (h : d {r.p 0} = 1) :
    r.excess d 0 = 0 := by simp [Route.excess,Route.boundary,h]

namespace Track

lemma left_rel (H : Track G d L M P r (i+1+j)) (D : IsDim d) {v : V}
    (hv : v = r.t i ∨ v = r.c i) : relD d (r.support i) {v} = relD d {r.p i} {v} := by
  have h := (H.take D (Nat.le_add_right (i+1) j)).split D
  rw [Route.support_add,union_comm,add_comm (d (r.support i))] at h
  apply D.cut_rel h ((r.shift i).source_mem 1) (r.end_mem i)
  rw [Route.support_one,Route.shift_c,Route.shift_t,Nat.add_zero]
  rcases hv with rfl|rfl <;> dsub

lemma right_rel (H : Track G d L M P r (i+1+j)) (D : IsDim d) {v : V}
    (hv : v = r.t i ∨ v = r.c i) :
    relD d ((r.shift (i+1)).support j) {v} = relD d {r.p (i+1)} {v} := by
  have h := H.split D
  rw [Route.support_add] at h
  apply D.cut_rel h (r.end_mem (i+1)) ((r.shift (i+1)).source_mem j)
  rw [Route.support_add,Route.support_one,Route.shift_c,Route.shift_t,Nat.add_zero]
  rcases hv with rfl|rfl <;> dsub

lemma box_rel (H : Track G d L M P r (i+1+j)) (D : IsDim d) (B : Balanced P w) :
    relD d (r.support i) {r.t i} = 1-w ∧
    relD d ((r.shift (i+1)).support j) {r.t i} = 1-w := by
  have S := H.step i (by omega)
  have T := B.turn i
  rw [H.left_rel D (Or.inl rfl),H.right_rel D (Or.inl rfl)]
  constructor
  · dcalc [S.dtx,S.dx,T.m,T.a,T.p]
  · dcalc [S.dty,S.dy,T.m,T.b,T.q]

/-- The rank deficit of the front (respectively the back) can only
increase the uncertainty of the opposite endpoint. -/
lemma side_excess (H : Track G d L M P r k) (D : IsDim d) (B : Balanced P w) :
    r.excess d k ≤ relD d (r.front k) {r.p k} ∧
    r.excess d k ≤ relD d (r.back k) {r.p 0} := by
  have hc := H.color_bound D
  rw [B.z] at hc
  unfold Route.front Route.back Route.excess Route.boundary
  constructor
  · dcalc [hc,D.add1 (r.p 0) (r.colors k),H.point_one B (Nat.zero_le k)]
  · dcalc [hc,D.add1 (r.p k) (r.colors k),H.point_one B le_rfl]

lemma side_lower (H : Track G d L M P r k) (D : IsDim d) (B : Balanced P w) (hk : 0 < k) :
    w ≤ relD d (r.front k) {r.p k} ∧ w ≤ relD d (r.back k) {r.p 0} := by
  constructor
  · exact (B.turn k).a.symm.le.trans ((H.back_leaf D hk).2.symm.le.trans (D.more subset_union_left _))
  · exact B.a.symm.le.trans ((H.front_leaf D hk).2.symm.le.trans (D.more subset_union_left _))

end Track
end EP713
