import Submission.LocalizeRotation

/-! Pósa's neighborhood bound. Rather than count broken edges, we propagate a
symmetric invariant of consecutive pairs: each path neighbor of an end is in
the proposed cover. The old edge at a pivot proves that the pivot is in the
cover, since the other endpoint of that edge becomes the new end. -/

namespace EG.Localization
open SimpleGraph Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P Q : List V} {B : Finset V}

private def Covered (S B : Finset V) (x y : V) : Prop :=
  (x ∈ S → y ∈ B) ∧ (y ∈ S → x ∈ B)

private theorem covered_rotate (hr : Reach G P Q) (sub : ends G P ⊆ B)
    (orig : P.IsChain (Covered (ends G P) B)) : Q.IsChain (Covered (ends G P) B) := by
  induction hr with
  | start => exact orig
  | @turn L b T hr hn hb ih =>
    obtain ⟨oldEnd, newEnd⟩ := turn_ends hr hn hb
    have edge : Covered (ends G P) B (L.getLast hn) b := ih.rel_getLast_head_of_append hn (by simp)
    have pivot : b ∈ B := edge.1 newEnd
    apply chain_turn (R := Covered (ends G P) B) (fun {_ _} h => ⟨h.2, h.1⟩) ih hn
    exact ⟨fun _ => pivot, fun _ => sub oldEnd⟩

/-- Every neighbor `b` of a reachable end occurs in that path's tail. Rotate
at `b`; the vertex preceding it is an end, so the invariant covers `b`. -/
private theorem neighbors_covered (hp : Longest G P) (sub : ends G P ⊆ B)
    (orig : P.IsChain (Covered (ends G P) B)) :
    ∀ a ∈ ends G P, ∀ b, G.Adj a b → b ∈ B := by
  intro a ha b hb
  obtain ⟨t, hr⟩ := mem_ends.mp ha
  obtain ⟨L, T, rfl⟩ := List.append_of_mem ((hr.longest hp).neighbor_in_tail hb)
  have hr' : Reach G P ((a :: L) ++ b :: T) := hr
  have hn : a :: L ≠ [] := by simp
  have newEnd := (turn_ends hr' hn hb).2
  have edge : Covered (ends G P) B ((a :: L).getLast hn) b :=
    (covered_rotate hr' sub orig).rel_getLast_head_of_append hn (by simp)
  exact edge.1 newEnd

/-- The original path successor and predecessor suffice for the cover: extend
successor cyclically to the permutation `P.formPerm`. This can only enlarge
the cover at the two original ends. Intersecting it with `U` is harmless. -/
theorem Longest.small_neighborhood (hp : Longest G P) (U : Finset V) (hU : G.support ⊆ U) :
    ∃ W : Finset V, ends G P ⊆ W ∧ W ⊆ U ∧
      (∀ a ∈ ends G P, ∀ b, G.Adj a b → b ∈ W) ∧ W.card ≤ 3 * (ends G P).card := by
  classical
  let S := ends G P
  let f := P.formPerm
  let B := S ∪ S.image f ∪ S.image f.symm
  have sub : S ⊆ B := fun _ ha => mem_union_left _ (mem_union_left _ ha)
  have orig : P.IsChain (Covered S B) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have e : f P[i] = P[i+1] := P.formPerm_apply_lt_getElem hp.nodup i hi
    constructor
    · intro ha; rw [← e]
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem f ha))
    · intro hb
      rw [← f.symm_apply_eq.mpr e.symm]
      exact mem_union_right _ (mem_image_of_mem f.symm hb)
  have neigh := neighbors_covered hp sub orig
  refine ⟨B ∩ U, ?_, inter_subset_right, ?_, ?_⟩
  · intro a ha; exact mem_inter.mpr ⟨sub ha, hU (G.mem_support.mpr (hp.end_has_neighbor ha))⟩
  · intro a ha b hb; exact mem_inter.mpr ⟨neigh a ha b hb, hU hb.mem_support_right⟩
  · calc
      (B ∩ U).card ≤ B.card := card_le_card inter_subset_left
      _ ≤ (S.card + (S.image f).card) + (S.image f.symm).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ (S.card + S.card) + S.card :=
        Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le
      _ = 3 * S.card := by omega

end EG.Localization
