import Mathlib

open Set Metric

namespace HN4

theorem neighborhood_buffers {ι : Type} (C V : ι → Set ℂ) (hc : ∀ i, IsCompact (C i))
    (hl : LocallyFinite C) (hd : Pairwise (fun i j => Disjoint (C i) (C j)))
    (ho : ∀ i, IsOpen (V i)) (hcv : ∀ i, C i ⊆ V i) :
    ∃ W : ι → Set ℂ, (∀ i, IsOpen (W i)) ∧ (∀ i, C i ⊆ W i) ∧ (∀ i, W i ⊆ V i) ∧
      LocallyFinite (fun i => closure (W i)) ∧
      Pairwise (fun i j => Disjoint (closure (W i)) (closure (W j))) := by
  classical
  let B (i : ι) : Set ℂ := (V i)ᶜ ∪ ⋃ j : {j : ι // j ≠ i}, C j.val
  have hB (i : ι) : IsClosed (B i) :=
    (ho i).isClosed_compl.union ((hl.comp_injective Subtype.val_injective).isClosed_iUnion
      fun j => (hc j.val).isClosed)
  have hCB (i : ι) : Disjoint (C i) (B i) := by
    refine Set.disjoint_left.mpr fun x hx => ?_
    rintro (hn | hu)
    · exact hn (hcv i hx)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hu
      exact Set.disjoint_left.mp (hd j.property.symm) hx hj
  choose r hr hsep using fun i => (hCB i).exists_cthickenings (hc i) (hB i)
  let W (i : ι) := thickening (min (r i) 1) (C i)
  have hcl (i : ι) : closure (W i) ⊆ cthickening (r i) (C i) :=
    (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (min_le_left _ _) _)
  -- For unequal indices the larger radius separates both closures.
  have hpair (i j : ι) (hij : i ≠ j) (hle : r i ≤ r j) :
      Disjoint (closure (W i)) (closure (W j)) := by
    have hsub : C i ⊆ B j := fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, hx⟩)
    exact (hsep j).symm.mono (((hcl i).trans (cthickening_mono hle _)).trans
      (cthickening_subset_of_subset _ hsub)) (hcl j)
  refine ⟨W, fun _ => isOpen_thickening, fun i => self_subset_thickening (lt_min (hr i) one_pos) _,
    ?_, ?_, ?_⟩
  · intro i x hx
    by_contra hn
    exact Set.disjoint_left.mp (hsep i) (hcl i (subset_closure hx))
      (self_subset_cthickening (B i) (Or.inl hn))
  · apply LocallyFinite.closure
    intro x
    refine ⟨ball x 1, ball_mem_nhds _ one_pos,
      (hl.finite_nonempty_inter_compact (isCompact_closedBall x 3)).subset ?_⟩
    rintro i ⟨z, hz, hzx⟩
    obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hz
    refine ⟨y, hy, mem_closedBall.mpr ?_⟩
    have hzx' := mem_ball.mp hzx
    calc
      dist y x ≤ dist z y + dist z x := dist_triangle_left _ _ _
      _ ≤ 3 := by linarith [min_le_right (r i) 1]
  · intro i j hij
    rcases le_total (r i) (r j) with h | h
    · exact hpair i j hij h
    · exact (hpair j i hij.symm h).symm

end HN4
