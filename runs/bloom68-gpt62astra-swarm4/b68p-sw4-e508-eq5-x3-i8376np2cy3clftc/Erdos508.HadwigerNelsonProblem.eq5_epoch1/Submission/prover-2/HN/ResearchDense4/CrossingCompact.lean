import Submission.HN.ResearchDense4.Base
import Mathlib.Topology.Separation.Regular


namespace HN4.Crossing
open Set

variable {X : Type*} [TopologicalSpace X]


def Crosses (carrier S T : Set X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ K ⊆ carrier ∧
    (K ∩ S).Nonempty ∧ (K ∩ T).Nonempty

theorem Crosses.mono {carrier carrier' S T : Set X} (h : Crosses carrier S T)
    (hh : carrier ⊆ carrier') : Crosses carrier' S T := by
  obtain ⟨K, hc, hk, hK, hs, ht⟩ := h
  exact ⟨K, hc, hk, hK.trans hh, hs, ht⟩

private theorem clopen_separate [T2Space X] [CompactSpace X] {S T : Set X}
    (hS : IsClosed S) (hT : IsClosed T)
    (h : ∀ x ∈ S, Disjoint T (connectedComponent x)) :
    ∃ U : Set X, IsClopen U ∧ S ⊆ U ∧ Disjoint T U := by
  classical
  have hloc (x : S) : ∃ U : Set X, IsClopen U ∧ (x : X) ∈ U ∧ Disjoint T U := by
    have hd := h x x.property
    rw [connectedComponent_eq_iInter_isClopen, disjoint_iff_inter_eq_empty] at hd
    obtain ⟨I, hI⟩ := hT.isCompact.elim_finite_subfamily_closed _
      (fun i : {s : Set X // IsClopen s ∧ (x : X) ∈ s} => i.property.1.isClosed) hd
    exact ⟨⋂ i ∈ I, (i : Set X), isClopen_biInter_finset (fun i _ => i.property.1),
      mem_iInter₂.mpr (fun i _ => i.property.2), disjoint_iff_inter_eq_empty.mpr hI⟩
  choose V hV hxV hd using hloc
  obtain ⟨I, hI⟩ := hS.isCompact.elim_finite_subcover V (fun i => (hV i).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hxV _⟩)
  refine ⟨_, isClopen_biUnion_finset (fun i _ => hV i), hI, disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hx'
  exact disjoint_left.mp (hd i) hx hi


theorem closed_partition_of_not_crosses [T2Space X] {K S T : Set X}
    (hK : IsCompact K) (hS : IsClosed S) (hT : IsClosed T) (h : ¬ Crosses K S T) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A ∪ B = K ∧ Disjoint A B ∧
      Disjoint A T ∧ Disjoint B S := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let v := (Subtype.val : K → X)
  have hs : IsClosed (v ⁻¹' S) := hS.preimage continuous_subtype_val
  have ht : IsClosed (v ⁻¹' T) := hT.preimage continuous_subtype_val
  obtain ⟨U, hU, hsU, hTU⟩ := clopen_separate hs ht (by
    intro x hx
    apply disjoint_left.mpr
    intro y hy hyc
    apply h
    exact ⟨v '' connectedComponent x, isClosed_connectedComponent.isCompact.image
      continuous_subtype_val, isConnected_connectedComponent.image v continuous_subtype_val.continuousOn,
      by rintro _ ⟨z,-,rfl⟩; exact z.property,
      ⟨v x, mem_image_of_mem _ mem_connectedComponent, hx⟩,
      ⟨v y, mem_image_of_mem _ hyc, hy⟩⟩)
  refine ⟨v '' U, v '' Uᶜ, (hU.isClosed.isCompact.image continuous_subtype_val).isClosed,
    (hU.compl.isClosed.isCompact.image continuous_subtype_val).isClosed, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  · exact Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ht'
    exact disjoint_left.mp hTU ht' hx
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hs'
    exact hx (hsU hs')

end HN4.Crossing
