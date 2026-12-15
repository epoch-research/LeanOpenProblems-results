import Submission.RankTwo.TwoCliques

/-!
# Finite graph families on disjoint components

Auxiliary lemmas for counting edges, degrees and matchings of a disjoint
union, with the two components allowed to have different vertex types.
-/

namespace Erdos20RankTwoAll

open Finset Set Erdos20FiniteLemma

/-- The complete graph on a finite type, as 2-element subsets. -/
def allPairs (α : Type) [Fintype α] [DecidableEq α] : Finset (Finset α) :=
  (Finset.univ : Finset α).powersetCard 2

theorem allPairs_uniform (α : Type) [Fintype α] [DecidableEq α] :
    ∀ A ∈ allPairs α, A.card = 2 := by
  intro A hA
  exact (Finset.mem_powersetCard.mp hA).2

theorem allPairs_card (α : Type) [Fintype α] [DecidableEq α] :
    (allPairs α).card = Nat.choose (Fintype.card α) 2 := by
  simp [allPairs, Finset.card_powersetCard]

/-- Map every edge of a finite family along a vertex map. -/
def liftFamily {α β : Type} [DecidableEq β] (f : α → β)
    (F : Finset (Finset α)) : Finset (Finset β) :=
  F.image (fun A => A.image f)

theorem liftFamily_card {α β : Type} [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (F : Finset (Finset α)) :
    (liftFamily f F).card = F.card := by
  rw [liftFamily, Finset.card_image_iff.mpr (Finset.image_injective hf).injOn]

theorem liftFamily_uniform {α β : Type} [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = 2) :
    ∀ A ∈ liftFamily f F, A.card = 2 := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
  rw [Finset.card_image_iff.mpr hf.injOn, hF B hB]

/-- The edge family of a disjoint union, on the sum of vertex types. -/
def mixedFamily {α β : Type} [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset α)) (G : Finset (Finset β)) : Finset (Finset (α ⊕ β)) :=
  liftFamily (Sum.inl : α → α ⊕ β) F ∪ liftFamily (Sum.inr : β → α ⊕ β) G

def leftVertices (α β : Type) [Fintype α] [DecidableEq α] [DecidableEq β] :
    Finset (α ⊕ β) := Finset.univ.image (Sum.inl : α → α ⊕ β)

def rightVertices (α β : Type) [Fintype β] [DecidableEq α] [DecidableEq β] :
    Finset (α ⊕ β) := Finset.univ.image (Sum.inr : β → α ⊕ β)

theorem leftVertices_card (α β : Type) [Fintype α] [DecidableEq α] [DecidableEq β] :
    (leftVertices α β).card = Fintype.card α := by
  rw [leftVertices, Finset.card_image_iff.mpr Sum.inl_injective.injOn]
  simp

theorem rightVertices_card (α β : Type) [Fintype β] [DecidableEq α] [DecidableEq β] :
    (rightVertices α β).card = Fintype.card β := by
  rw [rightVertices, Finset.card_image_iff.mpr Sum.inr_injective.injOn]
  simp

theorem liftLeft_subset {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    {F : Finset (Finset α)} {A : Finset (α ⊕ β)}
    (hA : A ∈ liftFamily (Sum.inl : α → α ⊕ β) F) : A ⊆ leftVertices α β := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

theorem liftRight_subset {α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : Finset (Finset β)} {A : Finset (α ⊕ β)}
    (hA : A ∈ liftFamily (Sum.inr : β → α ⊕ β) G) : A ⊆ rightVertices α β := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

theorem lifted_components_disjoint {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : Finset (Finset α)) (G : Finset (Finset β))
    (hF : ∀ A ∈ F, A.card = 2) :
    Disjoint (liftFamily (Sum.inl : α → α ⊕ β) F)
      (liftFamily (Sum.inr : β → α ⊕ β) G) := by
  apply Finset.disjoint_left.mpr
  intro A hAl hAr
  have hcard := liftFamily_uniform (Sum.inl : α → α ⊕ β) Sum.inl_injective F hF A hAl
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hzl := liftLeft_subset hAl hz
  have hzr := liftRight_subset hAr hz
  obtain ⟨x, hx, hzx⟩ := Finset.mem_image.mp hzl
  obtain ⟨y, hy, hzy⟩ := Finset.mem_image.mp hzr
  exact Sum.inl_ne_inr (hzx.trans hzy.symm)

theorem mixedFamily_card {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : Finset (Finset α)) (G : Finset (Finset β))
    (hF : ∀ A ∈ F, A.card = 2) :
    (mixedFamily F G).card = F.card + G.card := by
  rw [mixedFamily, Finset.card_union_of_disjoint (lifted_components_disjoint F G hF),
    liftFamily_card _ Sum.inl_injective, liftFamily_card _ Sum.inr_injective]

theorem mixedFamily_uniform {α β : Type} [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset α)) (G : Finset (Finset β))
    (hF : ∀ A ∈ F, A.card = 2) (hG : ∀ A ∈ G, A.card = 2) :
    ∀ A ∈ mixedFamily F G, A.card = 2 := by
  intro A hA
  rcases Finset.mem_union.mp hA with hl | hr
  · exact liftFamily_uniform _ Sum.inl_injective F hF A hl
  · exact liftFamily_uniform _ Sum.inr_injective G hG A hr

/-- Every edge through a left vertex is entirely in the left component. -/
theorem mixed_through_left {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : Finset (Finset α)) (G : Finset (Finset β))
    {A : Finset (α ⊕ β)} (hA : A ∈ mixedFamily F G) (x : α) (hx : Sum.inl x ∈ A) :
    A ⊆ leftVertices α β := by
  rcases Finset.mem_union.mp hA with hl | hr
  · exact liftLeft_subset hl
  · have hh := liftRight_subset hr hx
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hh
    exact (Sum.inr_ne_inl heq).elim

/-- Every edge through a right vertex is entirely in the right component. -/
theorem mixed_through_right {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : Finset (Finset α)) (G : Finset (Finset β))
    {A : Finset (α ⊕ β)} (hA : A ∈ mixedFamily F G) (x : β) (hx : Sum.inr x ∈ A) :
    A ⊆ rightVertices α β := by
  rcases Finset.mem_union.mp hA with hl | hr
  · have hh := liftLeft_subset hl hx
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hh
    exact (Sum.inl_ne_inr heq).elim
  · exact liftRight_subset hr

/-- A matching in the mixed family has at most half the vertices from each
    component (rounded down) in total. -/
theorem mixedFamily_matching_le {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : Finset (Finset α)) (G : Finset (Finset β))
    (hF : ∀ A ∈ F, A.card = 2) (hG : ∀ A ∈ G, A.card = 2)
    (P : Finset (Finset (α ⊕ β))) (hPF : P ⊆ mixedFamily F G) (hdisj : DisjointPacking P) :
    P.card ≤ Fintype.card α / 2 + Fintype.card β / 2 := by
  classical
  let PL := P.filter (fun A => A ∈ liftFamily (Sum.inl : α → α ⊕ β) F)
  let PR := P.filter (fun A => A ∈ liftFamily (Sum.inr : β → α ⊕ β) G)
  have hPLsub : PL ⊆ P := Finset.filter_subset _ _
  have hPRsub : PR ⊆ P := Finset.filter_subset _ _
  have hPLdisj : DisjointPacking PL := by
    intro A hA B hB hAB
    exact hdisj (hPLsub hA) (hPLsub hB) hAB
  have hPRdisj : DisjointPacking PR := by
    intro A hA B hB hAB
    exact hdisj (hPRsub hA) (hPRsub hB) hAB
  have hPLcard : ∀ A ∈ PL, A.card = 2 := by
    intro A hA
    exact mixedFamily_uniform F G hF hG A (hPF (hPLsub hA))
  have hPRcard : ∀ A ∈ PR, A.card = 2 := by
    intro A hA
    exact mixedFamily_uniform F G hF hG A (hPF (hPRsub hA))
  have hPLcover : ∀ A ∈ PL, A ⊆ leftVertices α β := by
    intro A hA
    exact liftLeft_subset (Finset.mem_filter.mp hA).2
  have hPRcover : ∀ A ∈ PR, A ⊆ rightVertices α β := by
    intro A hA
    exact liftRight_subset (Finset.mem_filter.mp hA).2
  have hL := disjoint_packing_double_card_le PL (leftVertices α β) hPLdisj hPLcard hPLcover
  have hR := disjoint_packing_double_card_le PR (rightVertices α β) hPRdisj hPRcard hPRcover
  rw [leftVertices_card] at hL
  rw [rightVertices_card] at hR
  have hPcover : P ⊆ PL ∪ PR := by
    intro A hA
    rcases Finset.mem_union.mp (hPF hA) with hl | hr
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hA, hl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hA, hr⟩))
  have hsum : P.card ≤ PL.card + PR.card :=
    (Finset.card_le_card hPcover).trans (Finset.card_union_le _ _)
  omega

end Erdos20RankTwoAll
