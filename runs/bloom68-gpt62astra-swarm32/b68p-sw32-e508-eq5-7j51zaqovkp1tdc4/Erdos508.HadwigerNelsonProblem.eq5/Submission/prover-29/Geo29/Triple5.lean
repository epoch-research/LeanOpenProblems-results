import Mathlib

/-! # Zero-dimensionality of the triple locus

In a locally compact Hausdorff space, a finite closed union of totally disconnected
sets is totally disconnected. Applies in particular to the points of membership
in at least three of a finite family of closed sets if each distinct triple
intersection is totally disconnected. -/

open Set TopologicalSpace
namespace Triple5

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- A preconnected subset of `A ∪ B` that reaches out of `B` stays inside `A`.
The separator is a relatively clopen neighborhood in `A` disjoint from `B`. -/
theorem subset_left_or_right {A B C : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (hA : IsTotallyDisconnected A) (hC : IsPreconnected C) (h : C ⊆ A ∪ B) :
    C ⊆ A ∨ C ⊆ B := by
  classical
  by_cases hCB : C ⊆ B
  · exact .inr hCB
  obtain ⟨x, hx, hxb⟩ := Set.not_subset.mp hCB
  have hxa : x ∈ A := (h hx).resolve_right hxb
  let : LocallyCompactSpace A := ha.locallyCompactSpace
  let : TotallyDisconnectedSpace A := totallyDisconnectedSpace_subtype_iff.mpr hA
  let U : Set A := (Subtype.val : A → X) ⁻¹' Bᶜ
  have hU : IsOpen U := hb.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨V, hV, hxV, hVU⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp
      (hU.mem_nhds (x := ⟨x, hxa⟩) hxb)
  let L := (Subtype.val : A → X) '' V
  let R := (Subtype.val : A → X) '' Vᶜ ∪ B
  have hLc : IsClosed L := ha.isClosedEmbedding_subtypeVal.isClosedMap _ hV.isClosed
  have hRc : IsClosed R := (ha.isClosedEmbedding_subtypeVal.isClosedMap _ hV.compl.isClosed).union hb
  have hcov : C ⊆ L ∪ R := by
    intro y hy
    rcases h hy with ya | yb
    · by_cases hval : (⟨y, ya⟩ : A) ∈ V
      · exact .inl ⟨_, hval, rfl⟩
      · exact .inr (.inl ⟨⟨y, ya⟩, hval, rfl⟩)
    · exact .inr (.inr yb)
  have hdis : Disjoint L R := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ (⟨w, hw, he⟩ | hbz)
    · exact hw ((Subtype.val_injective he).symm ▸ hz)
    · exact hVU hz hbz
  left
  intro y hy
  by_cases yl : y ∈ L
  · obtain ⟨a,_,rfl⟩ := yl
    exact a.2
  have hhit := (isPreconnected_closed_iff.mp hC) _ _ hLc hRc hcov
    ⟨x,hx,⟨⟨x,hxa⟩,hxV,rfl⟩⟩ ⟨y,hy,(hcov hy).resolve_left yl⟩
  obtain ⟨z,_,hl,hr⟩ := hhit
  exact (Set.disjoint_left.mp hdis hl hr).elim

/-- Finite closed-union theorem (binary form). -/
theorem td_union {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (hA : IsTotallyDisconnected A) (hB : IsTotallyDisconnected B) :
    IsTotallyDisconnected (A ∪ B) := by
  intro C h hC
  rcases subset_left_or_right ha hb hA hC h with h | h
  · exact hA _ h hC
  · exact hB _ h hC

/-- Closedness and total disconnectedness for a finite family. -/
theorem closed_td_biUnion {ι : Type*} (d : Finset ι) (F : ι → Set X)
    (hc : ∀ i ∈ d, IsClosed (F i)) (hd : ∀ i ∈ d, IsTotallyDisconnected (F i)) :
    IsClosed (⋃ i ∈ d, F i) ∧ IsTotallyDisconnected (⋃ i ∈ d, F i) := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using (show IsClosed (∅ : Set X) ∧ IsTotallyDisconnected (∅ : Set X) from
      ⟨isClosed_empty,isTotallyDisconnected_empty⟩)
  | @insert a d ha ih =>
    obtain ⟨hc',hd'⟩ := ih (fun i hi => hc _ (Finset.mem_insert_of_mem hi))
      (fun i hi => hd _ (Finset.mem_insert_of_mem hi))
    simpa using (show IsClosed (F a ∪ ⋃ i ∈ d, F i) ∧ IsTotallyDisconnected (F a ∪ ⋃ i ∈ d, F i) from
      ⟨(hc _ (Finset.mem_insert_self ..)).union hc',
        td_union (hc _ (Finset.mem_insert_self ..)) hc' (hd _ (Finset.mem_insert_self ..)) hd'⟩)

/-- At least three members of a finite family meet here. -/
def tripleSet {ι : Type*} (F : ι → Set X) : Set X :=
  {x | ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ∈ F a ∧ x ∈ F b ∧ x ∈ F c}

theorem triple_closed_td {ι : Type*} [Finite ι] (F : ι → Set X)
    (hF : ∀ i, IsClosed (F i))
    (h3 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      IsTotallyDisconnected (F a ∩ F b ∩ F c)) :
    IsClosed (tripleSet F) ∧ IsTotallyDisconnected (tripleSet F) := by
  classical
  let := Fintype.ofFinite ι
  let d : Finset (ι × ι × ι) := Finset.univ.filter fun i =>
    i.1 ≠ i.2.1 ∧ i.1 ≠ i.2.2 ∧ i.2.1 ≠ i.2.2
  let T := fun i : ι × ι × ι => F i.1 ∩ F i.2.1 ∩ F i.2.2
  have he : tripleSet F = ⋃ i ∈ d, T i := by
    ext x
    simp only [tripleSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a,b,c,n,m,k,ha,hb,hc⟩
      exact ⟨(a,b,c), Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,m,k⟩, ⟨ha,hb⟩,hc⟩
    · rintro ⟨⟨a,b,c⟩,hi,⟨ha,hb⟩,hc⟩
      obtain ⟨_,n,m,k⟩ := Finset.mem_filter.mp hi
      exact ⟨a,b,c,n,m,k,ha,hb,hc⟩
  rw [he]
  apply closed_td_biUnion
  · intro i _
    exact ((hF _).inter (hF _)).inter (hF _)
  · rintro ⟨a,b,c⟩ hi
    obtain ⟨_,n,m,k⟩ := Finset.mem_filter.mp hi
    exact h3 _ _ _ n m k

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] in
/-- Equivalent card condition, including for a variable point-membership predicate. -/
theorem tripleSet_eq_card {ι : Type*} [Fintype ι] (F : ι → Set X)
    [∀ x i, Decidable (x ∈ F i)] :
    tripleSet F = {x | 3 ≤ (Finset.univ.filter fun i => x ∈ F i).card} := by
  ext x
  change (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ∈ F a ∧ x ∈ F b ∧ x ∈ F c) ↔ 2 < _
  rw [Finset.two_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a,b,c,n,m,k,ha,hb,hc⟩
    exact ⟨a,b,c,ha,hb,hc,n,m,k⟩
  · rintro ⟨a,b,c,ha,hb,hc,n,m,k⟩
    exact ⟨a,b,c,n,m,k,ha,hb,hc⟩

end Triple5
#print axioms Triple5.triple_closed_td
