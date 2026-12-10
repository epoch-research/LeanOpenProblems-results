import Submission.D713DeckDefs

/-! Simultaneous strong-edge replacement. Only the start point may be shared.
The global guard includes all prescribed terminal states even before they are used. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open SimpleGraph Function Finset Route
open scoped Classical
noncomputable section
variable {I V Z : Type} [Fintype I] {J : SimpleGraph V} {l : Labels V Z} {L q : ℕ}

theorem foot_budget [Fintype V] (H : Local (G := J) l univ q) {x y} (p : J.Walk x y) :
    (foot l p).card ≤ p.length*(q+1) := by
  induction p with
  | nil => simp [foot,marks]
  | cons h p ih =>
    rw [foot_cons]; apply (card_union_le ..).trans
    have b := H.size _ (mem_univ _) _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [bundle,add_mul]; omega

def guardBudget (I : Type) [Fintype I] (b L q : ℕ) := b + Fintype.card I + Fintype.card I * (L*(q+1))

structure Tracks (J : SimpleGraph V) (l : Labels V Z) (L : ℕ) (src dst : I → V) (base : Finset (V ⊕ Z)) where
  p : ∀ i, J.Walk (src i) (dst i)
  length : ∀ i, (p i).length = L
  valid : ∀ i, Valid l (p i)
  off : ∀ i, Disjoint (foot l (p i)) base
  sep : ∀ i j, i ≠ j → Disjoint (foot l (p i)) (foot l (p j))

theorem replace_strong [Fintype V] (H : Local (G := J) l univ q) (src dst : I → V) (base : Finset (V ⊕ Z))
    (hin : ∀ i, Sum.inl (src i) ∈ base) (hout : ∀ i, Sum.inl (dst i) ∉ base) (hd : Injective dst) {b : ℕ}
    (size : base.card ≤ b) (strong : ∀ i, Strong J l L (guardBudget I b L q) (src i) (dst i)) :
    Nonempty (Tracks J l L src dst base) := by
  classical
  let ends := univ.image (fun i ↦ (Sum.inl (dst i) : V ⊕ Z))
  let F := base ∪ ends
  have memEnd i : Sum.inl (dst i) ∈ F := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  let Clean (i : I) (w : J.Walk (src i) (dst i)) := w.length = L ∧ Valid l w ∧
    ∀ z ∈ foot l w, z ∈ F → z = Sum.inl (dst i)
  have grow (S : Finset I) : ∃ p : ∀ i, J.Walk (src i) (dst i), (∀ i ∈ S, Clean i (p i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (foot l (p i)) (foot l (p j)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun i ↦ (strong i ∅ (by simp) (by simp) (by simp)).choose,by simp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨p,clean,sep⟩ := ih
      let old := S.biUnion fun j ↦ foot l (p j)
      let exc : Finset (V ⊕ Z) := {Sum.inl (src i),Sum.inl (dst i)}
      let guard := (F \ exc) ∪ old
      have oldSize : old.card ≤ Fintype.card I * (L*(q+1)) := (card_biUnion_le_card_mul _ _ _ (fun j hj ↦ by simpa only [(clean j hj).1] using foot_budget H (p j))).trans (Nat.mul_le_mul_right _ S.card_le_univ)
      have bound : guard.card ≤ guardBudget I b L q := (card_union_le ..).trans (Nat.add_le_add ((card_le_card sdiff_subset).trans ((card_union_le ..).trans (Nat.add_le_add size (card_image_le.trans_eq card_univ)))) oldSize)
      have olds : Sum.inl (src i) ∉ old := by
        intro h; obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
        have eq := (clean j hj).2.2 _ e (mem_union_left _ (hin i)); exact hout j (eq ▸ hin i)
      have oldd : Sum.inl (dst i) ∉ old := by
        intro h; obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
        exact hi (hd (Sum.inl.inj ((clean j hj).2.2 _ e (memEnd i))) ▸ hj)
      obtain ⟨w,hl,hv,avoid⟩ := strong i guard bound (by simpa [guard,exc] using olds) (by simpa [guard,exc] using oldd)
      have sub : foot l w ⊆ names l w := by rw [names_eq]; exact subset_insert ..
      have clean' : Clean i w := by
        refine ⟨hl,hv,?_⟩; intro z hz hF
        have he : z ∈ exc := by_contra fun hn ↦ Finset.disjoint_left.mp avoid (sub hz) (mem_union_left _ (mem_sdiff.mpr ⟨hF,hn⟩))
        rcases mem_insert.mp he with rfl|he
        · exact (not_start hv.1 (List.mem_toFinset.mp (inl_mem_disjSum.mp hz))).elim
        · exact mem_singleton.mp he
      have dis j (hj : j ∈ S) : Disjoint (foot l w) (foot l (p j)) := avoid.mono sub ((subset_biUnion_of_mem (fun j ↦ foot l (p j)) hj).trans subset_union_right)
      let p' := Function.update p i w
      have self : p' i = w := Function.update_self ..
      have diff j (ne : j ≠ i) : p' j = p j := Function.update_of_ne ne ..
      refine ⟨p',?_,?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl|hj
        · rwa [self]
        · rw [diff _ (fun e ↦ hi (e ▸ hj))]; exact clean j hj
      · intro j hj k hk ne; rcases mem_insert.mp hj with rfl|hj <;> rcases mem_insert.mp hk with rfl|hk
        · contradiction
        · rw [self,diff _ ne.symm]; exact dis _ hk
        · rw [self,diff _ ne]; exact (dis _ ((mem_insert.mp hj).resolve_left ne)).symm
        · rw [diff _ (fun e ↦ hi (e ▸ hj)),diff _ (fun e ↦ hi (e ▸ hk))]; exact sep _ hj _ hk ne
  obtain ⟨p,h,sep⟩ := grow univ
  refine ⟨⟨p,fun i ↦ (h i (mem_univ _)).1,fun i ↦ (h i (mem_univ _)).2.1,?_,fun i j ↦ sep i (mem_univ _) j (mem_univ _)⟩⟩
  intro i; apply Finset.disjoint_left.mpr; intro z hz hb
  exact hout i ((h i (mem_univ _)).2.2 z hz (mem_union_left _ hb) ▸ hb)
end
end D713.Pack.Light
