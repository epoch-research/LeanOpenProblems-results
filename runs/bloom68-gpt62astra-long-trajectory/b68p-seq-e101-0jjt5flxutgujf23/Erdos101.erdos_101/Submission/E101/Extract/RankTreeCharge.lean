import Submission.E101.Extract.RankTreeBasic

/-! # A finite dyadic-neighbor maximal estimate

Dilated failure witnesses themselves need not have bounded overlap. First
keep the *maximal undilated* witnesses. Their dilates still cover every
charged leaf, since enlargement is monotone on nested squares. Thus there is
no factor equal to the number of levels.
-/
namespace E101.RankTree
open Finset RankBill

private theorem maximal_tiles (W : Finset Node) :
    ∃ K ⊆ W, (K : Set Node).PairwiseDisjoint Node.cells ∧
      ∀ T ∈ W, ∃ M ∈ K, T.cells ⊆ M.cells := by
  classical
  let K := W.filter fun T => ∀ M ∈ W, T.cells ⊆ M.cells → M.lev ≤ T.lev
  refine ⟨K,filter_subset ..,?_,?_⟩
  · intro T hT M hM hne
    by_contra hmeet
    obtain ⟨ht,mt⟩ := mem_filter.mp hT
    obtain ⟨hm,mm⟩ := mem_filter.mp hM
    rcases le_total T.lev M.lev with h | h
    · exact hne (Node.eq_of_overlap (h.antisymm (mt _ hm (Node.subset_of_overlap h hmeet))) hmeet)
    · have hd := fun h' : Disjoint M.cells T.cells => hmeet h'.symm
      exact hne (Node.eq_of_overlap ((mm _ ht (Node.subset_of_overlap h hd)).antisymm h) hmeet)
  · intro T ht
    let A := W.filter fun M => T.cells ⊆ M.cells
    obtain ⟨M,hm,hmax⟩ := A.exists_max_image Node.lev ⟨T,mem_filter.mpr ⟨ht,Subset.rfl⟩⟩
    obtain ⟨hm',hTM⟩ := mem_filter.mp hm
    exact ⟨M,mem_filter.mpr ⟨hm',fun N hn hMN => hmax N (mem_filter.mpr ⟨hn,hTM.trans hMN⟩)⟩,hTM⟩

/-- If disjoint leaves lie in `m`-neighbor enlargements of entirely bad
dyadic tiles, their total area is at most `(2m+1)² |Bad|`. -/
theorem neighbor_charge {F : Finset Node} {Bad : Finset Addr} {m : ℕ}
    (hd : (F : Set Node).PairwiseDisjoint Node.cells)
    (witness : ∀ S ∈ F, ∃ T : Node, T.cells ⊆ Bad ∧ S.cells ⊆ (T.halo m).cells) :
    ∑ S ∈ F, S.side^2 ≤ (2*m+1)^2 * Bad.card := by
  classical
  choose! w hbad hnear using witness
  obtain ⟨K,hK,hdis,hcov⟩ := maximal_tiles (F.image w)
  have bad : K.biUnion Node.cells ⊆ Bad := by
    apply biUnion_subset.mpr; intro M hm
    obtain ⟨S,hs,rfl⟩ := mem_image.mp (hK hm); exact hbad _ hs
  have cover : F.biUnion Node.cells ⊆ K.biUnion (fun M => (M.halo m).cells) := by
    apply biUnion_subset.mpr; intro S hs
    obtain ⟨M,hm,hTM⟩ := hcov _ (mem_image_of_mem _ hs)
    exact ((hnear S hs).trans (Node.halo_mono hTM m)).trans (subset_biUnion_of_mem (fun M : Node => (M.halo m).cells) hm)
  calc
    ∑ S ∈ F, S.side^2 = (F.biUnion Node.cells).card := by simp only [card_biUnion hd, Node.card_cells]
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ M ∈ K, (M.halo m).cells.card := card_biUnion_le
    _ ≤ ∑ M ∈ K, (2*m+1)^2 * M.side^2 := sum_le_sum fun M _ => M.card_halo_le m
    _ = (2*m+1)^2 * (K.biUnion Node.cells).card := by simp only [card_biUnion hdis,Node.card_cells,mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card bad)

/-- A side-`r/(2q)` tile inside `3S` is within `4q` of the whole leaf in
units of the *test tile's* side. -/
theorem reverse_halo {T S : Node} {q : ℕ} (h : T.cells ⊆ (S.halo 1).cells)
    (ratio : S.side = 2*q*T.side) : S.cells ⊆ (T.halo (4*q)).cells := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Node.fits_of_cells h
  have e : 4*q*T.side = 2*S.side := by rw [ratio]; ring
  simp only [Node.halo,Node.rect,Rect.square,one_mul] at h₁ h₂ h₃ h₄
  apply Rect.cells_subset <;> dsimp only [Node.halo,Node.rect,Rect.square] <;> rw [e] <;> omega

end E101.RankTree
