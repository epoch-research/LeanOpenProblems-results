import Submission.HN.PairCutGraph
import Submission.HN.RimPacking

/-! # The small-menu reduction

At four labels the only surviving graph with a cycle is a triangle with a
pendant edge. More generally every nontree root has a binary-covered rim:
for a triple the covering pair is the two spare labels, and for a fourfold
it is the spare and the common label of its two cuts. This makes the entire
set of nontree roots locally finite, independently of any meridian argument.
-/

open Set Metric Filter
open scoped Topology

namespace HN.Rim

/-- The labels of a fourfold with a triangle and one pendant edge after the cuts.
`hub` is the only surviving neighbor of `leaf`; `left`, `right`, and `hub`
span the surviving triangle. -/
structure TriangleLeafMenu (P : Paint) (p : ℂ) where
  leaf : Label
  hub : Label
  left : Label
  right : Label
  leaf_ne_hub : leaf ≠ hub
  leaf_ne_left : leaf ≠ left
  leaf_ne_right : leaf ≠ right
  hub_ne_left : hub ≠ left
  hub_ne_right : hub ≠ right
  left_ne_right : left ≠ right
  labels_eq : P.labels p = {leaf,hub,left,right}
  menu_eq : rootMenu P p = {{leaf,left},{leaf,right}}

private theorem exists_pair_other {E : Finset Label} (hE : E.card = 2) {a : Label} (ha : a ∈ E) :
    ∃ b, a ≠ b ∧ E = {a,b} := by
  obtain ⟨b,c,hbc,rfl⟩ := Finset.card_eq_two.mp hE
  rcases (show a = b ∨ a = c by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha)
    with rfl | rfl
  · exact ⟨c,hbc,rfl⟩
  · exact ⟨b,hbc.symm,Finset.pair_comm _ _⟩

/-- If an exact fourfold menu has two entries, they overlap and the surviving
edges are the resulting triangle with one leaf. -/
theorem triangleLeafMenu_of_card_two (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4)
    (hm : (rootMenuFinset P p).card = 2) : Nonempty (TriangleLeafMenu P p) := by
  obtain ⟨E,B,hEB,he⟩ := Finset.card_eq_two.mp hm
  have hM : rootMenu P p = {E,B} := by
    rw [← coe_rootMenuFinset P p, he, Finset.coe_insert, Finset.coe_singleton]
  have hE : E ∈ rootMenu P p := by simp [hM]
  have hB : B ∈ rootMenu P p := by simp [hM]
  obtain ⟨_,a,_,haE,haB,_,_⟩ := overlapping_menu_rim_cover P hp
    (fun u ↦ P.no_quintuple (site p u)) hM.le
  obtain ⟨b,hab,rfl⟩ := exists_pair_other hE.1 haE
  obtain ⟨c,hac,rfl⟩ := exists_pair_other hB.1 haB
  have hbc : b ≠ c := fun heq ↦ hEB (congrArg (fun z ↦ ({a,z} : Finset Label)) heq)
  have hABC : ({a,b,c} : Finset Label) ⊆ P.labels p := by
    have ha := hE.2.1 (Finset.mem_insert_self a {b})
    have hb := hE.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hc := hB.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    simp [Finset.insert_subset_iff, ha, hb, hc]
  have hCardABC : ({a,b,c} : Finset Label).card = 3 :=
    Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  have hRemain : ((P.labels p) \ {a,b,c}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hABC, hp, hCardABC]
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hRemain
  have hd' := Finset.mem_sdiff.mp (show d ∈ P.labels p \ {a,b,c} by simp [hd])
  have hne : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa using hd'.2
  have hABCd : ({a,d,b,c} : Finset Label) ⊆ P.labels p := by
    have hsub := Finset.insert_subset hd'.1 hABC
    simpa only [Finset.insert_comm d a] using hsub
  have hCardABCd : ({a,d,b,c} : Finset Label).card = 4 :=
    Finset.card_eq_four.mpr ⟨a,d,b,c,hne.1.symm,hab,hac,hne.2.1,hne.2.2,hbc,rfl⟩
  refine ⟨⟨a,d,b,c,hne.1.symm,hab,hac,hne.2.1,hne.2.2,hbc,?_,hM⟩⟩
  exact (Finset.eq_of_subset_of_card_le hABCd (hp.trans hCardABCd.symm).le).symm

/-- No other cycle shape can occur at a fourfold. -/
theorem fourfold_tree_or_triangleLeaf (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4) :
    (survivingGraph P p).IsTree ∨ Nonempty (TriangleLeafMenu P p) := by
  rcases card_rootMenu_of_four P hp with h | h
  · exact Or.inr (triangleLeafMenu_of_card_two P hp h)
  · exact Or.inl ((survivingGraph_isTree_iff_of_card_four P hp).mpr h)

theorem TriangleLeafMenu.adj_iff {P : Paint} {p : ℂ} (T : TriangleLeafMenu P p) (i j : P.labels p) :
    (survivingGraph P p).Adj i j ↔ i.val ≠ j.val ∧
      ((i.val ≠ T.leaf ∧ j.val ≠ T.leaf) ∨ i.val = T.hub ∨ j.val = T.hub) := by
  have hi : i.val ∈ ({T.leaf,T.hub,T.left,T.right} : Finset Label) := T.labels_eq ▸ i.property
  have hj : j.val ∈ ({T.leaf,T.hub,T.left,T.right} : Finset Label) := T.labels_eq ▸ j.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rw [survivingGraph_adj, T.menu_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine and_congr_right fun hne ↦ ?_
  have he (a b : Label) : ({i.val,j.val} : Finset Label) = {a,b} ↔
      (i.val = a ∧ j.val = b) ∨ (i.val = b ∧ j.val = a) := by
    constructor
    · exact pair_eq_cases hne
    · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
      · rw [ha,hb]
      · rw [ha,hb, Finset.pair_comm]
  simp only [he]
  have h₁ := T.leaf_ne_hub
  have h₂ := T.leaf_ne_left
  have h₃ := T.leaf_ne_right
  have h₄ := T.hub_ne_left
  have h₅ := T.hub_ne_right
  grind

/-- At any root with no cuts, the rim is covered by labels absent at the root. -/
theorem rim_cover_by_spares_of_empty_rootMenu (P : Paint) {p : ℂ} (hM : rootMenu P p = ∅) :
    ∀ a : Circle, ∃ i ∉ P.labels p, site p a ∈ P.F i := by
  let J := Finset.univ \ P.labels p
  let C := ⋃ i : J, P.F i
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i ↦ P.isClosed_F i
  have hs : generic P p ⊆ site p ⁻¹' C := by
    intro a ha
    by_contra hno
    have hsub : P.labels (site p a) ⊆ P.labels p := by
      intro i hi
      by_contra h
      have hiJ : i ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
      exact hno (mem_iUnion.mpr ⟨⟨i,hiJ⟩, (P.mem_labels _ _).1 hi⟩)
    have he : P.labels (site p a) ∈ rootMenu P p :=
      ⟨le_antisymm (generic_card_le_two P p ha) (card_ge_two_of_root_subset P hsub), hsub, a, rfl⟩
    rw [hM] at he
    exact he
  intro a
  have ha := ((hC.preimage (continuous_site p)).closure_subset_iff.mpr hs) (dense_generic P p a)
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  exact ⟨i.val,(Finset.mem_sdiff.mp i.property).2,hi⟩

/-- If the surviving graph is not a tree, a single pair of supports covers the whole rim. -/
theorem binaryRimCover_of_nontree (P : Paint) {p : ℂ} (hNT : ¬ (survivingGraph P p).IsTree) :
    ∃ i j : Label, p ∈ P.binaryRimCenters i j := by
  have hle := P.labels_card_le_four p
  have hgt : 2 < (P.labels p).card := by
    by_contra! h
    exact hNT (survivingGraph_isTree_of_card_le_two P h)
  have hcases : (P.labels p).card = 3 ∨ (P.labels p).card = 4 := by omega
  rcases hcases with h₃ | h₄
  · have hM : rootMenu P p = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (mt (survivingGraph_isTree_iff_of_card_three P h₃).2 hNT)
    have hcard : ((Finset.univ : Finset Label) \ P.labels p).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), h₃]
      decide
    obtain ⟨i,j,_,hI⟩ := Finset.card_eq_two.mp hcard
    refine ⟨i, j, P.mem_binaryRimCenters.mpr fun a ↦ ?_⟩
    obtain ⟨k,hk,hkF⟩ := rim_cover_by_spares_of_empty_rootMenu P hM a
    have hk' : k ∈ ({i,j} : Finset Label) := hI ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hk⟩
    rcases Finset.mem_insert.mp hk' with he | he
    · exact Or.inl (he ▸ hkF)
    · exact Or.inr (Finset.mem_singleton.mp he ▸ hkF)
  · obtain ⟨T⟩ := (fourfold_tree_or_triangleLeaf P h₄).resolve_left hNT
    obtain ⟨s,hs⟩ := labels_eq_erase_of_card_four P h₄
    refine ⟨s,T.leaf,P.mem_binaryRimCenters.2 (rim_cover_of_common_menu_label P hs ?_)⟩
    intro E he
    rw [T.menu_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> simp

/-- Potential cycle-bearing roots form a locally finite set. -/
theorem finite_nontree_survivingGraph_inter (P : Paint) {K : Set ℂ} (hK : IsCompact K) :
    {p : ℂ | p ∈ K ∧ ¬ (survivingGraph P p).IsTree}.Finite := by
  have hf : (⋃ i : Label × Label, K ∩ P.binaryRimCenters i.1 i.2).Finite :=
    Set.finite_iUnion fun i ↦ P.finite_binaryRimCenters_inter i.1 i.2 hK
  apply hf.subset
  rintro p ⟨hp,hNT⟩
  obtain ⟨i,j,hij⟩ := binaryRimCover_of_nontree P hNT
  exact mem_iUnion.mpr ⟨(i,j),hp,hij⟩

/-- Every point has a neighborhood in which only the point itself can be a nontree root. -/
theorem eventually_eq_of_nontree_survivingGraph (P : Paint) (p : ℂ) :
    ∀ᶠ q in 𝓝 p, ¬ (survivingGraph P q).IsTree → q = p := by
  let N := {q : ℂ | q ∈ closedBall p 1 ∧ ¬ (survivingGraph P q).IsTree}
  have hf : N.Finite := finite_nontree_survivingGraph_inter P (isCompact_closedBall _ _)
  have hn : IsClosed (N \ {p}) := (hf.subset sdiff_subset).isClosed
  have hp : p ∈ (N \ {p})ᶜ := fun h ↦ h.2 (mem_singleton p)
  filter_upwards [ball_mem_nhds p zero_lt_one, hn.isOpen_compl.mem_nhds hp] with q hq hqN hNT
  by_contra hne
  exact hqN ⟨⟨ball_subset_closedBall hq,hNT⟩,hne⟩

end HN.Rim
