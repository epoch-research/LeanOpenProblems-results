import Submission.EG.PeelingPass

/-! # The deterministic two-palette peel

Write `W = B ∪ C` and `A = V \ W`. Among unreserved edges meeting `A`,
close those avoiding `C` (types `AA, AB`) through `C`. The rest (type `AC`)
avoid `B`, so can be closed through `B`. Only unused reservations meeting `A`
are paid as single edges. -/

namespace EG
open Finset Selector Peeling

private theorem inside_mono_vertices {E : Ed} {U W : Vs} (h : U ⊆ W) :
    inside E U ⊆ inside E W := by
  intro e he
  obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp he
  exact adj_inside.mpr ⟨he,h hx,h hy⟩

/-- From edges meeting `A`, removing everything avoiding `C` leaves only `AC`. -/
private theorem remaining_on {V B C : Vs} {E N : Ed} (hon : On V E)
    (hN : N ⊆ E \ inside E (B ∪ C)) (hd : Disjoint B C) :
    On (V \ B) (N \ inside N (V \ C)) := by
  intro x y he
  obtain ⟨hn,hnC⟩ := mem_sdiff.mp he
  obtain ⟨hE,hnW⟩ := mem_sdiff.mp (hN hn)
  obtain ⟨hx,hy,hxy⟩ := hon x y hE
  have dx : x ∈ B → x ∉ C := fun h => disjoint_left.mp hd h
  have dy : y ∈ B → y ∉ C := fun h => disjoint_left.mp hd h
  simp only [adj_inside, mem_sdiff, mem_union, hn, hE, hx, hy, true_and] at hnC hnW ⊢
  tauto

/-- A layout suffices to isolate the vertices outside its two palettes. The
certificate covers exactly the complement of the recursive edge remainder. -/
theorem peel_of_layout {V : Vs} {E : Ed} (hon : On V E) (g : PeelLayout V E) :
    ∃ W ⊆ V, ∃ R ⊆ E, On W R ∧ Covers (E \ R) (10*V.card) ∧ 100*W.card ≤ 99*V.card := by
  let W := g.B ∪ g.C
  let SB := selectedEdges (V \ g.B) g.LB
  let SC := selectedEdges (V \ g.C) g.LC
  let S := SB ∪ SC
  let KB := inside E g.B
  let KC := inside E g.C
  let M := E \ inside E W -- edges meeting A
  let N := M \ S          -- unreserved edges meeting A
  let FC := inside N (V \ g.C)
  let FB := N \ FC
  have hN : N ⊆ M := sdiff_subset
  have hNE : N ⊆ E := hN.trans sdiff_subset
  have hFC : FC ⊆ N := filter_subset ..
  have hFB : FB ⊆ N := sdiff_subset
  have hNS : Disjoint N S := sdiff_disjoint
  have hNK : Disjoint N (KB ∪ KC) := sdiff_disjoint.mono hN
    (union_subset (inside_mono_vertices subset_union_left) (inside_mono_vertices subset_union_right))
  have hSK : Disjoint S (KB ∪ KC) := by
    apply disjoint_union_left.mpr
    refine ⟨g.spokes.first.disjoint_inside_palettes g.disj,?_⟩
    rw [union_comm KB KC]; exact g.spokes.second.disjoint_inside_palettes g.disj.symm
  -- The two base partitions see only their own pools, not any reserved edges.
  obtain ⟨TC,hFTC,hTC,hcovC⟩ := close_with_palette
    ((hon.mono Subset.rfl hNE).inside (V \ g.C)) g.spokes.second g.routeC
    (hNS.mono hFC subset_union_right)
  obtain ⟨TB,hFTB,hTB,hcovB⟩ := close_with_palette
    (remaining_on hon hN g.disj) g.spokes.first g.routeB (hNS.mono hFB subset_union_left)
  -- Compare the two passes in each of the three disjoint pools N, S, KB ∪ KC.
  have hbaseSpokes : Disjoint (FC ∪ SC) (FB ∪ SB) := glue_apart hNS hFC hFB
    subset_union_right subset_union_left disjoint_sdiff g.spokes.edge_disjoint.symm
  have hpools : Disjoint (FC ∪ SC ∪ KC) (FB ∪ SB ∪ KB) :=
    glue_apart (disjoint_union_left.mpr ⟨hNK,hSK⟩)
      (union_subset_union hFC subset_union_right) (union_subset_union hFB subset_union_left)
      subset_union_right subset_union_left hbaseSpokes (disjoint_inside_of_on (hon.inside g.C) g.disj.symm)
  let P := TC ∪ TB
  have hcovP : Covers P ((V \ g.C).card + (V \ g.B).card) :=
    hcovC.union hcovB (hpools.mono hTC hTB)
  have hPE : P ⊆ E := union_subset
    (hTC.trans (union_subset (union_subset (hFC.trans hNE) g.spokes.second.selectedEdges_subset)
      (filter_subset ..)))
    (hTB.trans (union_subset (union_subset (hFB.trans hNE) g.spokes.first.selectedEdges_subset)
      (filter_subset ..)))
  have hNP : N ⊆ P := by
    intro e he
    by_cases h : e ∈ FC
    · exact mem_union_left _ (hFTC h)
    · exact mem_union_right _ (hFTB (mem_sdiff.mpr ⟨he,h⟩))
  -- After the cycles, every unpaid edge meeting A is still in the reservation.
  let D := M \ P
  have hDS : D ⊆ S := by
    intro e he
    obtain ⟨hm,hn⟩ := mem_sdiff.mp he
    by_contra h
    exact hn (hNP (mem_sdiff.mpr ⟨hm,h⟩))
  have hDE : D ⊆ E := (show D ⊆ M from sdiff_subset).trans sdiff_subset
  let R := E \ (P ∪ D)
  have hRW : R ⊆ inside E W := by
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    by_contra hw
    have hnotP : e ∉ P := fun h => hn (mem_union_left _ h)
    exact hn (mem_union_right _ (show e ∈ D from mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hw⟩,hnotP⟩))
  refine ⟨W,union_subset g.Bsub g.Csub,R,sdiff_subset,(hon.inside W).mono Subset.rfl hRW,?_,g.saved⟩
  change Covers (E \ (E \ (P ∪ D))) _
  rw [Finset.sdiff_sdiff_eq_self (union_subset hPE hDE)]
  apply (hcovP.union (covers_singles D) disjoint_sdiff).mono
  have := (card_le_card hDS).trans g.spokes.card_le
  have : (V \ g.C).card ≤ V.card := card_le_card sdiff_subset
  have : (V \ g.B).card ≤ V.card := card_le_card sdiff_subset
  omega

/-- Orders zero and one need no layout: there are no edges to pay for. -/
theorem peel_of_card_le_one {V : Vs} {E : Ed} (hon : On V E) (hv : V.card ≤ 1) :
    ∃ W ⊆ V, ∃ R ⊆ E, On W R ∧ Covers (E \ R) (10*V.card) ∧ 100*W.card ≤ 99*V.card := by
  have he : E = ∅ := eq_empty_iff_forall_notMem.mpr fun e => by
    induction e using Sym2.inductionOn with | _ x y =>
    intro hm
    obtain ⟨hx,hy,hne⟩ := hon x y hm
    exact hne (card_le_one_iff.mp hv hx hy)
  subst E
  refine ⟨∅,empty_subset _,∅,Subset.rfl,by simp [On],?_,by simp⟩
  simpa using (covers_singles (∅ : Ed)).mono (show (∅ : Ed).card ≤ 10*V.card by simp)

end EG
