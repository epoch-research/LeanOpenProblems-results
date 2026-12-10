import Submission.EG184.Pure184Pattern

/-! The full ordinary-edge inventory of the batch. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Pure184
variable {V : Type*} [Fintype V] {g : ℕ}

abbrev nPal (n g r : ℕ) := g^2*(2*r+1) + g*(2*r+1) + n

theorem make_patterns (F : SimpleGraph V) (f : V → Fin g) (r B : ℕ) (hB : 0 < B) :
    ∃ (N : ℕ) (P : Fin N → Pattern V) (E : Fin N → Finset (Sym2 V)) (L : Finset (Sym2 V)),
      (∀ i, (P i).Fits f (hot F r) (E i) (6*B)) ∧ Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧
      (∀ i, E i ⊆ F.edgeFinset) ∧ (F.edgeFinset ⊆ (Finset.univ.biUnion E) ∪ L) ∧
      N ≤ F.edgeFinset.card/B + nPal (Fintype.card V) g r ∧
      L.card ≤ (hot F r).card^2+(hot F r).card*g+2*nPal (Fintype.card V) g r := by
  classical
  obtain ⟨T,L,good,sep,cov,hL⟩ := extract_tiles f (hot F r) F.edgeFinset (fun x y he ↦ ((mem_edgeFinset.mp he : F.Adj x y)).ne)
  letI : DecidableEq T := Classical.decEq _
  have sub : T.biUnion Tile.edges ⊆ F.edgeFinset := cov ▸ Finset.subset_union_left
  have small : T.card ≤ F.edgeFinset.card := card_by_witness T _ Tile.edges sep (by
    intro t ht; obtain ⟨e,he⟩ := t.edges_nonempty; exact ⟨e,he,sub (Finset.mem_biUnion.mpr ⟨t,ht,he⟩)⟩)
  obtain ⟨col,hkey,hcol⟩ := color_tiles F f r T good sep sub
  obtain ⟨D,L',dis,cover,property,hl',hd⟩ := colored_chunks col hB
  rw [card_palette] at hl' hd
  let stock (U : Finset T) := U.biUnion fun t : T ↦ t.val.edges
  have fits (U : D) : ∃ P : Pattern V, P.Fits f (hot F r) (stock U.val) (6*B) := by
    obtain ⟨⟨pos,even,cap⟩,c,hc⟩ := property U U.prop
    obtain ⟨P,hP⟩ := pattern_of_chunk U.val Subtype.val f (hot F r) pos even (fun a _ ↦ good a a.prop)
      ⟨c.1,fun a ha ↦ (hkey a).symm.trans (congrArg Sigma.fst (hc a ha))⟩
      (fun a ha b hb hn ↦ hcol a b hn ((hc a ha).trans (hc b hb).symm))
    exact ⟨P,{ hP with cap := hP.cap.trans (by omega) }⟩
  choose p hp using fits
  let J := D.equivFin.symm
  refine ⟨D.card,fun i ↦ p (J i),fun i ↦ stock (J i),L ∪ stock L',fun i ↦ hp (J i),?_,?_,?_,?_,?_⟩
  · intro i j hn
    apply Finset.disjoint_left.mpr; intro e he he'
    obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨b,hb,he'⟩ := Finset.mem_biUnion.mp he'
    have ne : (J i).val ≠ (J j).val := fun h ↦ hn (J.injective (Subtype.ext h))
    have ne' : a ≠ b := fun h ↦ Finset.disjoint_left.mp (dis (J i).prop (J j).prop ne) ha (h ▸ hb)
    exact Finset.disjoint_left.mp (sep a.prop b.prop (fun h ↦ ne' (Subtype.ext h))) he he'
  · intro i e he; obtain ⟨a,_,he⟩ := Finset.mem_biUnion.mp he
    exact sub (Finset.mem_biUnion.mpr ⟨a,a.prop,he⟩)
  · intro e he; rw [←cov] at he
    rcases Finset.mem_union.mp he with ht|hl
    · obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp ht
      let a : T := ⟨t,ht⟩
      have ha := (Finset.eq_univ_iff_forall.mp cover) a
      rcases Finset.mem_union.mp ha with hm|hm
      · obtain ⟨U,hU,ha⟩ := Finset.mem_biUnion.mp hm
        let i := D.equivFin ⟨U,hU⟩
        have hu : (J i).val = U := by simp [i,J]
        apply Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩)
        exact Finset.mem_biUnion.mpr ⟨a,hu ▸ ha,he⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,hm,he⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hl)
  · exact hd.trans (Nat.add_le_add_right (Nat.div_le_div_right ((Fintype.card_coe T).le.trans small)) _)
  · have h : (stock L').card ≤ 2*L'.card := Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (fun t _ ↦ Tile.card_edges_le t.val)).trans_eq (by simp [mul_comm]))
    exact (Finset.card_union_le ..).trans (Nat.add_le_add hL (h.trans (Nat.mul_le_mul_left 2 hl')))

end EG184Work.Pure184
