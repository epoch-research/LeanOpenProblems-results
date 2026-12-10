import Submission.EG.RobustTools

/-! Fixed-cut matching witnesses. We use one maximal matching in each of a
family of edge-disjoint robust lanes, so degrees never have to be bounded in
the original graph. -/
namespace EG.Palette
open Finset
noncomputable section

abbrev Pairs := Finset (ℕ × ℕ)

def vol (V X : Vs) := min X.card (V \ X).card

structure Witness (V X : Vs) (E : Ed) (M : Pairs) : Prop where
  edge : ∀ p ∈ M, p.1 ∈ X ∧ p.2 ∈ V \ X ∧ s(p.1,p.2) ∈ E
  left : (M : Set (ℕ × ℕ)).InjOn Prod.fst
  right : (M : Set (ℕ × ℕ)).InjOn Prod.snd

private theorem extend_side {V A W : Vs} {E : Ed} {b : ℕ} (hr : Robust V E b 1)
    (hA : A ⊆ V) (hhalf : 2*A.card ≤ V.card) (hW : W ⊆ V)
    (hsize : (b+1)*W.card < A.card) :
    ∃ x ∈ A \ W, ∃ y ∈ (V \ A) \ W, s(x,y) ∈ E := by
  have hcard := card_le_card_sdiff_add_card (s := A) (t := W)
  have hz : b*W.card < (A \ W).card := by rw [Nat.add_mul,one_mul] at hsize; omega
  have hle : (A \ W).card ≤ A.card := card_le_card sdiff_subset
  have hforbid : W ⊆ V \ (A \ W) := by intro x hx; simp [hW hx,hx]
  have h := hr (A \ W) (sdiff_subset.trans hA) (by omega) (by omega) W hforbid hz
  have hp : 0 < (cross E (A \ W) (V \ (A \ W ∪ W))).card := by omega
  obtain ⟨e,he⟩ := card_pos.mp hp
  obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp he
  refine ⟨x,hx,y,?_,he⟩
  simp only [mem_sdiff, mem_union] at hy ⊢
  tauto

theorem exists_witness {V X : Vs} {E : Ed} {b : ℕ} (hX : X ⊆ V) (hb : 0 < b)
    (hr : Robust V E b 1) : ∃ M, Witness V X E M ∧ vol V X ≤ 4*b*M.card := by
  classical
  let C := ((X ×ˢ (V \ X)).powerset).filter (Witness V X E)
  have h0 : Witness V X E ∅ := ⟨by simp, by simp, by simp⟩
  obtain ⟨M,hMC,hmax⟩ := C.exists_max_image card ⟨∅,by simp [C,h0]⟩
  have hM := (mem_filter.mp hMC).2
  refine ⟨M,hM,?_⟩
  by_contra! hlt
  let W := M.image Prod.fst ∪ M.image Prod.snd
  have hW : W ⊆ V := by
    intro x hx
    rcases mem_union.mp hx with hl | hr
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      exact hX (hM.edge p hp).1
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
      exact (mem_sdiff.mp (hM.edge p hp).2.1).1
  have hcard : W.card ≤ 2*M.card := by
    have h1 : (M.image Prod.fst).card ≤ M.card := card_image_le
    have h2 : (M.image Prod.snd).card ≤ M.card := card_image_le
    exact (card_union_le ..).trans (by omega)
  have hw : (b+1)*W.card < vol V X := calc
    _ ≤ (b+1)*(2*M.card) := Nat.mul_le_mul_left _ hcard
    _ ≤ 4*b*M.card := by nlinarith only [Nat.mul_le_mul_right M.card (show 1 ≤ b by omega)]
    _ < _ := hlt
  have hd := card_sdiff_of_subset hX
  have hxv := card_le_card hX
  have hh : ∃ x ∈ X \ W, ∃ y ∈ (V \ X) \ W, s(x,y) ∈ E := by
    by_cases h : 2*X.card ≤ V.card
    · exact extend_side hr hX h hW (hw.trans_le (min_le_left ..))
    · obtain ⟨y,hy,x,hx,he⟩ := extend_side hr (A := V \ X) sdiff_subset (by omega) hW
          (hw.trans_le (min_le_right ..))
      have hx' : x ∈ X \ W := by simpa only [Finset.sdiff_sdiff_eq_self hX] using hx
      exact ⟨x,hx',y,hy,Sym2.eq_swap ▸ he⟩
  obtain ⟨x,hx,y,hy,he⟩ := hh
  have hl (p) (hp : p ∈ M) : x ≠ p.1 := fun h => (mem_sdiff.mp hx).2
    (mem_union_left _ (h ▸ mem_image_of_mem Prod.fst hp))
  have hr' (p) (hp : p ∈ M) : y ≠ p.2 := fun h => (mem_sdiff.mp hy).2
    (mem_union_right _ (h ▸ mem_image_of_mem Prod.snd hp))
  have hn : (x,y) ∉ M := fun hm => hl _ hm rfl
  have hin : Witness V X E (insert (x,y) M) := by
    refine ⟨?_,?_,?_⟩
    · intro p hp; rcases mem_insert.mp hp with rfl | hm
      · exact ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1,he⟩
      · exact hM.edge p hm
    · intro a ha c hc hac
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with rfl | hc
      · rfl
      · exact (hl _ hc hac).elim
      · exact (hl _ ha hac.symm).elim
      · exact hM.left ha hc hac
    · intro a ha c hc hac
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with rfl | hc
      · rfl
      · exact (hr' _ hc hac).elim
      · exact (hr' _ ha hac.symm).elim
      · exact hM.right ha hc hac
  have hh := hmax (insert (x,y) M) (mem_filter.mpr ⟨mem_powerset.mpr
    (fun p hp => mem_product.mpr ⟨(hin.edge p hp).1,(hin.edge p hp).2.1⟩),hin⟩)
  simp [card_insert_of_notMem hn] at hh

def retained (M : Pairs) (H : Vs) : Pairs := M.filter fun p => p.1 ∈ H ∧ p.2 ∈ H

/-- Ordered incidences across disjoint sides represent distinct physical edges. -/
theorem pair_edge_inj {U T : Vs} {P : Pairs} (h : Disjoint U T)
    (hp : ∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ T) : (P : Set (ℕ × ℕ)).InjOn (fun p => s(p.1,p.2)) := by
  intro a ha c hc he
  rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩ | ⟨h1,_⟩
  · exact Prod.ext h1 h2
  · exact (disjoint_left.mp h (hp a ha).1 (h1 ▸ (hp c hc).2)).elim

/-- A sampled matching edge not counted by the requested cut has a wrong-side
left endpoint, a wrong-side right endpoint, or a forbidden endpoint. -/
theorem Witness.compare {V X H S Z : Vs} {M : Pairs} {E : Ed} (h : Witness V X E M)
    (T : Vs) (ht : T = H \ (S ∪ Z)) :
    (retained M H).card ≤ (cross (inside E H) S T).card +
      ((S \ X).card + (T ∩ X).card + 2*Z.card) := by
  classical
  let R := retained M H
  let L := R.filter fun p => p.1 ∉ S
  let U := (R \ L).filter fun p => p.2 ∉ T
  let G := (R \ L) \ U
  have hL : L.card ≤ (T ∩ X ∪ Z).card := by
    apply card_le_card_of_injOn Prod.fst _ (h.left.mono (show L ⊆ M from
      (filter_subset ..).trans (filter_subset ..)))
    intro p hp
    obtain ⟨hR,hn⟩ := mem_filter.mp hp
    obtain ⟨hm,hH,_⟩ := mem_filter.mp hR
    have := (h.edge p hm).1
    simp only [mem_coe,ht, mem_union,mem_inter,mem_sdiff]; tauto
  have hU : U.card ≤ (S \ X ∪ Z).card := by
    apply card_le_card_of_injOn Prod.snd _ (h.right.mono (show U ⊆ M from
      (filter_subset ..).trans (sdiff_subset.trans (filter_subset ..))))
    intro p hp
    obtain ⟨hq,hn⟩ := mem_filter.mp hp
    obtain ⟨hm,_,hH⟩ := mem_filter.mp (mem_sdiff.mp hq).1
    have := (mem_sdiff.mp (h.edge p hm).2.1).2
    simp only [mem_coe,ht,mem_sdiff,mem_union] at hn ⊢; tauto
  have sides (p) (hp : p ∈ G) : p.1 ∈ S ∧ p.2 ∈ T := by
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hr,hl⟩ := mem_sdiff.mp hq
    simp only [L,mem_filter,hr,true_and,not_not] at hl
    simp only [U,mem_filter,hq,true_and,not_not] at hn
    exact ⟨hl,hn⟩
  have hG : G.card ≤ (cross (inside E H) S T).card := by
    apply card_le_card_of_injOn (fun p => s(p.1,p.2)) _ (pair_edge_inj (by
      rw [ht]; exact disjoint_left.mpr fun x hx h' => (mem_sdiff.mp h').2 (mem_union_left _ hx)) sides)
    intro p hp
    obtain ⟨hm,h1,h2⟩ := mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1
    exact adj_cross.mpr ⟨adj_inside.mpr ⟨(h.edge p hm).2.2,h1,h2⟩,Or.inl (sides p hp)⟩
  have h1 := card_le_card_sdiff_add_card (s := R) (t := L)
  have h2 := card_le_card_sdiff_add_card (s := R \ L) (t := U)
  change R.card ≤ _
  change (R \ L).card ≤ G.card + U.card at h2
  linarith only [h1,h2,hG,hU.trans (card_union_le ..),hL.trans (card_union_le ..)]

end
end EG.Palette
