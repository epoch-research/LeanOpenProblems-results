import Submission.E713.CleanPacking

/-! # Extract separated two-fan rooms from a packing

Use maximality on the *union* of the two vertex sets, never requiring the two
fans at the same mark to be disjoint from one another. Outside the union of
all selected rooms there remains at most one packed fan per mark.
-/
namespace E713.Pack.Clean
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

abbrev Duo (G : SimpleGraph V) := Blocker G × Blocker G

noncomputable def room (d : Duo G) : Finset V := vertices G d.1.fan ∪ vertices G d.2.fan

private theorem key_mem (d : Duo G) : d.1.a ∈ room d := mem_union_left _ (mem_insert_self ..)

private theorem room_card (d : Duo G) : (room d).card ≤ 40 :=
  (card_union_le ..).trans (Nat.add_le_add (vertices_card G _) (vertices_card G _))

private theorem pair_stock (d : Duo G) (ha : d.1.a = d.2.a) (hc : d.1.c ≠ d.2.c) :
    Stock G d.1.a (room d) := by
  intro b
  by_cases hb : b = d.1.c
  · rw [ha]; exact ⟨_,hb.trans_ne hc,d.2.fan,subset_union_right⟩
  · exact ⟨_,hb,d.1.fan,subset_union_left⟩

noncomputable def twins (P : Finset (Blocker G)) : Finset (Duo G) :=
  (P ×ˢ P).filter fun d => d.1.a = d.2.a ∧ d.1.c ≠ d.2.c

variable [Fintype V]

/-- All but at most `R²` copies meet the selected rooms, and these rooms are
charged at most 40 times the maximum degree per room. -/
private theorem cover_count {R K : ℕ} (win : Window G R K) {P : Finset (Blocker G)}
    (dis : (P : Set (Blocker G)).PairwiseDisjoint Blocker.edges) {D : Finset (Duo G)}
    (hit : ∀ d ∈ twins P, ∃ e ∈ D, ¬ Disjoint (room d) (room e)) :
    P.card ≤ R^2 + D.card * 40 * (K*R) := by
  let U := D.biUnion room
  let rest := P.filter fun f => Disjoint (vertices G f.fan) U
  have small : rest.card ≤ Fintype.card V := by
    rw [← card_univ]
    refine card_le_card_of_injOn Blocker.a (fun _ _ => mem_univ _) ?_
    intro f hf g hg hm
    obtain ⟨hfP,hfU⟩ := mem_filter.mp hf
    obtain ⟨hgP,hgU⟩ := mem_filter.mp hg
    by_contra ne
    have hc : f.c ≠ g.c := by
      intro he
      exact disjoint_left.mp (dis hfP hgP ne) f.center_mem (by rw [hm,he]; exact g.center_mem)
    obtain ⟨d,hd,clash⟩ := hit (f,g) (mem_filter.mpr ⟨mem_product.mpr ⟨hfP,hgP⟩,hm,hc⟩)
    exact clash (disjoint_of_subset_right (subset_biUnion_of_mem room hd) (disjoint_union_left.mpr ⟨hfU,hgU⟩))
  let uses (z : V) := P.filter fun f => z ∈ vertices G f.fan
  have cover : P ⊆ rest ∪ U.biUnion uses := by
    intro f hf
    by_cases h : Disjoint (vertices G f.fan) U
    · exact mem_union_left _ (mem_filter.mpr ⟨hf,h⟩)
    obtain ⟨z,hz,hU⟩ := not_disjoint_iff.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,hU,mem_filter.mpr ⟨hf,hz⟩⟩)
  have size : U.card ≤ D.card*40 := card_biUnion_le.trans (by
    simpa using sum_le_sum (s := D) (fun d _ => room_card d))
  have occ : (U.biUnion uses).card ≤ U.card*(K*R) := card_biUnion_le.trans (by
    simpa [uses] using sum_le_sum (s := U) (fun z _ => (packed_load dis z).trans (win.max_deg z)))
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add
    (small.trans win.card_le) (occ.trans (Nat.mul_le_mul_right _ size))))

/-- The size of a marked packing is controlled by the number of separated
marks; every selected mark contributes a quadratic number of certifications. -/
theorem clusters_of_packing {R K J : ℕ} (win : Window G R K) (hR : 160*J*K ≤ R)
    {P : Finset (Blocker G)} (dis : (P : Set (Blocker G)).PairwiseDisjoint Blocker.edges)
    (marked : ∀ f ∈ P, f.a ∈ heavy G R J) : ∃ cl : Clusters G,
    P.card ≤ R^2 + cl.marks.card * 40 * (K*R) ∧
    cl.marks.card * R^2 ≤ (2*J) * cl.total G := by
  obtain ⟨D,sub,apart,hit⟩ := maximal_disjoint (twins P) room (fun d _ => ⟨_,key_mem d⟩)
  let key (d : Duo G) := d.1.a
  let S := D.image key
  have inj : Set.InjOn key D := by
    intro d hd e he h
    by_contra hn
    apply disjoint_left.mp (apart hd he hn) (key_mem d)
    change key d ∈ room e; rw [h]; exact key_mem e
  let Q (a : V) := (D.filter fun d => key d = a).biUnion room
  have eqQ (d : Duo G) (hd : d ∈ D) : Q (key d) = room d := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨e,he,hzR⟩ := mem_biUnion.mp hz
      obtain ⟨hD,hkey⟩ := mem_filter.mp he
      exact (inj hD hd hkey) ▸ hzR
    · exact subset_biUnion_of_mem _ (mem_filter.mpr ⟨hd,rfl⟩)
  have mem (a : V) (ha : a ∈ S) : a ∈ Q a := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    rw [eqQ _ hd]; exact key_mem d
  have sep (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) (hn : a ≠ b) : Disjoint (Q a) (Q b) := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    rw [eqQ _ hd, eqQ _ he]; exact apart hd he (fun h => hn (congrArg key h))
  have stock (a : V) (ha : a ∈ S) : Stock G a (Q a) := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    rw [eqQ _ hd]
    obtain ⟨_,hm,hc⟩ := mem_filter.mp (sub hd)
    exact pair_stock d hm hc
  refine ⟨certificates G S Q mem sep stock,?_,?_⟩
  · change P.card ≤ R^2 + S.card * 40 * (K*R)
    rw [show S.card = D.card from card_image_of_injOn inj]
    exact cover_count win dis hit
  · change S.card * R^2 ≤ (2*J) * ∑ a ∈ S, (retained G a (Q a)).card
    have mass (a : V) (ha : a ∈ S) : R^2 ≤ (2*J) * (retained G a (Q a)).card := by
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
      rw [eqQ _ hd]
      exact retained_mass G win hR (marked _ (mem_product.mp (mem_filter.mp (sub hd)).1).1) (room_card d)
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] using sum_le_sum mass

end E713.Pack.Clean
