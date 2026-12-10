import Submission.TripleDefs

/-! # Localization to three retained packets

The support consists of the missing pair and the vertices of the three packets.
We pull families back along the increasing enumeration of this support. In particular,
missing triples in the local model correspond to *supported* gaps of the original family.
-/

namespace Erdos1020.Triples
open Finset Shift

/-- The four local comparisons, counting both pairs and gaps only on the retained support. -/
def restrictedOK {m : ℕ} (L C P : Family m) (W : Finset (Fin m)) : Prop :=
  let S := W ∪ P.biUnion id
  let l := L.filter (· ⊆ S)
  let g := (gaps C).filter (· ⊆ S)
  let p := (atWidth l P 1).card
  let h := (atWidth l P 2).card
  let a := (atWidth g P 1).card
  let b := (atWidth g P 2).card
  let c := (atWidth g P 3).card
  224*(p+h) ≤ 108*(a+b+c) ∧ 120*p+232*h ≤ 30*a+84*b+192*c ∧
    16*p+76*h ≤ 15*b+99*c ∧ 8*h ≤ 15*c

variable {m n s : ℕ}

/-- Pullback tests membership on the image edge, so no edge partially outside
    the image of the vertex embedding is retained. -/
private def pullFamily (f : Fin n ↪ Fin m) (F : Family m) : Family n :=
  univ.filter fun e => e.map f ∈ F

private lemma mem_pullFamily {f : Fin n ↪ Fin m} {F : Family m} {e : Finset (Fin n)} :
    e ∈ pullFamily f F ↔ e.map f ∈ F := by simp [pullFamily]

private lemma image_pullFamily (f : Fin n ↪ Fin m) (F : Family m) :
    (pullFamily f F).image (map f) = F.filter (· ⊆ univ.map f) := by
  ext b
  constructor
  · intro hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨mem_pullFamily.mp he, map_subset_map.mpr (subset_univ e)⟩
  · intro hb
    obtain ⟨hbF, hbS⟩ := mem_filter.mp hb
    obtain ⟨e, _, rfl⟩ := subset_map_iff.mp hbS
    exact mem_image.mpr ⟨e, mem_pullFamily.mpr hbF, rfl⟩

private lemma shifted_pullFamily (q : Fin n ↪o Fin m) {F : Family m} (hs : IsShifted F) :
    IsShifted (pullFamily q.toEmbedding F) := by
  intro e he i j hij hj hi
  apply mem_pullFamily.mpr
  rw [map_insert, map_erase]
  exact hs (mem_pullFamily.mp he) (q.strictMono hij) ((mem_map' _).mpr hj)
    (fun h => hi ((mem_map' _).mp h))

private lemma earlier_map (q : Fin n ↪o Fin m) {a w : Finset (Fin n)} (h : Earlier a w) :
    Earlier (a.map q.toEmbedding) (w.map q.toEmbedding) := by
  obtain ⟨i, j, u, v, hij, huv, rfl, rfl, hlex⟩ := h
  refine ⟨q i, q j, q u, q v, q.strictMono hij, q.strictMono huv, by simp, by simp, ?_⟩
  exact hlex.imp (fun h => q.strictMono h) (fun h => ⟨congrArg q h.1, q.strictMono h.2⟩)

variable {L C B P : Family m} {W : Finset (Fin m)}

private lemma support_card (hl : Layers L C s) (hp : Packets L C B W s) (hP : P ⊆ B)
    (h3 : P.card = 3) : (W ∪ P.biUnion id).card = 11 := by
  have hd := hp.apart.subset (coe_subset.mpr hP)
  have hW : Disjoint W (P.biUnion id) :=
    (disjoint_biUnion_right ..).mpr fun b hb => hp.avoid b (hP hb)
  calc
    _ = W.card + ∑ b ∈ P, (id b).card := by rw [card_union_of_disjoint hW, card_biUnion hd]
    _ = 2 + ∑ _b ∈ P, 3 := congrArg₂ (· + ·) hp.pair
      (sum_congr rfl fun b hb => hl.triples b (hp.old (hP hb)))
    _ = 11 := by simp [h3]

private lemma disjoint_remaining (hp : Packets L C B W s) (hP : P ⊆ B) {b : Finset (Fin m)}
    (hb : b ∈ B \ P) : Disjoint (W ∪ P.biUnion id) b := by
  obtain ⟨hbB, hbP⟩ := mem_sdiff.mp hb
  refine disjoint_union_left.mpr ⟨hp.avoid _ hbB, (disjoint_biUnion_left ..).mpr ?_⟩
  intro e he
  exact hp.apart (hP he) hbB (fun h => hbP (h ▸ he))

/-- A forbidden completion on the support would give a completion on all vertices:
    map its triples back and adjoin exactly the discarded old packets. -/
private lemma layers_pull (q : Fin n ↪o Fin m)
    (hq : univ.map q.toEmbedding = W ∪ P.biUnion id) (hl : Layers L C s)
    (hp : Packets L C B W s) (hP : P ⊆ B) :
    Layers (pullFamily q.toEmbedding L) (pullFamily q.toEmbedding C) P.card where
  pairs e he := by simpa only [card_map] using hl.pairs _ (mem_pullFamily.mp he)
  triples e he := by simpa only [card_map] using hl.triples _ (mem_pullFamily.mp he)
  shiftL := shifted_pullFamily q hl.shiftL
  shiftC := shifted_pullFamily q hl.shiftC
  extend a ha e hae hc := mem_pullFamily.mpr (hl.extend _ (mem_pullFamily.mp ha) _
    (map_subset_map.mpr hae) (by simpa only [card_map] using hc))
  block a ha M hM hc hd havoid := by
    let f := q.toEmbedding
    let N := M.image (map f)
    have outside (e : Finset (Fin n)) {b} (hb : b ∈ B \ P) : Disjoint (e.map f) b := by
      apply disjoint_of_subset_left (map_subset_map.mpr (subset_univ e))
      rw [show univ.map f = _ from hq]
      exact disjoint_remaining hp hP hb
    have hN : N ⊆ C := by
      intro b hb
      obtain ⟨e, he, rfl⟩ := mem_image.mp hb
      exact mem_pullFamily.mp (hM he)
    have apartN : (N : Set (Finset (Fin m))).PairwiseDisjoint id := by
      intro b hb c hc hne
      obtain ⟨e, he, rfl⟩ := mem_image.mp hb
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
      exact (disjoint_map f).mpr (hd he ht (fun h => hne (congrArg (map f) h)))
    have hsep : Disjoint N (B \ P) := by
      apply disjoint_left.mpr
      intro b hb hr
      obtain ⟨e, _, rfl⟩ := mem_image.mp hb
      have hempty := (disjoint_self_iff_empty _).mp (outside e hr)
      have hsize := hl.triples _ (hp.old (mem_sdiff.mp hr).1)
      simp [hempty] at hsize
    apply hl.block _ (mem_pullFamily.mp ha) (N ∪ (B \ P))
    · exact union_subset hN (sdiff_subset.trans hp.old)
    · rw [card_union_of_disjoint hsep, show N.card = M.card from
        card_image_of_injective _ (map_injective f), hc, Nat.add_comm,
        card_sdiff_add_card_eq_card hP, hp.size]
    · rw [coe_union]
      refine apartN.union (hp.apart.subset (coe_subset.mpr sdiff_subset)) ?_
      intro b hb c hc _
      obtain ⟨e, _, rfl⟩ := mem_image.mp hb
      exact outside e hc
    · intro b hb
      rcases mem_union.mp hb with hb | hb
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hb
        exact (disjoint_map f).mpr (havoid _ he)
      · exact outside a hb

private lemma map_vertices (f : Fin n ↪ Fin m) (Q : Family n) :
    (Q.biUnion id).map f = (Q.image (map f)).biUnion id := by
  simp only [map_eq_image, biUnion_image, image_biUnion, id_eq]

private lemma packets_pull (q : Fin n ↪o Fin m)
    (hq : univ.map q.toEmbedding = W ∪ P.biUnion id) {w : Finset (Fin n)}
    (hw : w.map q.toEmbedding = W)
    (hQ : (pullFamily q.toEmbedding P).image (map q.toEmbedding) = P)
    (hp : Packets L C B W s) (hP : P ⊆ B) :
    Packets (pullFamily q.toEmbedding L) (pullFamily q.toEmbedding C)
      (pullFamily q.toEmbedding P) w P.card where
  pair := by simpa only [← hw, card_map] using hp.pair
  missing h := hp.missing (hw ▸ mem_pullFamily.mp h)
  early a ha := mem_pullFamily.mpr (hp.early _ (hw ▸ earlier_map q ha))
  old _ he := mem_pullFamily.mpr (hp.old (hP (mem_pullFamily.mp he)))
  size := (card_image_of_injective _ (map_injective q.toEmbedding)).symm.trans (congrArg card hQ)
  apart := by
    intro a ha b hb hab
    exact (disjoint_map _).mp (hp.apart (hP (mem_pullFamily.mp ha)) (hP (mem_pullFamily.mp hb))
      ((map_injective q.toEmbedding).ne hab))
  avoid b hb := (disjoint_map _).mp (by rw [hw]; exact hp.avoid _ (hP (mem_pullFamily.mp hb)))
  cover := by
    apply map_injective q.toEmbedding
    rw [map_union, hw, hq, map_vertices, hQ]

/-- On a supported edge the discarded packets contribute nothing to the width. -/
theorem width_on_packet_support (hp : Packets L C B W s) (hP : P ⊆ B) {e : Finset (Fin m)}
    (he : e ⊆ W ∪ P.biUnion id) : width P e = width B e := by
  unfold width
  congr 1
  ext b
  simp only [mem_filter]
  refine ⟨fun hb => ⟨hP hb.1, hb.2⟩, fun hb => ⟨?_, hb.2⟩⟩
  by_contra hbP
  exact hb.2 (disjoint_of_subset_right he (disjoint_remaining hp hP (mem_sdiff.mpr ⟨hb.1, hbP⟩)).symm)

private lemma width_image_map (f : Fin n ↪ Fin m) (Q : Family n) (e : Finset (Fin n)) :
    width (Q.image (map f)) (e.map f) = width Q e := by
  simp only [width, filter_image, disjoint_map, card_image_of_injective _ (map_injective f)]

private lemma card_atWidth_pull (f : Fin n ↪ Fin m) (F : Family m) {Q : Family n}
    (hQ : Q.image (map f) = P) (i : ℕ) :
    (atWidth (pullFamily f F) Q i).card = (atWidth (F.filter (· ⊆ univ.map f)) P i).card := by
  have hw (e : Finset (Fin n)) : width P (e.map f) = width Q e := by rw [← hQ, width_image_map]
  simp only [atWidth, ← image_pullFamily f F, filter_image, hw,
    card_image_of_injective _ (map_injective f)]

private lemma gaps_pull (f : Fin n ↪ Fin m) (C : Family m) :
    gaps (pullFamily f C) = pullFamily f (gaps C) := by
  ext e
  simp only [gaps, mem_sdiff, Trace.mem_layer, mem_pullFamily, card_map]

/-- Apply the eleven-vertex certificate in the induced order on the retained support. -/
theorem packet_localize {m s : ℕ} (L C B : Family m) (W : Finset (Fin m))
    (hl : Layers L C s) (hp : Packets L C B W s) (P : Family m) (hP : P ⊆ B) (h3 : P.card = 3)
    (cert : ∀ (ll cc bb : Family 11) (ww : Finset (Fin 11)),
      Layers ll cc 3 → Packets ll cc bb ww 3 → LocalOK ll cc bb) : restrictedOK L C P W := by
  let S := W ∪ P.biUnion id
  -- The order isomorphism Fin 11 ≃o S followed by the inclusion of S.
  let q : Fin 11 ↪o Fin m := S.orderEmbOfFin (support_card hl hp hP h3)
  have hq : univ.map q.toEmbedding = S := S.map_orderEmbOfFin_univ _
  have hW : W ⊆ univ.map q.toEmbedding := by rw [hq]; exact subset_union_left
  obtain ⟨w, _, hw⟩ := subset_map_iff.mp hW
  have hQ : (pullFamily q.toEmbedding P).image (map q.toEmbedding) = P := by
    rw [image_pullFamily, hq]
    exact filter_true_of_mem fun b hb => (subset_biUnion_of_mem id hb).trans subset_union_right
  have hl' := layers_pull q hq hl hp hP
  have hp' := packets_pull q hq hw.symm hQ hp hP
  rw [h3] at hl' hp'
  have counts (F : Family m) (i : ℕ) :
      (atWidth (pullFamily q.toEmbedding F) (pullFamily q.toEmbedding P) i).card =
        (atWidth (F.filter (· ⊆ S)) P i).card := by
    simpa only [hq] using card_atWidth_pull q.toEmbedding F hQ i
  simpa only [LocalOK, restrictedOK, gaps_pull, counts] using cert _ _ _ w hl' hp'

end Erdos1020.Triples
