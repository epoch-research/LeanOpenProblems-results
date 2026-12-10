import Submission.RichDefs

/-!
# Gluing two layers through disjoint pools

`EG.Rich.glueTwoPools` uses each layer closure once. Data edges exclude the inside
of the *union* of the pools: in particular, an edge between the pools need not go
into either data layer. The reserve edges, even those between the pools, are all
accounted for, either by a layer or by singleton pieces. Only edges internal to the
union may remain. `glueTwoPools_of_disjoint` also supplies each closure with proof
that its data avoid both reserves and both routing edge sets.
-/

namespace EG.Rich
open Finset

variable {V : Type*}

private theorem part_add {A B : Multiset (Sym2 V)} {a b : ℕ}
    (ha : Part A a) (hb : Part B b) : Part (A + B) (a + b) := by
  obtain ⟨p, hp, ep, lp⟩ := ha
  obtain ⟨q, hq, eq, lq⟩ := hb
  refine ⟨p ++ q, fun l hl ↦ (List.mem_append.mp hl).elim (hp l) (hq l), ?_, ?_⟩
  · rw [List.flatMap_append, ← Multiset.coe_add, ep, eq]
  · simpa only [List.length_append] using Nat.add_le_add lp lq

private theorem part_single {e : Sym2 V} (he : ¬ e.IsDiag) : Part {e} 1 := by
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨[[x, y]], ?_, rfl, le_rfl⟩
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact Or.inl ⟨x, y, rfl, fun h ↦ he (Sym2.mk_isDiag_iff.mpr h)⟩

variable [DecidableEq V]

private theorem part_singles_of_on {S : Finset V} {E : Finset (Sym2 V)} (h : On S E) :
    Part E.val E.card := by
  induction E using Finset.induction_on with
  | empty => exact ⟨[], by simp, rfl, le_rfl⟩
  | @insert e E he ih =>
    rw [insert_val_of_notMem he, ← Multiset.singleton_add, card_insert_of_notMem he, Nat.add_comm]
    exact part_add (part_single (h e (mem_insert_self ..)).1)
      (ih fun f hf ↦ h f (mem_insert_of_mem hf))

private theorem union_val_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← disjUnion_eq_union s t h, disjUnion_val]

private theorem val_add_sdiff {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    s.val + (t \ s).val = t.val := by
  rw [sdiff_val, add_tsub_cancel_of_le (val_le_iff.mpr h)]

variable {S B B0 B1 : Finset V} {E Q0 Q1 : Finset (Sym2 V)}

private theorem on_of_subset_inner {T : Finset (Sym2 V)} (hE : On S E) (h : T ⊆ inner E B) :
    On B T := by
  intro e he
  obtain ⟨heE, heB⟩ := mem_filter.mp (h he)
  exact ⟨(hE e heE).1, fun v hv ↦ heB (Sym2.mem_toFinset.mpr hv)⟩

private theorem inner_mono_vertices {C : Finset V} (h : B ⊆ C) : inner E B ⊆ inner E C := by
  intro e he
  obtain ⟨heE, heB⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨heE, heB.trans h⟩

private theorem disjoint_inner (hB : Disjoint B0 B1) : Disjoint (inner E B0) (inner E B1) := by
  refine disjoint_left.mpr fun e h0 h1 ↦ ?_
  have hv := Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)
  exact disjoint_left.mp hB ((mem_filter.mp h0).2 hv) ((mem_filter.mp h1).2 hv)

/-- A reserve entering its own pool from outside is internal to neither pool.
This gives the reserve versus route disjointness input to `glueTwoPools`, without
excluding reserve edges that join the two pools. -/
theorem reserves_disjoint_inner_of_crossing (hB : Disjoint B0 B1)
    (cross0 : ∀ e ∈ Q0, ∃ x ∉ B0, ∃ y ∈ B0, e = s(x, y))
    (cross1 : ∀ e ∈ Q1, ∃ x ∉ B1, ∃ y ∈ B1, e = s(x, y)) :
    Disjoint (Q0 ∪ Q1) (inner E B0 ∪ inner E B1) := by
  have aux {A C : Finset V} (hAC : Disjoint A C) {e : Sym2 V}
      (he : ∃ x ∉ A, ∃ y ∈ A, e = s(x, y)) : e ∉ inner E A ∧ e ∉ inner E C := by
    obtain ⟨x, hx, y, hy, rfl⟩ := he
    have hx' := Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)
    have hy' := Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y)
    exact ⟨fun h ↦ hx ((mem_filter.mp h).2 hx'),
      fun h ↦ disjoint_left.mp hAC hy ((mem_filter.mp h).2 hy')⟩
  refine disjoint_left.mpr fun e he h ↦ ?_
  rcases mem_union.mp he with he | he
  · obtain ⟨ha, hb⟩ := aux hB (cross0 e he)
    exact (mem_union.mp h).elim ha hb
  · obtain ⟨hb, ha⟩ := aux hB.symm (cross1 e he)
    exact (mem_union.mp h).elim ha hb

/-- With only two endpoints, an edge that leaves the union avoids at least one pool. -/
private theorem avoids_one {e : Sym2 V} (hB : Disjoint B0 B1) (hs : e.toFinset ⊆ S)
    (hout : ¬ e.toFinset ⊆ B0 ∪ B1) : e.toFinset ⊆ S \ B0 ∨ e.toFinset ⊆ S \ B1 := by
  induction e using Sym2.ind with
  | h x y =>
    have hx : x ∈ B0 → x ∉ B1 := fun h ↦ disjoint_left.mp hB h
    have hy : y ∈ B0 → y ∉ B1 := fun h ↦ disjoint_left.mp hB h
    simp only [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff, mem_union,
      mem_sdiff] at hs hout ⊢
    tauto

private theorem split_data {T : Finset (Sym2 V)} (hT : On S T) (hB : Disjoint B0 B1)
    (hout : ∀ e ∈ T, ¬ e.toFinset ⊆ B0 ∪ B1) :
    ∃ D0 ⊆ T, ∃ D1 ⊆ T, On (S \ B0) D0 ∧ On (S \ B1) D1 ∧ D0.val + D1.val = T.val := by
  let D0 := inner T (S \ B0)
  have h0 : D0 ⊆ T := filter_subset _ _
  refine ⟨D0, h0, T \ D0, sdiff_subset, on_of_subset_inner hT Subset.rfl, ?_, val_add_sdiff h0⟩
  apply on_of_subset_inner hT
  intro e he
  obtain ⟨heT, he0⟩ := mem_sdiff.mp he
  have hs : e.toFinset ⊆ S := fun _ hv ↦ (hT e heT).2 _ (Sym2.mem_toFinset.mp hv)
  refine mem_filter.mpr ⟨heT, (avoids_one hB hs (hout e heT)).resolve_left ?_⟩
  exact fun h ↦ he0 (mem_filter.mpr ⟨heT, h⟩)

variable {r : ℕ}
variable (hE : On S E) (hB : Disjoint B0 B1) (hQ0 : Q0 ⊆ E) (hQ1 : Q1 ⊆ E)
  (hQQ : Disjoint Q0 Q1) (hQI : Disjoint (Q0 ∪ Q1) (inner E B0 ∪ inner E B1))
  (hc0 : Q0.card ≤ r * S.card) (hc1 : Q1.card ≤ r * S.card)

include hE hB hQ0 hQ1 hQQ hQI hc0 hc1

/-- Glue two closure callbacks. A callback may require proof that the data use
neither the reserves nor the routing edges of either layer. -/
theorem glueTwoPools_of_disjoint
    (close0 : ∀ D ⊆ E, On (S \ B0) D → Disjoint D (Q0 ∪ Q1) →
      Disjoint D (inner E B0 ∪ inner E B1) →
      ∃ U ⊆ Q0, ∃ W ⊆ inner E B0, Part (D.val + U.val + W.val) S.card)
    (close1 : ∀ D ⊆ E, On (S \ B1) D → Disjoint D (Q0 ∪ Q1) →
      Disjoint D (inner E B0 ∪ inner E B1) →
      ∃ U ⊆ Q1, ∃ W ⊆ inner E B1, Part (D.val + U.val + W.val) S.card) :
    ∃ E' ⊆ E, On (B0 ∪ B1) E' ∧ Part (E \ E').val ((2 + 2 * r) * S.card) := by
  -- P is the routing budget; I also contains every edge between the two pools.
  let Q := Q0 ∪ Q1
  let P := inner E B0 ∪ inner E B1
  let I := inner E (B0 ∪ B1)
  let T := E \ (Q ∪ I)
  have hTE : T ⊆ E := sdiff_subset
  have hQE : Q ⊆ E := union_subset hQ0 hQ1
  have hPI : P ⊆ I := union_subset (inner_mono_vertices subset_union_left)
    (inner_mono_vertices subset_union_right)
  obtain ⟨hTQ, hTI⟩ : Disjoint T Q ∧ Disjoint T I := disjoint_union_right.mp sdiff_disjoint
  obtain ⟨D0, hD0, D1, hD1, hd0, hd1, hdata⟩ := split_data
    (show On S T from fun e he ↦ hE e (hTE he)) hB fun e he hs ↦
      disjoint_left.mp hTI he (mem_filter.mpr ⟨hTE he, hs⟩)
  obtain ⟨U0, hU0, W0, hW0, part0⟩ := close0 D0 (hD0.trans hTE) hd0
    (hTQ.mono_left hD0) (hTI.mono hD0 hPI)
  obtain ⟨U1, hU1, W1, hW1, part1⟩ := close1 D1 (hD1.trans hTE) hd1
    (hTQ.mono_left hD1) (hTI.mono hD1 hPI)
  -- X is spent in full: data, all reserves (including unused L), and just the used routes.
  let L := Q \ (U0 ∪ U1)
  let W := W0 ∪ W1
  let X := (T ∪ Q) ∪ W
  have hLQ : L ⊆ Q := sdiff_subset
  have hWP : W ⊆ P := union_subset_union hW0 hW1
  have hWI : W ⊆ I := hWP.trans hPI
  have hX : X ⊆ E := union_subset (union_subset hTE hQE) (hWI.trans (filter_subset _ _))
  have hres : U0.val + U1.val + L.val = Q.val := by
    rw [← union_val_disjoint (hQQ.mono hU0 hU1)]
    exact val_add_sdiff (union_subset_union hU0 hU1)
  have hTW : Disjoint (T ∪ Q) W :=
    disjoint_union_left.mpr ⟨hTI.mono_right hWI, hQI.mono_right hWP⟩
  have hW01 : Disjoint W0 W1 := (disjoint_inner hB).mono hW0 hW1
  have hpaid : X.val = (D0.val + U0.val + W0.val) + (D1.val + U1.val + W1.val) + L.val := by
    change ((T ∪ Q) ∪ (W0 ∪ W1)).val = _
    rw [union_val_disjoint hTW, union_val_disjoint hTQ, union_val_disjoint hW01, ← hdata, ← hres]
    ac_rfl
  refine ⟨E \ X, sdiff_subset, on_of_subset_inner hE ?_, ?_⟩
  · intro e he
    change e ∈ I
    simp only [X, T, mem_sdiff, mem_union] at he
    tauto
  · rw [Finset.sdiff_sdiff_eq_self hX, hpaid]
    have singles := part_singles_of_on (show On S L from fun e he ↦ hE e (hQE (hLQ he)))
    obtain ⟨p, hp, he, hl⟩ := part_add (part_add part0 part1) singles
    refine ⟨p, hp, he, hl.trans ?_⟩
    have hLcard : L.card ≤ Q0.card + Q1.card :=
      (card_le_card hLQ).trans (card_union_le Q0 Q1)
    calc
      S.card + S.card + L.card ≤ S.card + S.card + (r * S.card + r * S.card) :=
        Nat.add_le_add_left (hLcard.trans (Nat.add_le_add hc0 hc1)) _
      _ = (2 + 2 * r) * S.card := by ring

/-- If every supported data subgraph outside each pool can be closed, the two
closures and at most `2*r*S.card` singletons pay for everything except a subgraph
on `B0 ∪ B1`. No finiteness of the ambient vertex type or pool containment
hypotheses are needed. -/
theorem glueTwoPools
    (close0 : ∀ D ⊆ E, On (S \ B0) D →
      ∃ U ⊆ Q0, ∃ W ⊆ inner E B0, Part (D.val + U.val + W.val) S.card)
    (close1 : ∀ D ⊆ E, On (S \ B1) D →
      ∃ U ⊆ Q1, ∃ W ⊆ inner E B1, Part (D.val + U.val + W.val) S.card) :
    ∃ E' ⊆ E, On (B0 ∪ B1) E' ∧ Part (E \ E').val ((2 + 2 * r) * S.card) :=
  glueTwoPools_of_disjoint hE hB hQ0 hQ1 hQQ hQI hc0 hc1
    (fun D hs hd _ _ ↦ close0 D hs hd) (fun D hs hd _ _ ↦ close1 D hs hd)

end EG.Rich
