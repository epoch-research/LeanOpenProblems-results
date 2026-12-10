import Submission.Twins.Segments
import Submission.Capped.Loads

/-! Two uses of primary-edge incidence. Every nonempty path through a vertex
has an edge at it, and distinct paths cannot charge the same edge. For the
routing invariant we allow the four links of a pair to be charged together. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG.Twins
variable {V : Type*} {G : SimpleGraph V}

open Classical in
lemma paths_through_le (P : Finset (PathPiece G)) (hd : Separated P)
    (hn : ∀ p ∈ P, p.src ≠ p.dst) (x : V) :
    (P.filter fun p => x ∈ p.walk.support).card ≤ load (P.biUnion PathE) x := by
  let X := P.filter fun p => x ∈ p.walk.support
  let Y := (P.biUnion PathE).filter fun e => x ∈ e
  have h : X.card * 1 ≤ Y.card * 1 := by
    apply card_mul_le_card_mul (fun (p : PathPiece G) (e : Sym2 V) => e ∈ PathE p)
    · intro p hp
      obtain ⟨hp, hxp⟩ := mem_filter.mp hp
      obtain ⟨e, he, hxe⟩ := incident (hn p hp) hxp
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,he⟩,hxe⟩, he⟩⟩
    · intro e _
      apply card_le_one_iff.mpr
      intro p q hp hq
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨hq, he'⟩ := mem_filter.mp hq
      by_contra hne
      exact disjoint_left.mp (hd (mem_filter.mp hp).1 (mem_filter.mp hq).1 hne) he he'
  simpa [X, Y, load] using h

open Classical in
lemma load_union_eq {E F : ES V} (hd : Disjoint E F) (x : V) :
    load (E ∪ F) x = load E x + load F x := by
  unfold load
  rw [filter_union]
  exact card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))

open Classical in
/-- Outside the pool, every link is incident only to a vertex already on a
primary edge. With at most four links, the load of the entire cycle is at
most five times the primary load, pointwise. -/
lemma charge_links (E C : ES V) (hc : C.card ≤ 4) (x : V)
    (h : ∀ e ∈ C, x ∈ e → ∃ f ∈ E, x ∈ f) : load (E ∪ C) x ≤ 5 * load E x := by
  apply (Capped.load_union_le ..).trans
  by_cases hz : (C.filter fun e => x ∈ e).Nonempty
  · obtain ⟨e, he⟩ := hz
    obtain ⟨f, hf, hxf⟩ := h _ (mem_filter.mp he).1 (mem_filter.mp he).2
    have hpos : 0 < load E x := card_pos.mpr ⟨f, mem_filter.mpr ⟨hf, hxf⟩⟩
    have hle : load C x ≤ 4 := (card_filter_le ..).trans hc
    omega
  · have hzero : load C x = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hz)
    omega

end EG.Twins
