import Submission.EGInnerPath

/-!
# Vertex-disjoint legs for one batch

A greedy search for `k` disjoint `d`-edge paths either succeeds, or its
partial batch gives a blocker of at most `k * (d + 1)` vertices. Only full
batches will be booked; the blocker is used once, at the end of a phase.
-/

namespace EG.Inner

open Finset

structure Packed (S : Finset ℕ) (F : Edges) (d : ℕ) (ls : List Leg) : Prop where
  words : (ls.flatMap Leg.word).Nodup
  paths : ∀ l ∈ ls, PathIn S F d l

theorem Packed.mono {S T : Finset ℕ} {F G : Edges} {d : ℕ} {ls : List Leg}
    (h : Packed S F d ls) (hs : S ⊆ T) (hf : F ⊆ G) : Packed T G d ls :=
  ⟨h.words, fun l hl => (h.paths l hl).mono hs hf⟩

theorem Packed.inside {S : Finset ℕ} {F : Edges} {d : ℕ} {ls : List Leg}
    (h : Packed S F d ls) {x : ℕ} (hx : x ∈ ls.flatMap Leg.word) : x ∈ S := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
  exact (h.paths l hl).inside x hx

theorem Packed.ok {P W S : Finset ℕ} {F : Edges} {d : ℕ} {ls : List Leg}
    (h : Packed S F d ls) (hs : S ⊆ W) (hd : Disjoint P W) : BatchOK P W ls := by
  refine ⟨h.words, fun l hl => ?_⟩
  have hin := (h.paths l hl).inside
  exact ⟨hs (hin _ (by simp [Leg.word])), hs (hin _ (by simp [Leg.word])),
    fun v hv hp => disjoint_left.mp hd hp (hs (hin v hv))⟩

theorem pack_or_block (S : Finset ℕ) (F : Edges) (d k : ℕ) :
    (∃ ls, Packed S F d ls ∧ ls.length = k) ∨
    ∃ B ⊆ S, B.card ≤ k * (d+1) ∧ ¬∃ l, PathIn (S \ B) F d l := by
  classical
  induction k generalizing S with
  | zero => exact Or.inl ⟨[], ⟨by simp, by simp⟩, rfl⟩
  | succ k ih =>
    by_cases h : ∃ l, PathIn S F d l
    · obtain ⟨l, hl⟩ := h
      let A := l.word.toFinset
      have ha : A ⊆ S := fun x hx => hl.inside x (List.mem_toFinset.mp hx)
      rcases ih (S \ A) with ⟨ls, hs, hk⟩ | ⟨B, hb, hsize, hstop⟩
      · refine Or.inl ⟨l :: ls, ⟨?_, List.forall_mem_cons.mpr ⟨hl, (hs.mono sdiff_subset le_rfl).paths⟩⟩,
          by simp [hk]⟩
        apply hl.nodup.append hs.words
        exact fun x hx hx' => (mem_sdiff.mp (hs.inside hx')).2 (List.mem_toFinset.mpr hx)
      · refine Or.inr ⟨B ∪ A, union_subset (hb.trans sdiff_subset) ha, ?_, ?_⟩
        · calc
            _ ≤ B.card + A.card := card_union_le ..
            _ ≤ k * (d+1) + (d+1) := Nat.add_le_add hsize (l.word.toFinset_card_le.trans hl.word_length.le)
            _ = _ := (Nat.succ_mul ..).symm
        · rintro ⟨l', h'⟩
          refine hstop ⟨l', h'.mono (fun x hx => ?_) le_rfl⟩
          obtain ⟨hin, hout⟩ := mem_sdiff.mp hx
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hin, fun h => hout (mem_union_right _ h)⟩,
            fun h => hout (mem_union_left _ h)⟩
    · exact Or.inr ⟨∅, empty_subset _, by simp, by simpa using h⟩

private theorem batch_edges_nodup {ls : List Leg} (hw : (ls.flatMap Leg.word).Nodup) :
    (ls.flatMap Leg.edges).Nodup := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨hn, ht, hd⟩ := List.nodup_append'.mp hw
    apply (chain_simple hn).append (ih ht)
    intro e he he'
    obtain ⟨m, hm, he'⟩ := List.mem_flatMap.mp he'
    induction e using Sym2.ind with
    | h x y =>
      exact hd (chain_vertex l.word _ he x (Sym2.mem_mk_left ..))
        (List.mem_flatMap.mpr ⟨m, hm, chain_vertex m.word _ he' x (Sym2.mem_mk_left ..)⟩)

private theorem batch_edge_length {ls : List Leg} {d : ℕ} (h : ∀ l ∈ ls, l.edges.length = d) :
    (ls.flatMap Leg.edges).length = ls.length * d := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨hl, ht⟩ := List.forall_mem_cons.mp h
    simp [hl, ih ht, Nat.succ_mul, Nat.add_comm]

/-- Booking one batch consumes exactly `ls.length * d` distinct edges. -/
theorem Packed.stock {S : Finset ℕ} {F : Edges} {d : ℕ} {ls : List Leg} (h : Packed S F d ls) :
    ∃ C ⊆ F, C.val = ↑(ls.flatMap Leg.edges) ∧ C.card = ls.length * d := by
  let C : Edges := ⟨↑(ls.flatMap Leg.edges), batch_edges_nodup h.words⟩
  refine ⟨C, ?_, rfl, batch_edge_length fun l hl => (h.paths l hl).edge_length⟩
  intro e he
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.mp (show e ∈ ls.flatMap Leg.edges from he)
  exact (h.paths l hl).edges e he

theorem batch_ends_sublist (ls : List Leg) : (ls.flatMap Leg.ends).Sublist (ls.flatMap Leg.word) :=
  List.Sublist.flatMap_right ls fun l _ => (List.sublist_append_right l.mid [l.b]).cons_cons l.a

end EG.Inner
