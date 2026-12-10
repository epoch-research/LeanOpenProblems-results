import Submission.EGOutsidePath
import Submission.EGInnerPhase

/-!
# Booking batches of exterior excursions

Use all the unsaturated vertices and only the unspent edges. A full batch is
charged immediately; otherwise greedily blocking the remaining excursions
costs at most `k*(d+1)` vertices, once. The ledger splits the original edge
multiset exactly and preserves the endpoint cap after every booking.
-/

namespace EG.Exterior

open Finset
open EG.Inner (available chain_simple chain_vertex batch_ends_sublist)

structure Group (S W : Finset ℕ) (F : Edges) (d : ℕ) (ls : List Leg) : Prop where
  words : (ls.flatMap Leg.word).Nodup
  paths : ∀ l ∈ ls, Excursion S W F d l

private theorem Group.mono {S T W : Finset ℕ} {F J : Edges} {d : ℕ} {ls : List Leg}
    (h : Group S W F d ls) (hs : S ⊆ T) (hf : F ⊆ J) : Group T W J d ls :=
  ⟨h.words, fun l hl => (h.paths l hl).mono hs hf⟩

private theorem Group.inside {S W : Finset ℕ} {F : Edges} {d : ℕ} {ls : List Leg}
    (h : Group S W F d ls) {x : ℕ} (hx : x ∈ ls.flatMap Leg.word) : x ∈ S := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
  exact (h.paths l hl).inside x hx

theorem Group.ok {V P W : Finset ℕ} {F : Edges} {d : ℕ} {ls : List Leg}
    (h : Group (V \ P) W F d ls) : BatchOK P W ls := by
  refine ⟨h.words, fun l hl => ?_⟩
  have p := h.paths l hl
  exact ⟨p.start, p.finish, fun x hx => (mem_sdiff.mp (p.inside x hx)).2⟩

/-- A partial batch that cannot be extended hits every remaining excursion. -/
private theorem pack_or_block (S W : Finset ℕ) (F : Edges) (d k : ℕ) :
    (∃ ls, Group S W F d ls ∧ ls.length = k) ∨
    ∃ B ⊆ S, B.card ≤ k*(d+1) ∧ ¬∃ l, Excursion (S \ B) W F d l := by
  classical
  induction k generalizing S with
  | zero => exact Or.inl ⟨[], ⟨by simp, by simp⟩, rfl⟩
  | succ k ih =>
    by_cases h : ∃ l, Excursion S W F d l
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
            _ ≤ k*(d+1) + (d+1) := Nat.add_le_add hsize (l.word.toFinset_card_le.trans hl.word_bound)
            _ = _ := (Nat.succ_mul ..).symm
        · rintro ⟨l', hp⟩
          refine hstop ⟨l', hp.mono (fun x hx => ?_) le_rfl⟩
          obtain ⟨hin, hout⟩ := mem_sdiff.mp hx
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hin, fun h => hout (mem_union_right _ h)⟩,
            fun h => hout (mem_union_left _ h)⟩
    · exact Or.inr ⟨∅, empty_subset _, by simp, by simpa using h⟩

/-- The first edge is present even for a one-edge leg. -/
def nextVertex (l : Leg) : ℕ := l.mid.headD l.b

theorem first_edge (l : Leg) : s(l.a, nextVertex l) ∈ l.edges := by
  rcases l with ⟨a, m, b⟩
  cases m <;> simp [nextVertex, Leg.edges, Leg.word, chainEdges]

private theorem group_nodup {ls : List Leg} (hw : (ls.flatMap Leg.word).Nodup) :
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

private theorem Group.stock {S W : Finset ℕ} {F : Edges} {d : ℕ} {ls : List Leg}
    (h : Group S W F d ls) (hn : 0 < ls.length) :
    ∃ C ⊆ F, C.Nonempty ∧ C.val = ↑(ls.flatMap Leg.edges) := by
  let C : Edges := ⟨↑(ls.flatMap Leg.edges), group_nodup h.words⟩
  refine ⟨C, ?_, ?_, rfl⟩
  · intro e he
    obtain ⟨l, hl, he⟩ := List.mem_flatMap.mp (show e ∈ ls.flatMap Leg.edges from he)
    exact (h.paths l hl).edges e he
  · obtain ⟨l, hl⟩ := ls.exists_mem_of_ne_nil (List.ne_nil_of_length_pos hn)
    exact ⟨_, (show _ ∈ ls.flatMap Leg.edges from List.mem_flatMap.mpr ⟨l, hl, first_edge l⟩)⟩

private theorem Group.extend_cap {S W : Finset ℕ} {F : Edges} {bs : Batches} {ls : List Leg} {D d : ℕ}
    (h : Group (available S bs D) W F d ls) (cap : ∀ x, (jobEnds bs).count x ≤ D) :
    ∀ x, (jobEnds (ls :: bs)).count x ≤ D := by
  intro x
  have hcnt : (jobEnds (ls :: bs)).count x = (ls.flatMap Leg.ends).count x + (jobEnds bs).count x := by
    simp [jobEnds]
  rw [hcnt]
  have hs := batch_ends_sublist ls
  by_cases hx : x ∈ ls.flatMap Leg.ends
  · have hf := (mem_filter.mp (h.inside (hs.subset hx))).2
    have h1 := List.nodup_iff_count_le_one.mp (h.words.sublist hs) x
    omega
  · simpa [List.count_eq_zero_of_not_mem hx] using cap x

structure Ledger (S W : Finset ℕ) (J : Edges) (d k D : ℕ) (bs : Batches) (R : Edges) : Prop where
  uniform : ∀ ls ∈ bs, Group S W J d ls ∧ ls.length = k
  split : R.val + jobEdges bs = J.val
  cap : ∀ x, (jobEnds bs).count x ≤ D

theorem Ledger.used_le {S W : Finset ℕ} {J R : Edges} {d k D : ℕ} {bs : Batches}
    (h : Ledger S W J d k D bs R) : jobEdges bs ≤ J.val := h.split ▸ le_add_self

structure Stopped (S W : Finset ℕ) (J : Edges) (d k D : ℕ) (bs : Batches) (R : Edges) (B : Finset ℕ) : Prop
    extends Ledger S W J d k D bs R where
  block_sub : B ⊆ S
  block_size : B.card ≤ k*(d+1)
  stop : ¬∃ l, Excursion (available S bs D \ B) W R d l

/-- Take full batches as long as any exists. Strict descent uses a first edge
of a leg of the new batch, even when other legs have different lengths. -/
theorem book (S W : Finset ℕ) (J : Edges) (d k D : ℕ) (hk : 0 < k) :
    ∃ bs R B, Stopped S W J d k D bs R B := by
  classical
  suffices aux : ∀ (F : Edges) (p : Batches), Ledger S W J d k D p F →
      ∃ bs R B, Stopped S W J d k D bs R B by
    exact aux J [] ⟨by simp, by simp [jobEdges], by simp [jobEnds]⟩
  intro F
  induction F using Finset.strongInduction with
  | _ F ih =>
    intro p ledger
    by_cases h : ∃ ls, Group (available S p D) W F d ls ∧ ls.length = k
    · obtain ⟨ls, hp, hlen⟩ := h
      obtain ⟨C, hC, hn, hval⟩ := hp.stock (hlen ▸ hk)
      apply ih (F \ C) (sdiff_ssubset hC hn) (ls :: p)
      have hF : F ⊆ J := val_le_iff.mp (ledger.split ▸ le_self_add)
      refine ⟨List.forall_mem_cons.mpr ⟨⟨hp.mono (filter_subset ..) hF, hlen⟩, ledger.uniform⟩,
        ?_, hp.extend_cap ledger.cap⟩
      calc
        _ = ((F \ C).val + C.val) + jobEdges p := by simp [jobEdges, hval, add_assoc]
        _ = F.val + jobEdges p := by rw [sdiff_val, Multiset.sub_add_cancel (val_le_iff.mpr hC)]
        _ = _ := ledger.split
    · obtain ⟨B, hb, hsize, hstop⟩ := (pack_or_block (available S p D) W F d k).resolve_left h
      exact ⟨p, F, B, ⟨ledger, hb.trans (filter_subset ..), hsize, hstop⟩⟩

end EG.Exterior
