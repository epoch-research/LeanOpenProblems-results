import Submission.Core

/-!
# Pósa rotations

Paths are lists, directed from the free endpoint to the fixed endpoint. A rotation
about `v` reverses the (nonempty) prefix strictly before `v`.
-/
namespace EG
open SimpleGraph Finset

namespace Rot
variable {V : Type*}

/-- A path in `G` whose vertices all lie in `W`. -/
structure PathOn (G : SimpleGraph V) (W : Finset V) (P : List V) : Prop where
  nodup : P.Nodup
  chain : P.IsChain G.Adj
  inside : ∀ ⦃v⦄, v ∈ P → v ∈ W

structure Longest (G : SimpleGraph V) (W : Finset V) (P : List V) : Prop
    extends PathOn G W P where
  maximal : ∀ Q, PathOn G W Q → Q.length ≤ P.length

lemma exists_longest (G : SimpleGraph V) {W : Finset V} (hne : W.Nonempty) :
    ∃ (x : V) (p : List V), Longest G W (x :: p) := by
  classical
  let D (n : ℕ) := ∃ P : List V, PathOn G W P ∧ P.length = n
  obtain ⟨w, hw⟩ := hne
  have h₁ : D 1 := ⟨[w], ⟨by simp, .singleton _, by simpa using hw⟩, rfl⟩
  have hb : 1 ≤ W.card := Finset.card_pos.mpr ⟨w, hw⟩
  obtain ⟨P, hp, hlen⟩ := Nat.findGreatest_spec hb h₁
  have hmax (Q : List V) (hq : PathOn G W Q) : Q.length ≤ P.length := by
    rw [hlen]
    apply Nat.le_findGreatest (P := D) _ ⟨Q, hq, rfl⟩
    rw [← List.toFinset_card_of_nodup hq.nodup]
    exact Finset.card_le_card (fun _ h => hq.inside (List.mem_toFinset.mp h))
  cases P with
  | nil =>
    have := Nat.le_findGreatest hb h₁
    simp at hlen
    omega
  | cons x p => exact ⟨x, p, hp, hmax⟩

/-- Finite sequences of rotations from `P`, keeping its final vertex fixed. -/
inductive Reach (G : SimpleGraph V) (P : List V) : List V → Prop
  | start : Reach G P P
  | turn {x v : V} {l t : List V} (old : Reach G P ((x :: l) ++ v :: t))
      (chord : G.Adj x v) : Reach G P ((x :: l).reverse ++ v :: t)

variable {G : SimpleGraph V} {P Q : List V} {W : Finset V}

lemma Reach.perm (hq : Reach G P Q) : Q.Perm P := by
  induction hq with
  | start => exact .refl _
  | @turn x v l t old chord ih =>
    exact ((List.reverse_perm (x :: l)).append_right (v :: t)).trans ih

/-- Reversing the prefix preserves any symmetric chain relation, provided the
new edge at the pivot satisfies the relation. -/
lemma turn_chain {R : V → V → Prop} (hs : ∀ ⦃a b⦄, R a b → R b a) {x v : V} {l t : List V}
    (hc : ((x :: l) ++ v :: t).IsChain R) (h : R x v) :
    ((x :: l).reverse ++ v :: t).IsChain R := by
  refine List.IsChain.append (List.isChain_reverse.mpr ?_) hc.right_of_append ?_
  · exact hc.left_of_append.imp (fun _ _ h => hs h)
  · simpa using h

lemma Reach.chain (hq : Reach G P Q) (hp : P.IsChain G.Adj) : Q.IsChain G.Adj := by
  induction hq with
  | start => exact hp
  | turn old chord ih => exact turn_chain (R := G.Adj) (fun _ _ h => h.symm) ih chord

lemma Reach.pathOn (hq : Reach G P Q) (hp : PathOn G W P) : PathOn G W Q :=
  ⟨hq.perm.nodup_iff.mpr hp.nodup, hq.chain hp.chain,
    fun _ h => hp.inside (hq.perm.mem_iff.mp h)⟩

/-- If a graph neighbor of the free endpoint were not on the path, we could
prepend it, contradicting maximal length. -/
lemma Reach.neighbor_mem {x v : V} {p : List V} (hq : Reach G P (x :: p))
    (hp : Longest G W P) (hv : v ∈ W) (h : G.Adj x v) : v ∈ p := by
  by_contra hn
  have hq' := hq.pathOn hp.toPathOn
  have he : PathOn G W (v :: x :: p) := by
    refine ⟨List.nodup_cons.mpr ⟨?_, hq'.nodup⟩, .cons_cons h.symm hq'.chain, ?_⟩
    · simp [h.ne.symm, hn]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact hq'.inside hw
  have hm := hp.maximal _ he
  rw [← hq.perm.length_eq] at hm
  simp at hm

variable [Fintype V]

noncomputable def ends (G : SimpleGraph V) (P : List V) : Finset V := by
  classical
  exact univ.filter (fun x => ∃ p, Reach G P (x :: p))

lemma mem_ends {x : V} : x ∈ ends G P ↔ ∃ p, Reach G P (x :: p) := by
  simp [ends]

lemma Reach.first {x : V} {p : List V} (hq : Reach G P (x :: p)) : x ∈ ends G P :=
  mem_ends.mpr ⟨p, hq⟩

lemma ends_subset (hp : PathOn G W P) : ends G P ⊆ W := by
  intro x hx
  obtain ⟨p, hq⟩ := mem_ends.mp hx
  exact (hq.pathOn hp).inside List.mem_cons_self

/-- The path neighbor on the near side of a pivot is a reachable endpoint. -/
lemma pivot_predecessor {x v : V} {l t : List V}
    (old : Reach G P ((x :: l) ++ v :: t)) (chord : G.Adj x v) :
    (x :: l).getLast (by simp) ∈ ends G P := by
  have hr := old.turn chord
  have hh : ((x :: l).reverse ++ v :: t).head? = some ((x :: l).getLast (by simp)) := by
    rw [List.head?_append_of_ne_nil _ (by simp), List.head?_reverse,
      List.getLast?_eq_some_getLast (by simp)]
  obtain ⟨q, heq⟩ := List.head?_eq_some_iff.mp hh
  rw [heq] at hr
  exact hr.first

section OriginalPath
variable [DecidableEq V]

omit [Fintype V] in
/-- Choose a successor function on a list without repetitions. -/
private lemma exists_next (L : List V) (hn : L.Nodup) :
    ∃ f : V → V, L.IsChain (fun a b => f a = b) := by
  induction L with
  | nil => exact ⟨id, .nil⟩
  | cons a l ih =>
    obtain ⟨f, hf⟩ := ih (List.nodup_cons.mp hn).2
    cases l with
    | nil => exact ⟨id, .singleton _⟩
    | cons b t =>
      refine ⟨fun z => if z = a then b else f z, .cons_cons (by simp) ?_⟩
      apply hf.imp_of_mem_imp
      intro u w hu _ he
      have hne : u ≠ a := fun e => (List.nodup_cons.mp hn).1 (e ▸ hu)
      simpa [hne] using he

/-- Edges satisfying `Covered S B` cannot lead out of `B` from `S`. -/
def Covered (S B : Finset V) (a b : V) : Prop :=
  (a ∈ S → b ∈ B) ∧ (b ∈ S → a ∈ B)

omit [Fintype V] in
/-- `S` and its immediate neighbors on the original path can be covered by
three images of `S`: itself, the successors, and the predecessors. -/
lemma original_cover (P : List V) (hn : P.Nodup) (S : Finset V) :
    ∃ B : Finset V, S ⊆ B ∧ B.card ≤ 3 * S.card ∧ P.IsChain (Covered S B) := by
  obtain ⟨f, hf⟩ := exists_next P hn
  obtain ⟨g, hg'⟩ := exists_next P.reverse (by simpa using hn)
  have hg := List.isChain_reverse.mp hg'
  let B := (S ∪ S.image f) ∪ S.image g
  refine ⟨B, fun x hx => by simp [B, hx], ?_, ?_⟩
  · have h₁ := card_union_le (S ∪ S.image f) (S.image g)
    have h₂ := card_union_le S (S.image f)
    have h₃ : (S.image f).card ≤ S.card := card_image_le
    have h₄ : (S.image g).card ≤ S.card := card_image_le
    dsimp [B]
    omega
  · apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b l r heq
    have hf' := List.isChain_iff_forall_rel_of_append_cons_cons.mp hf heq
    have hg' := List.isChain_iff_forall_rel_of_append_cons_cons.mp hg heq
    constructor
    · intro ha
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a, ha, hf'⟩))
    · intro hb
      exact mem_union_right _ (mem_image.mpr ⟨b, hb, hg'⟩)

end OriginalPath

/-- At a rotation, the removed edge joins the new endpoint to the pivot. Thus
by the induction hypothesis the pivot lies in `B`. The added edge joins it to
the old endpoint, so the invariant holds on the new path as well. -/
lemma Reach.covered {B : Finset V} (hq : Reach G P Q) (hsub : ends G P ⊆ B)
    (hc : P.IsChain (Covered (ends G P) B)) : Q.IsChain (Covered (ends G P) B) := by
  induction hq with
  | start => exact hc
  | @turn x v l t old chord ih =>
    have hz := pivot_predecessor old chord
    have he := ih.rel_getLast_head_of_append (by simp) (by simp)
    have hv : v ∈ B := he.1 hz
    have hx : x ∈ ends G P := Reach.first (p := l ++ v :: t) old
    exact turn_chain (fun _ _ h => ⟨h.2, h.1⟩) ih ⟨fun _ => hv, fun _ => hsub hx⟩

/-- Every graph neighbor of a reachable endpoint is in the same cover. -/
lemma neighbor_covered {B : Finset V} (hp : Longest G W P) (hsub : ends G P ⊆ B)
    (hc : P.IsChain (Covered (ends G P) B)) {x v : V} (hx : x ∈ ends G P)
    (hv : v ∈ W) (chord : G.Adj x v) : v ∈ B := by
  obtain ⟨p, hq⟩ := mem_ends.mp hx
  obtain ⟨l, t, rfl⟩ := List.append_of_mem (hq.neighbor_mem hp hv chord)
  have old : Reach G P ((x :: l) ++ v :: t) := hq
  have he := (old.covered hsub hc).rel_getLast_head_of_append (by simp) (by simp)
  exact he.1 (pivot_predecessor old chord)

/-- A suffix beginning at the last possible pivot remains a suffix of every
reachable path. Compare it to the suffix beginning at the current pivot: that
pivot cannot lie in the part strictly beyond the last possible pivot. -/
lemma Reach.fixed_suffix {N : Finset V} {y : V} {t : List V} (hq : Reach G P Q)
    (h₀ : y :: t <:+ P) (ht : ∀ z ∈ t, z ∉ N)
    (hpiv : ∀ ⦃x v⦄, x ∈ ends G P → G.Adj x v → v ∈ N) : y :: t <:+ Q := by
  induction hq with
  | start => exact h₀
  | @turn x v l r old chord ih =>
    have hv := hpiv (Reach.first (p := l ++ v :: r) old) chord
    apply List.suffix_append_of_suffix
    rcases List.suffix_or_suffix_of_suffix ih (List.suffix_append (x :: l) (v :: r)) with h | h
    · exact h
    · rcases List.suffix_cons_iff.mp h with heq | h'
      · rw [heq]
      · exact False.elim (ht v (h'.subset List.mem_cons_self) hv)

omit [Fintype V] in
private lemma last_split {N : Finset V} (p : List V) (h : ∃ v ∈ p, v ∈ N) :
    ∃ (l : List V) (y : V) (t : List V), p = l ++ y :: t ∧ y ∈ N ∧ ∀ z ∈ t, z ∉ N := by
  induction p with
  | nil => simp at h
  | cons x p ih =>
    by_cases hp : ∃ v ∈ p, v ∈ N
    · obtain ⟨l, y, t, heq, hy, ht⟩ := ih hp
      exact ⟨x :: l, y, t, by simp [heq], hy, ht⟩
    · obtain ⟨v, hv, hN⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨[], v, p, rfl, hN, fun z hz h => hp ⟨z, hz, h⟩⟩
      · exact False.elim (hp ⟨v, hv, hN⟩)

omit [Fintype V] in
private lemma head_not_after {x y : V} {p t : List V} (hn : (x :: p).Nodup)
    (hs : y :: t <:+ x :: p) : x ∉ t := by
  have hx := (List.nodup_cons.mp hn).1
  rcases List.suffix_cons_iff.mp hs with heq | h'
  · rwa [(List.cons.inj heq).2]
  · exact fun ht => hx (h'.subset (List.mem_cons_of_mem y ht))

variable [DecidableEq V]

omit [Fintype V] in
/-- Close a simple list path and express the resulting cycle in the `Cyc`
format (a walk in the complete graph with edges in `E`). -/
private lemma close_path {L : List V} {U : Finset V} {E : ES V}
    (hne : L ≠ []) (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (chord : G.Adj (L.getLast hne) (L.head hne)) (hU : U ⊆ L.toFinset)
    (hsize : 3 ≤ U.card) (hE : G.edgeSet ⊆ (E : Set (Sym2 V))) :
    ∃ A ⊆ E, Cyc A ∧ U ⊆ A.biUnion Sym2.toFinset := by
  let q := Walk.ofSupport L hne hc
  let c := Walk.cons chord q
  have hp : q.IsPath := q.isPath_def.mpr (by simpa [q] using hn)
  have hlen : 3 ≤ L.length := (hsize.trans (card_le_card hU)).trans L.toFinset_card_le
  have hcy : c.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, ?_⟩
    · simp only [c, Walk.tail_cons]
      exact (Walk.isPath_copy q _ rfl).mpr hp
    · simp only [c, q, Walk.length_cons, Walk.length_ofSupport]
      omega
  refine ⟨c.edges.toFinset, fun e he => hE (c.edges_subset_edgeSet (List.mem_toFinset.mp he)),
    ⟨_, c.mapLe le_top, hcy.mapLe le_top, by rw [Walk.edges_mapLe_eq_edges]⟩, ?_⟩
  intro v hv
  have hq : v ∈ q.support := by simpa [q] using List.mem_toFinset.mp (hU hv)
  have hv' : v ∈ c.support := List.mem_cons_of_mem _ hq
  obtain ⟨e, he, hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (p := c) Walk.not_nil_cons).mp hv'
  exact mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, Sym2.mem_toFinset.mpr hv⟩

/-- The last vertex `y` of the endpoint neighborhood on `P` has a chord to
some reachable endpoint `x`. The path from `x` ends with the original suffix
starting at `y`. No endpoint or endpoint neighbor lies strictly after `y`,
so closing the prefix through `y` covers their entire union. -/
lemma cycle_cover {N : Finset V} {E : ES V} (hp : PathOn G W P)
    (hN : ∀ v, v ∈ N ↔ ∃ x ∈ ends G P, G.Adj x v) (hNP : ∀ v ∈ N, v ∈ P)
    (hnN : N.Nonempty) (hsize : 3 ≤ (ends G P ∪ N).card)
    (hE : G.edgeSet ⊆ (E : Set (Sym2 V))) :
    ∃ A ⊆ E, Cyc A ∧ ends G P ∪ N ⊆ A.biUnion Sym2.toFinset := by
  obtain ⟨v, hv⟩ := hnN
  obtain ⟨l, y, t, heq, hy, ht⟩ := last_split P ⟨v, hNP v hv, hv⟩
  have hsuf {Q : List V} (hr : Reach G P Q) : y :: t <:+ Q :=
    hr.fixed_suffix ⟨l, heq.symm⟩ ht (fun x v hx ha => (hN v).mpr ⟨x, hx, ha⟩)
  have hU {u : V} (hu : u ∈ ends G P ∪ N) : u ∈ P ∧ u ∉ t := by
    rcases mem_union.mp hu with hu | hu
    · obtain ⟨r, hr⟩ := mem_ends.mp hu
      exact ⟨hr.perm.subset List.mem_cons_self, head_not_after (hr.pathOn hp).nodup (hsuf hr)⟩
    · exact ⟨hNP u hu, fun h => ht u h hu⟩
  obtain ⟨x, hx, chord⟩ := (hN y).mp hy
  obtain ⟨q, hq⟩ := mem_ends.mp hx
  obtain ⟨k, hk⟩ := hsuf hq
  let L := k ++ [y]
  have hL : L ≠ [] := by simp [L]
  have hfull : L ++ t = x :: q := by simpa [L, List.append_assoc] using hk
  have hpre : L <+: x :: q := ⟨t, hfull⟩
  have hUL : ends G P ∪ N ⊆ L.toFinset := by
    intro u hu
    obtain ⟨huP, hut⟩ := hU hu
    have hmem := hq.perm.mem_iff.mpr huP
    rw [← hfull, List.mem_append] at hmem
    exact List.mem_toFinset.mpr (hmem.resolve_right hut)
  have hpath := hq.pathOn hp
  apply close_path hL (hpre.nodup hpath.nodup) (hpath.chain.prefix hpre) _ hUL hsize hE
  have hxL : L.head hL = x := hpre.head hL
  have hyL : L.getLast hL = y := by simp [L]
  rwa [hxL, hyL, G.adj_comm]

end Rot

open Rot in
/-- A Pósa endpoint set with a small closed neighborhood, all covered by one cycle. -/
theorem rotation {V : Type*} [Fintype V] [DecidableEq V] (W : Finset V) (E : ES V)
    (h : On W E) (hne : W.Nonempty) (hd : ∀ x ∈ W, 3 ≤ (nb W E x).card) :
    ∃ S ⊆ W, S.Nonempty ∧ ∃ U ⊆ W, S ⊆ U ∧ (∀ x ∈ S, nb W E x ⊆ U) ∧
      U.card ≤ 3 * S.card ∧ ∃ A ⊆ E, Cyc A ∧ U ⊆ A.biUnion Sym2.toFinset := by
  classical
  let G := fromEdgeSet (E : Set (Sym2 V))
  have adj_nb (x y : V) : y ∈ nb W E x ↔ G.Adj x y := by
    constructor
    · intro hy
      have he := (mem_filter.mp hy).2
      exact ⟨he, fun hxy => (h _ he).1 (Sym2.mk_isDiag_iff.mpr hxy)⟩
    · intro ha
      have he : s(x, y) ∈ E := ha.1
      exact mem_filter.mpr ⟨(h _ he).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)), he⟩
  obtain ⟨a, p, hp⟩ := exists_longest G hne
  let S := ends G (a :: p)
  let N := S.biUnion (nb W E)
  have ha : a ∈ S := Reach.first (.start : Reach G (a :: p) (a :: p))
  have hSW : S ⊆ W := ends_subset hp.toPathOn
  have hN (v : V) : v ∈ N ↔ ∃ x ∈ S, G.Adj x v := by simp only [N, mem_biUnion, adj_nb]
  have hNW : N ⊆ W := by
    intro v hv
    obtain ⟨x, _, hxv⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hxv).1
  have hnb {x : V} (hx : x ∈ S) : nb W E x ⊆ N := fun v hv => mem_biUnion.mpr ⟨x, hx, hv⟩
  have hsize : 3 ≤ N.card := (hd a (hSW ha)).trans (card_le_card (hnb ha))
  obtain ⟨B, hSB, hB, hc⟩ := original_cover _ hp.nodup S
  have hNB : N ⊆ B := by
    intro v hv
    obtain ⟨x, hx, hadj⟩ := (hN v).mp hv
    exact neighbor_covered hp hSB hc hx (hNW hv) hadj
  refine ⟨S, hSW, ⟨a, ha⟩, S ∪ N, union_subset hSW hNW, subset_union_left,
    fun x hx => (hnb hx).trans subset_union_right,
    (card_le_card (union_subset hSB hNB)).trans hB, ?_⟩
  apply cycle_cover hp.toPathOn hN _ (card_pos.mp (by omega))
    (hsize.trans (card_le_card subset_union_right))
  · dsimp [G]
    rw [edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  · intro v hv
    obtain ⟨x, hx, hadj⟩ := (hN v).mp hv
    obtain ⟨q, hq⟩ := mem_ends.mp hx
    exact hq.perm.subset (List.mem_cons_of_mem _ (hq.neighbor_mem hp (hNW hv) hadj))

end EG
