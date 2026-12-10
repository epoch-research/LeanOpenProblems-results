import FormalConjecturesUtil

/-!
# Pósa rotations of a longest path

We list the vertices starting at the *movable* endpoint, so a rotation reverses a
prefix and keeps the suffix starting at the pivot.  The fixed root is at the end.
-/

open SimpleGraph

namespace Erdos184.Core

namespace PosaProof

variable {V : Type*} {G : SimpleGraph V} {P L : List V}

/-- A longest simple path, represented by its list of vertices. -/
private structure Longest (G : SimpleGraph V) (P : List V) : Prop where
  ne_nil : P ≠ []
  nodup : P.Nodup
  chain : P.IsChain G.Adj
  maximal : ∀ L : List V, L.Nodup → L.IsChain G.Adj → L.length ≤ P.length

private theorem exists_longest (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    ∃ P, Longest G P := by
  classical
  obtain ⟨u, v, p, hp, hm⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨p.support, p.support_ne_nil, hp.support_nodup, p.isChain_adj_support, ?_⟩
  intro L hL hc
  by_cases he : L = []
  · simp [he]
  let w := Walk.ofSupport L he hc
  have hw : w.IsPath := Walk.IsPath.mk' (by simpa [w] using hL)
  have hle := hm _ _ w hw
  simp only [w, Walk.length_ofSupport] at hle
  rw [Walk.length_support]
  omega

/-- `Reached G P L` means that `L` can be obtained from `P` by rotations.
In `turn`, `x` is the pivot and the new movable endpoint is the last vertex of `a`. -/
private inductive Reached (G : SimpleGraph V) (P : List V) : List V → Prop where
  | start : Reached G P P
  | turn {a b : List V} {x : V} (old : Reached G P (a ++ x :: b))
      (hn : a ≠ []) (adj : G.Adj (a.head hn) x) : Reached G P (a.reverse ++ x :: b)

private def Endpoint (G : SimpleGraph V) (P : List V) (v : V) : Prop :=
  ∃ t, Reached G P (v :: t)

private theorem endpoint_head {a t : List V} (hn : a ≠ []) (h : Reached G P (a ++ t)) :
    Endpoint G P (a.head hn) := by
  cases a with
  | nil => contradiction
  | cons v l => exact ⟨l ++ t, h⟩

private theorem endpoint_last {a t : List V} (hn : a ≠ []) (h : Reached G P (a.reverse ++ t)) :
    Endpoint G P (a.getLast hn) := by
  rw [List.getLast_eq_head_reverse hn]
  exact endpoint_head _ h

private theorem chain_turn {R : V → V → Prop} (hs : ∀ u v, R u v → R v u)
    {a b : List V} {x : V} (hn : a ≠ []) (hc : (a ++ x :: b).IsChain R)
    (hx : R (a.head hn) x) : (a.reverse ++ x :: b).IsChain R := by
  refine (List.isChain_reverse.mpr (hc.left_of_append.imp hs)).append hc.right_of_append ?_
  simpa [List.head?_eq_some_head hn] using hx

private theorem reached_chain (h : Reached G P L) (hc : P.IsChain G.Adj) : L.IsChain G.Adj := by
  induction h with
  | start => exact hc
  | turn old hn adj ih => exact chain_turn (fun _ _ h ↦ h.symm) hn ih adj

private theorem reached_perm (h : Reached G P L) : L.Perm P := by
  induction h with
  | start => rfl
  | @turn a b x old hn adj ih => exact (a.reverse_perm.append_right (x :: b)).trans ih

/-- A neighbor of any attained endpoint already lies on its attained path. -/
private theorem neighbor_mem (hp : Longest G P) {r x : V} {t : List V}
    (h : Reached G P (r :: t)) (hx : G.Adj r x) : x ∈ r :: t := by
  by_contra hn
  have hd := (reached_perm h).nodup_iff.mpr hp.nodup
  have hc := reached_chain h hp.chain
  have hle := hp.maximal (x :: r :: t) (List.nodup_cons.mpr ⟨hn, hd⟩)
    (.cons_cons hx.symm hc)
  have hlen := (reached_perm h).length_eq
  simp only [List.length_cons] at hle hlen
  omega

/-- Successor on a simple list, extended arbitrarily off its domain. -/
private theorem exists_successor (L : List V) (hd : L.Nodup) :
    ∃ f : V → V, L.IsChain (fun x y ↦ f x = y) := by
  classical
  induction L with
  | nil => exact ⟨id, .nil⟩
  | cons x L ih =>
    cases L with
    | nil => exact ⟨id, .singleton _⟩
    | cons y t =>
      obtain ⟨f, hf⟩ := ih (List.nodup_cons.mp hd).2
      let g (v : V) := if v = x then y else f v
      refine ⟨g, .cons_cons (by simp [g]) (hf.imp_of_mem_imp ?_)⟩
      intro v w hv _ hvw
      have hne : v ≠ x := fun e ↦ (List.nodup_cons.mp hd).1 (e ▸ hv)
      simpa [g, hne] using hvw

private def Covered (S M : Finset V) (x y : V) : Prop :=
  (x ∈ S → y ∈ M) ∧ (y ∈ S → x ∈ M)

/-- The union of `S` and its original successor and predecessor images. -/
private theorem original_cover (hp : P.Nodup) (S : Finset V) :
    ∃ M : Finset V, S ⊆ M ∧ M.card ≤ 3 * S.card ∧ P.IsChain (Covered S M) := by
  classical
  obtain ⟨f, hf⟩ := exists_successor P hp
  obtain ⟨g, hg⟩ := exists_successor P.reverse (by simpa using hp)
  let M := (S ∪ S.image f) ∪ S.image g
  refine ⟨M, fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h), ?_, ?_⟩
  · dsimp only [M]
    have h₁ := Finset.card_union_le (S ∪ S.image f) (S.image g)
    have h₂ := Finset.card_union_le S (S.image f)
    have h₃ : (S.image f).card ≤ S.card := Finset.card_image_le
    have h₄ : (S.image g).card ≤ S.card := Finset.card_image_le
    omega
  · apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y a b he
    have hxy := List.isChain_iff_forall_rel_of_append_cons_cons.mp hf he
    have hyx := List.isChain_iff_forall_rel_of_append_cons_cons.mp (List.isChain_reverse.mp hg) he
    exact ⟨fun hx ↦ Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨x, hx, hxy⟩)),
      fun hy ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, hyx⟩)⟩

section

variable [Fintype V]

private noncomputable def ends (G : SimpleGraph V) (P : List V) : Finset V := by
  classical exact Finset.univ.filter (Endpoint G P)

private theorem mem_ends {r : V} : r ∈ ends G P ↔ Endpoint G P r := by
  classical simp [ends]

/-- On every attained path, path-neighbors of endpoints are covered. At a turn
we lose the edge from the new endpoint to the pivot. By induction this places
the pivot in the cover, so the new edge from the old endpoint is covered too. -/
private theorem reached_cover {M : Finset V} (hsub : ends G P ⊆ M)
    (hc : P.IsChain (Covered (ends G P) M)) (h : Reached G P L) :
    L.IsChain (Covered (ends G P) M) := by
  induction h with
  | start => exact hc
  | @turn a b x old hn adj ih =>
    have hfirst := mem_ends.mpr (endpoint_head hn old)
    have hlast := mem_ends.mpr (endpoint_last hn (Reached.turn old hn adj))
    have hx : Covered (ends G P) M (a.getLast hn) x :=
      ih.rel_getLast_head_of_append hn (List.cons_ne_nil _ _)
    exact chain_turn (fun _ _ h ↦ ⟨h.2, h.1⟩) hn ih
      ⟨fun _ ↦ hx.1 hlast, fun _ ↦ hsub hfirst⟩

private theorem small_neighborhood (hp : Longest G P) :
    ∃ M : Finset V, ends G P ⊆ M ∧ M.card ≤ 3 * (ends G P).card ∧
      ∀ v ∈ ends G P, ∀ w, G.Adj v w → w ∈ M := by
  obtain ⟨M, hsub, hcard, hc⟩ := original_cover hp.nodup (ends G P)
  refine ⟨M, hsub, hcard, ?_⟩
  intro r hr x hx
  obtain ⟨t, ht⟩ := mem_ends.mp hr
  have hm : x ∈ t := (List.mem_cons.mp (neighbor_mem hp ht hx)).resolve_left hx.ne.symm
  obtain ⟨a, b, rfl, _⟩ := List.eq_append_cons_of_mem hm
  have h : Reached G P ((r :: a) ++ x :: b) := ht
  have hn := List.cons_ne_nil r a
  have hy := mem_ends.mpr (endpoint_last hn (Reached.turn h hn hx))
  have hstep : Covered (ends G P) M ((r :: a).getLast hn) x :=
    (reached_cover hsub hc h).rel_getLast_head_of_append hn (List.cons_ne_nil _ _)
  exact hstep.1 hy

end

/-- A vertex that could serve as a pivot, i.e. a neighbor of some endpoint. -/
private def Touch (G : SimpleGraph V) (P : List V) (x : V) : Prop :=
  ∃ r, Endpoint G P r ∧ G.Adj r x

private theorem split_last {Q : V → Prop} (l : List V) (h : ∃ z ∈ l, Q z) :
    ∃ a x b, l = a ++ x :: b ∧ Q x ∧ ∀ z ∈ b, ¬ Q z := by
  classical
  induction l with
  | nil => simp at h
  | cons v l ih =>
    by_cases ht : ∃ z ∈ l, Q z
    · obtain ⟨a, x, b, he, hx, hb⟩ := ih ht
      exact ⟨v :: a, x, b, congrArg (v :: ·) he, hx, hb⟩
    · refine ⟨[], v, l, rfl, ?_, fun z hz hq ↦ ht ⟨z, hz, hq⟩⟩
      obtain ⟨z, hz, hq⟩ := h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hq
      · exact (ht ⟨z, hz, hq⟩).elim

open scoped Classical in
/-- Split at the pivot nearest the fixed root on the original path. The degree
assumption gives an eligible vertex even after dropping the first two vertices. -/
private theorem pivot_split [Fintype V] (hp : Longest G P) (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ a x b, P = a ++ x :: b ∧ 2 ≤ a.length ∧ Touch G P x ∧ ∀ z ∈ b, ¬ Touch G P z := by
  classical
  cases P with
  | nil => exact (hp.ne_nil rfl).elim
  | cons r t =>
    have hr : Endpoint G (r :: t) r := ⟨t, .start⟩
    have hnb (w : V) (hw : G.Adj r w) : w ∈ t :=
      (List.mem_cons.mp (neighbor_mem hp .start hw)).resolve_left hw.ne.symm
    have hcard : 1 < (G.neighborFinset r).card := hdeg r
    cases t with
    | nil =>
      obtain ⟨w, hw, _⟩ := Finset.exists_mem_ne hcard r
      exact (List.not_mem_nil (hnb w ((G.mem_neighborFinset r w).mp hw))).elim
    | cons y t =>
      obtain ⟨w, hw, hwy⟩ := Finset.exists_mem_ne hcard y
      have hw' := (G.mem_neighborFinset r w).mp hw
      have hm := (List.mem_cons.mp (hnb w hw')).resolve_left hwy
      obtain ⟨a, x, b, he, hx, hb⟩ := split_last (Q := Touch G (r :: y :: t)) t
        ⟨w, hm, r, hr, hw'⟩
      exact ⟨r :: y :: a, x, b, congrArg (fun l ↦ r :: y :: l) he, by simp, hx, hb⟩

/-- If a pivot `z` is not strictly inside the suffix `x :: b`, the entire
suffix is at or beyond `z`. -/
private theorem suffix_past_pivot {x z : V} {b t l : List V}
    (hs : (x :: b).IsSuffix l) (hz : (z :: t).IsSuffix l) (hn : z ∉ b) :
    (x :: b).IsSuffix (z :: t) := by
  rcases List.suffix_or_suffix_of_suffix hs hz with h | ⟨a, he⟩
  · exact h
  · cases a with
    | nil => exact ⟨[], he.symm⟩
    | cons v a =>
      have htail : a ++ z :: t = b := (List.cons.inj he).2
      exact (hn (htail ▸ List.mem_append_cons_self)).elim

private theorem fixed_suffix {x : V} {b : List V} (hs : (x :: b).IsSuffix P)
    (hb : ∀ z ∈ b, ¬ Touch G P z) (h : Reached G P L) : (x :: b).IsSuffix L := by
  induction h with
  | start => exact hs
  | @turn a t z old hn adj ih =>
    have hz : z ∉ b := fun hz ↦ hb z hz ⟨_, endpoint_head hn old, adj⟩
    exact (suffix_past_pivot ih (show (z :: t).IsSuffix (a ++ z :: t) from ⟨a, rfl⟩) hz).trans
      ⟨a.reverse, rfl⟩

/-- After stripping the common suffix, an attained path starts at its endpoint
and is a permutation of the corresponding original prefix. -/
private theorem prefix_perm {A B : List V} {x r : V} {t : List V}
    (he : P = A ++ x :: B) (hlen : 2 ≤ A.length) (hb : ∀ z ∈ B, ¬ Touch G P z)
    (h : Reached G P (r :: t)) :
    ∃ d, r :: t = (r :: d) ++ x :: B ∧ (r :: d).Perm A := by
  obtain ⟨D, hD⟩ := fixed_suffix (show (x :: B).IsSuffix P from ⟨A, he.symm⟩) hb h
  have hperm := reached_perm h
  rw [← hD, he] at hperm
  have hd := (List.perm_append_right_iff (x :: B)).mp hperm
  cases D with
  | nil => have := hd.length_eq; simp at this; omega
  | cons v d =>
    have : v = r := (List.cons.inj hD).1
    subst v
    exact ⟨d, hD.symm, hd⟩

/-- Close a simple segment by the edge from its last vertex to its first. -/
private theorem close_prefix {r x : V} {d : List V} (hadj : G.Adj r x)
    (hc : ((r :: d) ++ [x]).IsChain G.Adj) (hd : ((r :: d) ++ [x]).Nodup)
    (hlen : 2 ≤ (r :: d).length) :
    ∃ p : G.Walk x x, p.IsCycle ∧ ∀ v ∈ r :: d, v ∈ p.support := by
  let l := (r :: d) ++ [x]
  have hn : l ≠ [] := by simp [l]
  have hhead : l.head hn = r := rfl
  have hlast : l.getLast hn = x := List.getLast_append_singleton _
  let q : G.Walk r x := (Walk.ofSupport l hn hc).copy hhead hlast
  have hqs : q.support = (r :: d) ++ [x] :=
    (Walk.support_copy _ hhead hlast).trans (Walk.support_ofSupport hn hc)
  have hqp : q.IsPath := Walk.IsPath.mk' (by rwa [hqs])
  let p := q.cons hadj.symm
  refine ⟨p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [p] using hqp, ?_⟩, ?_⟩
  · have h := q.length_support
    rw [hqs, List.length_append] at h
    simp only [List.length_singleton] at h
    simp only [p, Walk.length_cons]
    omega
  · intro v hv
    apply List.mem_cons_of_mem x
    rw [hqs]
    exact List.mem_append_left _ hv

open scoped Classical in
private theorem endpoint_cycle [Fintype V] (hp : Longest G P) (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ ∀ v, Endpoint G P v → v ∈ p.support := by
  obtain ⟨A, x, B, he, hlen, ⟨r, ⟨t, hr⟩, hadj⟩, hb⟩ := pivot_split hp hdeg
  obtain ⟨d, hdt, hd⟩ := prefix_perm he hlen hb hr
  have h : Reached G P ((r :: d) ++ x :: B) := hdt ▸ hr
  have hc := (List.isChain_split.mp (reached_chain h hp.chain)).1
  have hn := (reached_perm h).nodup_iff.mpr hp.nodup
  have hn' : (((r :: d) ++ [x]) ++ B).Nodup := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hn
  obtain ⟨p, hcy, hmem⟩ := close_prefix hadj hc hn'.of_append_left (hd.length_eq ▸ hlen)
  refine ⟨x, p, hcy, ?_⟩
  rintro v ⟨t', hv⟩
  obtain ⟨d', _, hd'⟩ := prefix_perm he hlen hb hv
  exact hmem v ((hd'.trans hd.symm).subset List.mem_cons_self)

end PosaProof

open PosaProof

open scoped Classical in
/-- In a finite graph of minimum degree at least two, the movable endpoints of
rotations of a longest path lie on one simple cycle, and together with all their
neighbors occupy at most three times as many vertices as there are endpoints. -/
theorem posa {V : Type*} [Fintype V] (G : SimpleGraph V) [Nonempty V]
    (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ (u : V) (p : G.Walk u u) (S M : Finset V), p.IsCycle ∧ S.Nonempty ∧
      S ⊆ p.support.toFinset ∧ S ⊆ M ∧ M.card ≤ 3 * S.card ∧
      (∀ v ∈ S, ∀ w, G.Adj v w → w ∈ M) := by
  classical
  obtain ⟨P, hp⟩ := exists_longest G
  obtain ⟨u, p, hcy, hmem⟩ := endpoint_cycle hp hdeg
  obtain ⟨M, hsub, hcard, hnb⟩ := small_neighborhood hp
  have hne : (ends G P).Nonempty := by
    obtain ⟨r, t, he⟩ := List.exists_cons_of_ne_nil hp.ne_nil
    refine ⟨r, mem_ends.mpr ⟨t, ?_⟩⟩
    rw [← he]
    exact Reached.start
  exact ⟨u, p, ends G P, M, hcy, hne,
    fun v hv ↦ List.mem_toFinset.mpr (hmem v (mem_ends.mp hv)), hsub, hcard, hnb⟩

end Erdos184.Core
