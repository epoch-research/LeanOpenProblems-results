import FormalConjecturesUtil

/-!
# Pósa rotation with a closing cycle

On lists representing paths, we put the endpoint that can move at the head of
its list. A rotation reverses an initial segment, leaving the fixed endpoint
at the far end of the list.
-/

open scoped Classical

namespace EG184
namespace PosaProof

variable {V : Type*}

/-- A path obtainable from `P` by a sequence of rotations. The rotation with
pivot `v` breaks `y-v` and inserts `x-v`. Rotations that do nothing are omitted. -/
private inductive Rot (G : SimpleGraph V) (P : List V) : List V → Prop
  | base : Rot G P P
  | step {x y v : V} {s t : List V}
      (old : Rot G P (x :: (s ++ y :: v :: t))) (edge : G.Adj x v) :
      Rot G P (y :: (s.reverse ++ x :: v :: t))

variable {G : SimpleGraph V} {P Q : List V}

private theorem chain_rotate {E : V → V → Prop} (symm : ∀ a b, E a b → E b a)
    {x y v : V} {s t : List V} (h : (x :: (s ++ y :: v :: t)).IsChain E)
    (edge : E x v) : (y :: (s.reverse ++ x :: v :: t)).IsChain E := by
  obtain ⟨hp, _, ht⟩ := List.isChain_cons_append_cons_cons.mp h
  refine List.isChain_cons_append_cons_cons.mpr ⟨?_, edge, ht⟩
  have hr : (x :: (s ++ [y])).reverse.IsChain E :=
    List.isChain_reverse.mpr (hp.imp symm)
  simpa [List.reverse_cons] using hr

private theorem Rot.chain (h : Rot G P Q) (hP : P.IsChain G.Adj) : Q.IsChain G.Adj := by
  induction h with
  | base => exact hP
  | step _ edge ih => exact chain_rotate (fun _ _ e => e.symm) ih edge

private theorem Rot.perm (h : Rot G P Q) : Q.Perm P := by
  induction h with
  | base => exact .refl _
  | @step x y v s t _ _ ih =>
    apply List.Perm.trans _ ih
    have hp := ((x :: (s ++ [y])).reverse_perm).append_right (v :: t)
    simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil,
      List.cons_append, List.append_assoc, List.nil_append] using hp

private structure Longest (G : SimpleGraph V) (P : List V) : Prop where
  nodup : P.Nodup
  chain : P.IsChain G.Adj
  maximal : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P.length

private theorem exists_longest [Fintype V] (hG : G ≠ ⊥) :
    ∃ P : List V, Longest G P ∧ 2 ≤ P.length := by
  classical
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hG
  let S (n : ℕ) := ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.length = n
  have h₂ : S 2 := ⟨[a,b], by simp [hab.ne], List.isChain_pair.mpr hab, rfl⟩
  have hle : 2 ≤ Fintype.card V := by
    obtain ⟨L, hL, _, he⟩ := h₂
    exact he ▸ hL.length_le_card
  obtain ⟨P, hnodup, hchain, hlen⟩ := Nat.findGreatest_spec (P := S) hle h₂
  refine ⟨P, ⟨hnodup, hchain, ?_⟩, ?_⟩
  · intro L hL hc
    rw [hlen]
    exact Nat.le_findGreatest hL.length_le_card ⟨L, hL, hc, rfl⟩
  · rw [hlen]
    exact Nat.le_findGreatest hle h₂

/-- No endpoint of a rotated longest path has a neighbor outside the list. -/
private theorem Rot.neighbor_mem {x v : V} {t : List V} (h : Rot G P (x :: t))
    (hP : Longest G P) (hxv : G.Adj x v) : v ∈ x :: t := by
  by_contra! hnot
  have hn := h.perm.nodup_iff.mpr hP.nodup
  have hle := hP.maximal (v :: x :: t) (List.nodup_cons.mpr ⟨hnot, hn⟩)
    (.cons_cons hxv.symm (h.chain hP.chain))
  rw [← h.perm.length_eq] at hle
  simp at hle

private noncomputable def ends [Fintype V] (G : SimpleGraph V) (P : List V) : Finset V :=
  Finset.univ.filter (fun x => ∃ t : List V, Rot G P (x :: t))

private theorem mem_ends [Fintype V] {x : V} :
    x ∈ ends G P ↔ ∃ t : List V, Rot G P (x :: t) := by simp [ends]

private theorem Rot.head_mem [Fintype V] {x : V} {t : List V} (h : Rot G P (x :: t)) :
    x ∈ ends G P := mem_ends.mpr ⟨t, h⟩

/-- On a duplicate-free list, the next vertex (when it exists) is a function
of the current vertex. The values of this function elsewhere are immaterial. -/
private theorem exists_successor (L : List V) (hL : L.Nodup) :
    ∃ f : V → V, L.IsChain (fun a b => f a = b) := by
  classical
  induction L with
  | nil => exact ⟨id, .nil⟩
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hL
    obtain ⟨f, hf⟩ := ih ht
    cases t with
    | nil => exact ⟨id, .singleton a⟩
    | cons b t =>
      let g (v : V) := if v = a then b else f v
      refine ⟨g, .cons_cons (by simp [g]) ?_⟩
      apply hf.imp_of_mem_imp
      intro x y hx _ hxy
      have hne : x ≠ a := fun he => ha (he ▸ hx)
      simpa [g, hne] using hxy

/-- The invariant on *each consecutive pair* of each rotated path: its
vertices in `R` have their path-neighbors in `B`. -/
private def Guard (R B : Finset V) (a b : V) : Prop :=
  (a ∈ R → b ∈ B) ∧ (b ∈ R → a ∈ B)

private theorem Rot.guards [Fintype V] {B : Finset V} (h : Rot G P Q)
    (sub : ends G P ⊆ B) (base : P.IsChain (Guard (ends G P) B)) :
    Q.IsChain (Guard (ends G P) B) := by
  induction h with
  | base => exact base
  | @step x y v s t old edge ih =>
    -- `y` becomes an endpoint, so the old edge `y-v` puts `v` in `B`.
    have hy := (old.step edge).head_mem
    have hyv : Guard (ends G P) B y v := (List.isChain_cons_append_cons_cons.mp ih).2.1
    apply chain_rotate (fun _ _ h => ⟨h.2, h.1⟩) ih
    exact ⟨fun _ => hyv.1 hy, fun _ => sub old.head_mem⟩

private theorem guarded_neighbor [Fintype V] {B : Finset V} (hP : Longest G P)
    (sub : ends G P ⊆ B) (base : P.IsChain (Guard (ends G P) B))
    {x v : V} (hx : x ∈ ends G P) (edge : G.Adj x v) : v ∈ B := by
  obtain ⟨q, hq⟩ := mem_ends.mp hx
  have hv := (List.mem_cons.mp (hq.neighbor_mem hP edge)).resolve_left edge.ne.symm
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hv
  rcases s.eq_nil_or_concat' with rfl | ⟨a, y, rfl⟩
  · exact (List.isChain_cons_cons.mp (hq.guards sub base)).1.1 hx
  · have hq' : Rot G P (x :: (a ++ y :: v :: t)) := by simpa [List.append_assoc] using hq
    -- Rotating about `v` exhibits its old path-neighbor `y` as an endpoint.
    exact (List.isChain_cons_append_cons_cons.mp (hq'.guards sub base)).2.1.1
      (hq'.step edge).head_mem

private theorem closed_card [Fintype V] [DecidableEq V] (hP : Longest G P) :
    let R := ends G P
    (R ∪ R.biUnion (fun v => G.neighborFinset v)).card ≤ 3 * R.card := by
  classical
  let R := ends G P
  obtain ⟨f, hf⟩ := exists_successor P hP.nodup
  obtain ⟨g, hg'⟩ := exists_successor P.reverse (List.nodup_reverse.mpr hP.nodup)
  have hg := List.isChain_reverse.mp hg'
  let B := R ∪ R.image f ∪ R.image g
  have sub : R ⊆ B := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have base : P.IsChain (Guard R B) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b s t he
    have hf' := List.isChain_iff_forall_rel_of_append_cons_cons.mp hf he
    have hg' := List.isChain_iff_forall_rel_of_append_cons_cons.mp hg he
    refine ⟨fun ha => Finset.mem_union_left _ (Finset.mem_union_right _ ?_),
      fun hb => Finset.mem_union_right _ ?_⟩
    · exact hf' ▸ Finset.mem_image_of_mem f ha
    · exact hg' ▸ Finset.mem_image_of_mem g hb
  have inc : R ∪ R.biUnion (fun v => G.neighborFinset v) ⊆ B := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact sub h
    · obtain ⟨x, hx, hxv⟩ := Finset.mem_biUnion.mp h
      exact guarded_neighbor hP sub base hx ((G.mem_neighborFinset x v).mp hxv)
  calc
    _ ≤ B.card := Finset.card_le_card inc
    _ ≤ (R ∪ R.image f).card + (R.image g).card := Finset.card_union_le _ _
    _ ≤ 3 * R.card := by
      have h₁ := Finset.card_union_le R (R.image f)
      have h₂ : (R.image f).card ≤ R.card := Finset.card_image_le
      have h₃ : (R.image g).card ≤ R.card := Finset.card_image_le
      omega

/-- Select the rightmost entry satisfying a predicate. -/
private theorem last_witness {F : V → Prop} (L : List V) (h : ∃ v ∈ L, F v) :
    ∃ (u : V) (t : List V), (u :: t) <:+ L ∧ F u ∧ ∀ v ∈ t, ¬ F v := by
  classical
  induction L with
  | nil => simp at h
  | cons a l ih =>
    by_cases ht : ∃ v ∈ l, F v
    · obtain ⟨u, t, hs, hu, hlast⟩ := ih ht
      exact ⟨u, t, hs.trans (List.suffix_cons a l), hu, hlast⟩
    · refine ⟨a, l, List.suffix_rfl, ?_, fun v hv hf => ht ⟨v, hv, hf⟩⟩
      obtain ⟨v, hv, hf⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hf
      · exact (ht ⟨v, hv, hf⟩).elim

private theorem exists_boundary [Fintype V] (hP : Longest G P) (hlen : 2 ≤ P.length) :
    ∃ (u : V) (t : List V), (u :: t) <:+ P ∧ (∃ x ∈ ends G P, G.Adj x u) ∧
      ∀ v ∈ t, ¬ ∃ x ∈ ends G P, G.Adj x v := by
  apply last_witness
  cases P with
  | nil => simp at hlen
  | cons x l =>
    cases l with
    | nil => simp at hlen
    | cons y t => exact ⟨y, by simp, x, Rot.base.head_mem, hP.chain.rel⟩

/-- Everything at or after the rightmost possible pivot is fixed in every
rotation. (In the usual orientation of the path, this is a fixed prefix.) -/
private theorem Rot.fix_suffix [Fintype V] (h : Rot G P Q) {u : V} {t : List V}
    (base : (u :: t) <:+ P) (avoid : ∀ v ∈ t, ¬ ∃ x ∈ ends G P, G.Adj x v) :
    (u :: t) <:+ Q := by
  induction h with
  | base => exact base
  | @step x y v s w old edge ih =>
    have hnot : v ∉ t := fun hv => avoid v hv ⟨x, old.head_mem, edge⟩
    have hold : (v :: w) <:+ (x :: (s ++ y :: v :: w)) :=
      ⟨(x :: s) ++ [y], by simp [List.append_assoc]⟩
    have hkeep : (u :: t) <:+ (v :: w) := by
      rcases List.suffix_or_suffix_of_suffix ih hold with h | h
      · exact h
      · rcases List.suffix_cons_iff.mp h with he | h
        · rw [he]
        · exact (hnot (h.subset (by simp))).elim
    exact hkeep.trans ⟨(y :: s.reverse) ++ [x], by simp [List.append_assoc]⟩

/-- A reachable endpoint cannot be in the tail strictly beyond `u`, since
that entire tail occurs *after the head* even on a path realizing this endpoint. -/
private theorem end_not_in_tail [Fintype V] {u z : V} {t : List V} (hP : P.Nodup)
    (fixed : ∀ {Q}, Rot G P Q → (u :: t) <:+ Q) (hz : z ∈ ends G P) : z ∉ t := by
  obtain ⟨q, hq⟩ := mem_ends.mp hz
  have hs : t <:+ q := by
    rcases List.suffix_cons_iff.mp (fixed hq) with he | hs
    · rw [(List.cons.inj he).2]
    · exact (List.suffix_cons u t).trans hs
  exact fun hzt => (hq.perm.nodup_iff.mpr hP).notMem (hs.subset hzt)

private theorem cycle_segment [Fintype V] [DecidableEq V] (hP : Longest G P)
    (hlen : 2 ≤ P.length) (hd : ∀ v, G.degree v ≠ 1) :
    ∃ (L : List V) (hne : L ≠ []), (ends G P).Nonempty ∧ L.Nodup ∧ 3 ≤ L.length ∧
      L.IsChain G.Adj ∧ G.Adj (L.getLast hne) (L.head hne) ∧ ends G P ⊆ L.toFinset := by
  classical
  obtain ⟨u, t, hs, ⟨x, hx, edge⟩, avoid⟩ := exists_boundary hP hlen
  have fixed : ∀ {Q}, Rot G P Q → (u :: t) <:+ Q := fun hq => hq.fix_suffix hs avoid
  obtain ⟨q, hq⟩ := mem_ends.mp hx
  obtain ⟨s, he⟩ := fixed hq
  cases s with
  | nil => exact (edge.ne (List.cons.inj he).1.symm).elim
  | cons y s =>
    have hy : y = x := (List.cons.inj he).1
    subst y
    have hqeq : s ++ u :: t = q := (List.cons.inj he).2
    subst q
    let L := (x :: s) ++ [u]
    have splitL : L ++ t = x :: (s ++ u :: t) := by simp [L, List.append_assoc]
    have nd : L.Nodup := by
      have hn : (L ++ t).Nodup := by
        rw [splitL]
        exact hq.perm.nodup_iff.mpr hP.nodup
      exact (List.nodup_append.mp hn).1
    have hc : L.IsChain G.Adj := by
      apply List.IsChain.left_of_append (l₂ := t)
      rw [splitL]
      exact hq.chain hP.chain
    have cover : ends G P ⊆ L.toFinset := by
      intro z hz
      obtain ⟨q', hq'⟩ := mem_ends.mp hz
      have hm : z ∈ L ++ t := by
        rw [splitL]
        exact hq.perm.mem_iff.mpr (hq'.perm.mem_iff.mp (by simp))
      exact List.mem_toFinset.mpr ((List.mem_append.mp hm).resolve_right
        (end_not_in_tail hP.nodup fixed hz))
    have neighbors : G.neighborFinset x ⊆ L.toFinset := by
      intro v hv
      have hxv := (G.mem_neighborFinset x v).mp hv
      have hm := hq.neighbor_mem hP hxv
      rw [← splitL] at hm
      exact List.mem_toFinset.mpr ((List.mem_append.mp hm).resolve_right
        (fun hvt => avoid v hvt ⟨x, hx, hxv⟩))
    -- `L` contains `x` and all its neighbors. As `x` has a neighbor but does
    -- not have degree one, this rules out a degenerate two-vertex cycle.
    have bound := Finset.card_le_card (Finset.insert_subset (cover hx) neighbors)
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
      G.card_neighborFinset_eq_degree, List.toFinset_card_of_nodup nd] at bound
    have hpos := edge.degree_pos_left
    have hone := hd x
    refine ⟨L, by simp [L], ⟨x, hx⟩, nd, by omega, hc, ?_, cover⟩
    change G.Adj (((x :: s) ++ [u]).getLast _) x
    rw [List.getLast_concat]
    exact edge.symm

end PosaProof

open PosaProof

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- List version of the Pósa cycle lemma: the entries of the cycle `C` are
distinct, and its last entry is adjacent to its first. -/
theorem posa_cycle_list (G : SimpleGraph V) (hG : G ≠ ⊥) (hd : ∀ v, G.degree v ≠ 1) :
    ∃ (R : Finset V) (C : List V) (hne : C ≠ []), R.Nonempty ∧ C.Nodup ∧ 3 ≤ C.length ∧
      C.IsChain G.Adj ∧ G.Adj (C.getLast hne) (C.head hne) ∧ R ⊆ C.toFinset ∧
      (R ∪ R.biUnion (fun v => G.neighborFinset v)).card ≤ 3 * R.card := by
  obtain ⟨P, hP, hlen⟩ := exists_longest hG
  obtain ⟨C, hne, hR, hdC, hlenC, hc, hclose, hsub⟩ := cycle_segment hP hlen hd
  exact ⟨ends G P, C, hne, hR, hdC, hlenC, hc, hclose, hsub, closed_card hP⟩

/-- In a finite graph with an edge and no vertex of degree one, a simple cycle
contains a nonempty set `R` whose closed neighborhood has size at most `3 |R|`.
Isolated vertices are allowed. -/
theorem posa_cycle (G : SimpleGraph V) (hG : G ≠ ⊥) (hd : ∀ v, G.degree v ≠ 1) :
    ∃ (R : Finset V) (u : V) (C : G.Walk u u), R.Nonempty ∧ C.IsCycle ∧
      R ⊆ C.support.toFinset ∧ (R ∪ R.biUnion (fun v => G.neighborFinset v)).card ≤ 3 * R.card := by
  obtain ⟨R, L, hne, hR, hnd, hlen, hc, hclose, hsub, hcard⟩ := posa_cycle_list G hG hd
  let p := SimpleGraph.Walk.ofSupport L hne hc
  let C := p.cons hclose
  refine ⟨R, L.getLast hne, C, hR, ?_, ?_, hcard⟩
  · apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · have hp : p.IsPath := .mk' (by simpa [p] using hnd)
      simpa [C] using hp
    · simp only [C, p, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_ofSupport]
      omega
  · have hS : C.support = L.getLast hne :: L := by simp [C, p]
    rw [hS]
    exact hsub.trans (by simp)

end EG184
