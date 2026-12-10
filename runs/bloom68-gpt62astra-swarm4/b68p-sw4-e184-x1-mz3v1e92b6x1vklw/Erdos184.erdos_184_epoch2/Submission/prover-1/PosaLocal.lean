import FormalConjecturesUtil

/-!
# Pósa localization on a single cycle

We write paths tip first. A rotation reverses precisely the segment strictly before its
pivot. This gives both a bound on the neighbors of all reachable tips and a common segment
(on the level of vertex sets) that can be closed to a simple cycle.

The main API is `localization`. Use `localization_with_instances` to select specific
instances for finset operations and degree. `localization_of_two_le_degree` omits the
low-degree alternative when a pointwise degree bound is available.
-/

namespace Erdos184.PosaLocal

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

private theorem max_nat_of_bounded {P : ℕ → Prop} {N : ℕ} (hne : ∃ n, P n)
    (hb : ∀ {n}, P n → n ≤ N) : ∃ m, P m ∧ ∀ {n}, P n → n ≤ m := by
  obtain ⟨k, hk⟩ := hne
  exact ⟨Nat.findGreatest P N, Nat.findGreatest_spec (hb hk) hk,
    fun hn ↦ Nat.le_findGreatest (hb hn) hn⟩

private structure Longest (G : SimpleGraph V) (L : List V) : Prop where
  chain : L.IsChain G.Adj
  nodup : L.Nodup
  max : ∀ Q : List V, Q.IsChain G.Adj → Q.Nodup → Q.length ≤ L.length

private theorem exists_longest [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (a : V) (A : List V), Longest G (a :: A) := by
  let P : ℕ → Prop := fun n ↦ ∃ L : List V, L.IsChain G.Adj ∧ L.Nodup ∧ L.length = n
  have h1 : P 1 := ⟨[Classical.arbitrary V], by simp, by simp, rfl⟩
  have hb {n} : P n → n ≤ Fintype.card V := fun ⟨L, _, hd, he⟩ ↦ he ▸ hd.length_le_card
  obtain ⟨m, ⟨L, hc, hd, he⟩, hmax⟩ := max_nat_of_bounded (P := P) ⟨1, h1⟩ hb
  have hm := hmax h1
  cases L with
  | nil => simp at he; omega
  | cons a A =>
    exact ⟨a, A, hc, hd, fun Q hQ hdQ ↦ he ▸ hmax ⟨Q, hQ, hdQ, rfl⟩⟩

/-- Lists reachable by rotations; the last vertex (the fixed end) never moves. -/
private inductive Reach (G : SimpleGraph V) (P : List V) : List V → Prop
  | base : Reach G P P
  | rot {a x : V} {A B : List V} : Reach G P ((a :: A) ++ x :: B) → G.Adj a x →
      Reach G P ((a :: A).reverse ++ x :: B)

/-- The only new consecutive pair is the old tip followed by the pivot. -/
private theorem rotate_chain {R : V → V → Prop} (hs : ∀ {u v}, R u v → R v u)
    {a x : V} {A B : List V} (hc : ((a :: A) ++ x :: B).IsChain R) (hx : R a x) :
    ((a :: A).reverse ++ x :: B).IsChain R := by
  apply List.IsChain.append
  · exact List.isChain_reverse.mpr (hc.left_of_append.imp fun _ _ h ↦ hs h)
  · exact hc.right_of_append
  · simpa using hx

variable {P Q : List V}

private theorem Reach.perm (h : Reach G P Q) : Q.Perm P := by
  induction h with
  | base => rfl
  | @rot a x A B _ _ ih => exact ((a :: A).reverse_perm.append_right (x :: B)).trans ih

private theorem Reach.longest (h : Reach G P Q) (hm : Longest G P) : Longest G Q := by
  refine ⟨?_, h.perm.nodup_iff.mpr hm.nodup, ?_⟩
  · induction h with
    | base => exact hm.chain
    | rot _ hx ih => exact rotate_chain (fun {_ _} h ↦ h.symm) ih hx
  · rw [h.perm.length_eq]
    exact hm.max

private theorem Longest.split_neighbor {a x : V} {L : List V} (hm : Longest G (a :: L))
    (hax : G.Adj a x) : ∃ A B, L = A ++ x :: B := by
  have hx : x ∈ a :: L := by
    by_contra hn
    have hh := hm.max (x :: a :: L) (hm.chain.cons_cons hax.symm)
      (List.nodup_cons.mpr ⟨hn, hm.nodup⟩)
    simp at hh
  exact List.mem_iff_append.mp ((List.mem_cons.mp hx).resolve_left hax.ne.symm)

variable [Fintype V]

private noncomputable def tips (G : SimpleGraph V) (P : List V) : Finset V :=
  Finset.univ.filter (fun v ↦ ∃ A, Reach G P (v :: A))

private theorem mem_tips {v : V} : v ∈ tips G P ↔ ∃ A, Reach G P (v :: A) := by simp [tips]

private theorem Reach.head_mem_tips (h : Reach G P Q) (hn : Q ≠ []) : Q.head hn ∈ tips G P := by
  cases Q with
  | nil => contradiction
  | cons a A => exact mem_tips.mpr ⟨A, h⟩

private theorem new_tip_mem {a x : V} {A B : List V} (h : Reach G P ((a :: A) ++ x :: B))
    (ha : G.Adj a x) : (a :: A).getLast (by simp) ∈ tips G P := by
  have hn : (a :: A).reverse ≠ [] := by simp
  have he : ((a :: A).reverse ++ x :: B).head (by simp) = (a :: A).getLast (by simp) :=
    (List.head_append_of_ne_nil hn).trans (List.head_reverse hn)
  exact he ▸ (h.rot ha).head_mem_tips (by simp)

private theorem tip_pivot {a x : V} (hm : Longest G P) (ha : a ∈ tips G P) (hx : G.Adj a x) :
    ∃ A B : List V, Reach G P ((a :: A) ++ x :: B) := by
  obtain ⟨L, hr⟩ := mem_tips.mp ha
  obtain ⟨A, B, rfl⟩ := (hr.longest hm).split_neighbor hx
  exact ⟨A, B, hr⟩

/-- The vertices outside `S` adjacent to at least one vertex of `S`. -/
noncomputable def externalNeighbors (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun x ↦ x ∉ S ∧ ∃ u ∈ S, G.Adj u x)

@[simp] theorem mem_externalNeighbors {S : Finset V} {x : V} :
    x ∈ externalNeighbors G S ↔ x ∉ S ∧ ∃ u ∈ S, G.Adj u x := by simp [externalNeighbors]

/-- Equivalent description by the union of the ordinary neighbor finsets. -/
theorem externalNeighbors_eq_biUnion_sdiff (G : SimpleGraph V) [DecidableEq V] [G.LocallyFinite]
    (S : Finset V) :
    externalNeighbors G S = (S.biUnion fun u ↦ G.neighborFinset u) \ S := by
  ext x
  simp [and_comm]

/-- A path edge incident to `S` must have its other end in `T`. -/
private def Guard (S T : Finset V) (u v : V) : Prop :=
  (u ∈ S → v ∈ T) ∧ (v ∈ S → u ∈ T)

private theorem pivot_guard {T : Finset V} {a x : V} {A B : List V}
    (hr : Reach G P ((a :: A) ++ x :: B)) (hx : G.Adj a x)
    (hc : ((a :: A) ++ x :: B).IsChain (Guard (tips G P) T)) : x ∈ T :=
  (hc.rel_getLast_head_of_append (by simp) (by simp)).1 (new_tip_mem hr hx)

private theorem Reach.guard {T : Finset V} (hr : Reach G P Q) (hST : tips G P ⊆ T)
    (hP : P.IsChain (Guard (tips G P) T)) : Q.IsChain (Guard (tips G P) T) := by
  induction hr with
  | base => exact hP
  | @rot a x A B r h ih =>
    have ha : a ∈ tips G P := mem_tips.mpr ⟨A ++ x :: B, r⟩
    exact rotate_chain (fun {_ _} h ↦ ⟨h.2, h.1⟩) ih
      ⟨fun _ ↦ pivot_guard r h ih, fun _ ↦ hST ha⟩

private theorem external_card (hm : Longest G P) :
    (externalNeighbors G (tips G P)).card ≤ 2 * (tips G P).card := by
  let S := tips G P
  let prev (v : V) := P.getD (P.idxOf v - 1) v
  let next (v : V) := P.getD (P.idxOf v + 1) v
  let W := S.image prev ∪ S.image next
  let T := S ∪ W
  have hp {u} (hu : u ∈ S) : prev u ∈ T :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))
  have hn {u} (hu : u ∈ S) : next u ∈ T :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
  have hP : P.IsChain (Guard S T) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have hi' : i < P.length := by omega
    constructor
    · intro hz
      simpa only [next, hm.nodup.idxOf_getElem i hi', List.getD_eq_getElem _ _ hi] using hn hz
    · intro hz
      simpa only [prev, hm.nodup.idxOf_getElem (i + 1) hi, Nat.add_sub_cancel,
        List.getD_eq_getElem _ _ hi'] using hp hz
  have hW : externalNeighbors G S ⊆ W := by
    intro x hx
    obtain ⟨ho, a, ha, hax⟩ := mem_externalNeighbors.mp hx
    obtain ⟨A, B, hr⟩ := tip_pivot hm ha hax
    have hxT : x ∈ T := pivot_guard hr hax (hr.guard Finset.subset_union_left hP)
    exact (Finset.mem_union.mp hxT).resolve_left ho
  calc
    _ ≤ W.card := Finset.card_le_card hW
    _ ≤ (S.image prev).card + (S.image next).card := Finset.card_union_le ..
    _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by rw [two_mul]

/-- A legal pivot at index `n` (counting the tip as index zero). -/
private def Admits (G : SimpleGraph V) (P : List V) (n : ℕ) : Prop :=
  ∃ (a x : V) (A B : List V), Reach G P ((a :: A) ++ x :: B) ∧ G.Adj a x ∧ (a :: A).length = n

omit [Fintype V] in
private theorem exists_max_pivot {u : V} [Fintype (G.neighborSet u)] {L : List V} (hm : Longest G (u :: L))
    (hd : 1 < G.degree u) :
    ∃ m, 2 ≤ m ∧ Admits G (u :: L) m ∧ ∀ {n}, Admits G (u :: L) n → n ≤ m := by
  obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne (s := G.neighborFinset u) hd (L.headD u)
  have hux := (G.mem_neighborFinset u x).mp hx
  obtain ⟨A, B, he⟩ := hm.split_neighbor hux
  have hA : A ≠ [] := by
    rintro rfl
    exact hne (by simp [he])
  have hdeep : 2 ≤ (u :: A).length := by cases A <;> simp_all
  have hr : Reach G (u :: L) ((u :: A) ++ x :: B) := by rw [he]; exact .base
  have hw : Admits G (u :: L) (u :: A).length := ⟨u, x, A, B, hr, hux, rfl⟩
  have hb {n} (hn : Admits G (u :: L) n) : n ≤ (u :: L).length := by
    obtain ⟨v, y, C, D, r, _, rfl⟩ := hn
    rw [← r.perm.length_eq, List.length_append]
    omega
  obtain ⟨m, hm', hmax⟩ := max_nat_of_bounded ⟨_, hw⟩ hb
  exact ⟨m, hdeep.trans (hmax hw), hm', hmax⟩

omit [Fintype V] in
/-- No rotation can change the set of the first `m+1` vertices when `m` bounds pivot indices. -/
private theorem Reach.take_perm {m : ℕ} (hr : Reach G P Q) (hb : ∀ {n}, Admits G P n → n ≤ m) :
    (Q.take (m + 1)).Perm (P.take (m + 1)) := by
  induction hr with
  | base => rfl
  | @rot a x A B r hx ih =>
    have h : (a :: A).length ≤ m := hb ⟨a, x, A, B, r, hx, rfl⟩
    have h' := Nat.le_succ_of_le h
    apply List.Perm.trans _ ih
    simp only [List.take_append, List.length_reverse]
    rw [List.take_of_length_le (l := (a :: A).reverse) (by simpa only [List.length_reverse] using h'),
      List.take_of_length_le h']
    exact (a :: A).reverse_perm.append_right _

private theorem cover_take [DecidableEq V] {m : ℕ} (hm : Longest G P) (hb : ∀ {n}, Admits G P n → n ≤ m) :
    tips G P ∪ externalNeighbors G (tips G P) ⊆ (P.take (m + 1)).toFinset := by
  intro x hx
  apply List.mem_toFinset.mpr
  rcases Finset.mem_union.mp hx with hs | he
  · obtain ⟨A, r⟩ := mem_tips.mp hs
    exact (r.take_perm hb).mem_iff.mp (by simp)
  · obtain ⟨_, a, ha, hax⟩ := mem_externalNeighbors.mp he
    obtain ⟨A, B, r⟩ := tip_pivot hm ha hax
    have h : (a :: A).length ≤ m := hb ⟨a, x, A, B, r, hax, rfl⟩
    apply (r.take_perm hb).mem_iff.mp
    rw [List.take_append, show m + 1 - (a :: A).length = (m - (a :: A).length) + 1 by omega,
      List.take_succ_cons]
    exact List.mem_append_right _ List.mem_cons_self

omit [Fintype V] in
private theorem segment_walk {a x : V} (A : List V) (hc : ((a :: A) ++ [x]).IsChain G.Adj) :
    ∃ p : G.Walk a x, p.support = (a :: A) ++ [x] := by
  induction A generalizing a with
  | nil => exact ⟨.cons hc.rel .nil, rfl⟩
  | cons b A ih =>
    obtain ⟨q, hq⟩ := ih hc.tail
    exact ⟨.cons hc.rel q, by simp [hq]⟩

omit [Fintype V] in
private theorem close_pivot [DecidableEq V] {a x : V} {A B : List V} (hm : Longest G P)
    (r : Reach G P ((a :: A) ++ x :: B)) (hx : G.Adj a x) (hd : 2 ≤ (a :: A).length) :
    ∃ p : G.Walk x x, p.IsCycle ∧ ((a :: A) ++ [x]).toFinset ⊆ p.support.toFinset := by
  have hQ := r.longest hm
  obtain ⟨q, hq⟩ := segment_walk A (List.isChain_split.mp hQ.chain).1
  have he : ((a :: A) ++ [x]) ++ B = (a :: A) ++ x :: B := by simp
  have hnd := he ▸ hQ.nodup
  have hp : q.IsPath := Walk.IsPath.mk' (by rw [hq]; exact List.Nodup.of_append_left hnd)
  have hl := q.length_support
  rw [hq, List.length_append, List.length_singleton] at hl
  refine ⟨.cons hx.symm q, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa using hp
  · simp only [Walk.length_cons]; omega
  · intro z hz
    apply List.mem_toFinset.mpr
    apply List.mem_cons_of_mem
    rwa [hq, ← List.mem_toFinset]

/-- **Pósa localization.** A graph of minimum degree at least two has a nonempty set with
small external neighborhood such that the set and its entire neighborhood lie on *one*
simple cycle. The disjunctive form also handles graphs with isolated vertices or leaves. -/
theorem localization_with_instances [Nonempty V] (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] :
    (∃ v, G.degree v ≤ 1) ∨
      ∃ (S : Finset V) (a : V) (p : G.Walk a a), S.Nonempty ∧ p.IsCycle ∧
        (externalNeighbors G S).card ≤ 2 * S.card ∧ S ∪ externalNeighbors G S ⊆ p.support.toFinset := by
  by_cases h : ∃ v, G.degree v ≤ 1
  · exact Or.inl h
  right
  obtain ⟨u, L, hm⟩ := exists_longest G
  obtain ⟨m, hm2, ⟨a, x, A, B, r, hx, hlen⟩, hb⟩ :=
    exists_max_pivot hm (lt_of_not_ge (fun hu ↦ h ⟨u, hu⟩))
  obtain ⟨p, hp, hcp⟩ := close_pivot hm r hx (hlen ▸ hm2)
  refine ⟨tips G (u :: L), x, p, ⟨u, mem_tips.mpr ⟨L, .base⟩⟩, hp, external_card hm, ?_⟩
  have he : (((a :: A) ++ x :: B).take (m + 1)) = (a :: A) ++ [x] := by
    rw [← hlen, List.take_append, List.take_of_length_le (Nat.le_succ _)]
    simp
  intro z hz
  apply hcp
  apply List.mem_toFinset.mpr
  rw [← he]
  exact (r.take_perm hb).mem_iff.mpr (List.mem_toFinset.mp (cover_take hm hb hz))

/-- Instance-free form for arbitrary nonempty finite graphs, using classical finset operations. -/
theorem localization [Nonempty V] (G : SimpleGraph V) :
    (∃ v, G.degree v ≤ 1) ∨
      ∃ (S : Finset V) (a : V) (p : G.Walk a a), S.Nonempty ∧ p.IsCycle ∧
        (externalNeighbors G S).card ≤ 2 * S.card ∧ S ∪ externalNeighbors G S ⊆ p.support.toFinset :=
  localization_with_instances G

/-- The nondegenerate branch, with a pointwise minimum-degree hypothesis. -/
theorem localization_of_two_le_degree [Nonempty V] (G : SimpleGraph V) [DecidableEq V]
    [G.LocallyFinite] (hd : ∀ v, 2 ≤ G.degree v) :
    ∃ (S : Finset V) (a : V) (p : G.Walk a a), S.Nonempty ∧ p.IsCycle ∧
      (externalNeighbors G S).card ≤ 2 * S.card ∧ S ∪ externalNeighbors G S ⊆ p.support.toFinset :=
  (localization_with_instances G).resolve_left (fun ⟨v, hv⟩ ↦ by have := hd v; omega)

end Erdos184.PosaLocal
