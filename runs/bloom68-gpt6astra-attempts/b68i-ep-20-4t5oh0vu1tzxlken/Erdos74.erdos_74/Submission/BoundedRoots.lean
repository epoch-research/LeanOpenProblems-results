import FormalConjecturesUtil

/-!
# Bipartiteness from a bounded-radius cover by finitely many roots

If every vertex of a graph has a walk of length at most `R` to one of at most
`t` roots, any two vertices in the same connected component can be joined by
a walk of length at most `boundedRootsDiameter t R = (2 * R + 1) * t + 2 * R`.
Consequently, if the graph is not bipartite, it has an odd closed walk of length
at most `boundedRootsBound t R = 2 * boundedRootsDiameter t R + 1`.

Only the set of roots is finite. The ambient vertex type may be infinite.
The bounds are computable natural-number functions. Walks may repeat vertices
and edges; no cycle hypothesis is used. This file is independent of
`Submission.Spec`.
-/

namespace Erdos74Aux

open SimpleGraph

universe u v

/-- A uniform bound for walks between reachable vertices in a graph covered by
at most `t` balls of radius `R`. -/
def boundedRootsDiameter (t R : ℕ) : ℕ := (2 * R + 1) * t + 2 * R

/-- An odd-closed-walk bound for a graph covered by at most `t` balls of radius `R`. -/
def boundedRootsBound (t R : ℕ) : ℕ := 2 * boundedRootsDiameter t R + 1

/-- Replacing each edge of an auxiliary walk by a walk of length at most `L`
multiplies the length by at most `L`. -/
private theorem exists_walk_length_le_mul
    {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : W → V) (L : ℕ)
    (hedge : ∀ {a b}, H.Adj a b → ∃ p : G.Walk (f a) (f b), p.length ≤ L)
    {a b : W} (q : H.Walk a b) :
    ∃ p : G.Walk (f a) (f b), p.length ≤ L * q.length := by
  induction q with
  | nil => exact ⟨Walk.nil, by simp⟩
  | cons h q ih =>
      obtain ⟨e, he⟩ := hedge h
      obtain ⟨p, hp⟩ := ih
      refine ⟨e.append p, ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- The bounded-root cover bounds distances within each connected component.
No finiteness assumption on `V` is required. -/
theorem exists_walk_length_le_of_bounded_roots
    {V : Type u} (G : SimpleGraph V) (T : Finset V) (t R : ℕ)
    (hT : T.card ≤ t)
    (hcover : ∀ x, ∃ r ∈ T, ∃ p : G.Walk x r, p.length ≤ R)
    {x y : V} (hxy : G.Reachable x y) :
    ∃ p : G.Walk x y, p.length ≤ boundedRootsDiameter t R := by
  classical
  choose root hroot spoke hspoke using hcover
  let r : V → {a // a ∈ T} := fun x => ⟨root x, hroot x⟩
  -- Distinct roots are adjacent when a short walk connects them.
  let H : SimpleGraph {a // a ∈ T} := {
    Adj := fun a b => a ≠ b ∧ ∃ p : G.Walk a.val b.val, p.length ≤ 2 * R + 1
    symm := ⟨by
      rintro a b ⟨hne, p, hp⟩
      exact ⟨hne.symm, p.reverse, by simpa using hp⟩⟩
    loopless := ⟨by
      intro a h
      exact h.1 rfl⟩ }
  have hedge : ∀ {a b}, G.Adj a b → H.Reachable (r a) (r b) := by
    intro a b hab
    by_cases hr : r a = r b
    · rw [hr]
    · apply Adj.reachable
      refine ⟨hr, ((spoke a).reverse.concat hab).append (spoke b), ?_⟩
      simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
      have ha := hspoke a
      have hb := hspoke b
      omega
  have hreach : H.Reachable (r x) (r y) := by
    obtain ⟨q⟩ := hxy
    induction q with
    | nil => exact Reachable.rfl
    | cons h q ih => exact (hedge h).trans ih
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  have hqlen : q.length ≤ t := by
    have hlt : q.length < T.card := by simpa using hq.length_lt
    omega
  obtain ⟨p, hp⟩ := exists_walk_length_le_mul G H Subtype.val (2 * R + 1)
    (fun h => h.2) q
  refine ⟨(spoke x).append (p.append (spoke y).reverse), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have hmul := Nat.mul_le_mul_left (2 * R + 1) hqlen
  have hx := hspoke x
  have hy := hspoke y
  unfold boundedRootsDiameter
  omega

/-- If reachable pairs have uniformly bounded connecting walks, evenness of
closed walks up to twice that bound plus one implies bipartiteness. -/
theorem isBipartite_of_bounded_component_walks
    {V : Type u} (G : SimpleGraph V) (D : ℕ)
    (hwalk : ∀ {x y}, G.Reachable x y → ∃ p : G.Walk x y, p.length ≤ D)
    (heven : ∀ x (p : G.Walk x x), p.length ≤ 2 * D + 1 → Even p.length) :
    G.IsBipartite := by
  classical
  apply colorable_iff_forall_connectedComponent.mpr
  intro c
  obtain ⟨x, hx⟩ := c.nonempty_supp
  have hpaths : ∀ a : c, ∃ p : G.Walk x a.val, p.length ≤ D := by
    intro a
    exact hwalk (c.reachable_of_mem_supp hx a.property)
  choose p hp using hpaths
  refine ⟨Coloring.mk
    (fun a => (⟨(p a).length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro a b hab heq
  have hmod : (p a).length % 2 = (p b).length % 2 := congrArg Fin.val heq
  have hab' : G.Adj a.val b.val := hab
  have hlen : (((p a).concat hab').append (p b).reverse).length ≤ 2 * D + 1 := by
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have ha := hp a
    have hb := hp b
    omega
  have he := heven x _ hlen
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, Nat.even_iff] at he
  omega

/-- Main geometric lemma, in the even-closed-walk formulation. Only the roots
are finite, not necessarily the graph. -/
theorem isBipartite_of_bounded_roots_of_even
    {V : Type u} (G : SimpleGraph V) (T : Finset V) (t R : ℕ)
    (hT : T.card ≤ t)
    (hcover : ∀ x, ∃ r ∈ T, ∃ p : G.Walk x r, p.length ≤ R)
    (heven : ∀ x (p : G.Walk x x), p.length ≤ boundedRootsBound t R → Even p.length) :
    G.IsBipartite := by
  apply isBipartite_of_bounded_component_walks G (boundedRootsDiameter t R)
  · exact fun hxy => exists_walk_length_le_of_bounded_roots G T t R hT hcover hxy
  · exact heven

/-- Main geometric lemma: absence of odd closed walks of length at most
`boundedRootsBound t R = 2 * ((2 * R + 1) * t + 2 * R) + 1` forces a graph
covered by at most `t` radius-`R` root neighborhoods to be bipartite.
There is no finiteness assumption on the ambient vertex type. -/
theorem isBipartite_of_bounded_roots
    {V : Type u} (G : SimpleGraph V) (T : Finset V) (t R : ℕ)
    (hT : T.card ≤ t)
    (hcover : ∀ x, ∃ r ∈ T, ∃ p : G.Walk x r, p.length ≤ R)
    (hnoOdd : ∀ x (p : G.Walk x x),
      p.length ≤ boundedRootsBound t R → ¬ Odd p.length) :
    G.IsBipartite := by
  apply isBipartite_of_bounded_roots_of_even G T t R hT hcover
  intro x p hp
  exact Nat.not_odd_iff_even.mp (hnoOdd x p hp)

/-- Contrapositive form of the bounded-root lemma, retaining an actual short
odd closed walk as the witness. -/
theorem exists_short_odd_closedWalk_of_bounded_roots
    {V : Type u} (G : SimpleGraph V) (T : Finset V) (t R : ℕ)
    (hT : T.card ≤ t)
    (hcover : ∀ x, ∃ r ∈ T, ∃ p : G.Walk x r, p.length ≤ R)
    (hnot : ¬ G.IsBipartite) :
    ∃ x, ∃ p : G.Walk x x, Odd p.length ∧ p.length ≤ boundedRootsBound t R := by
  classical
  by_contra h
  apply hnot
  apply isBipartite_of_bounded_roots G T t R hT hcover
  intro x p hp ho
  exact h ⟨x, p, ho, hp⟩

end Erdos74Aux
