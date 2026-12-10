import Submission.Basic

/-!
# Bipartiteness of a finite union of balls

The paths used to color a component need not stay in the union of balls.  A finite
auxiliary graph on the centers gives sufficiently short paths in the ambient graph.
-/

namespace Erdos74Proof

open SimpleGraph

universe u v
variable {V : Type u}

/-- Centers are joined when a walk of length at most `2 * r + 1` joins them. -/
private def centerGraph (G : SimpleGraph V) (S : Finset V) (r : ℕ) : SimpleGraph S where
  Adj a b := a ≠ b ∧ ∃ p : G.Walk (a : V) (b : V), p.length ≤ 2 * r + 1
  symm := ⟨by
    rintro a b ⟨hne, p, hp⟩
    exact ⟨hne.symm, p.reverse, by simpa using hp⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

/-- Lift a walk of centers to an ambient walk, with at most `2 * r + 1` edges
for each auxiliary edge. -/
private theorem centerGraph_walk_bound (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    {a b : S} (p : (centerGraph G S r).Walk a b) :
    ∃ q : G.Walk (a : V) (b : V), q.length ≤ p.length * (2 * r + 1) := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a b c hab p ih =>
    obtain ⟨q, hq⟩ := hab.2
    obtain ⟨q', hq'⟩ := ih
    refine ⟨q.append q', ?_⟩
    simp only [Walk.length_append, Walk.length_cons]
    calc
      q.length + q'.length ≤ (2 * r + 1) + p.length * (2 * r + 1) :=
        Nat.add_le_add hq hq'
      _ = (p.length + 1) * (2 * r + 1) := by ring

/-- Connected vertices of the union of balls have a short connecting walk in the
ambient graph.  This does not assert that this walk stays in `Near G S r`. -/
theorem near_walk_bound (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    {a b : Near G S r} (hab : (G.induce (Near G S r)).Reachable a b) :
    ∃ p : G.Walk (a : V) (b : V), p.length ≤ (S.card + 1) * (2 * r + 1) := by
  classical
  have hcenters : ∀ x : Near G S r,
      ∃ c : S, ∃ p : G.Walk (x : V) (c : V), p.length ≤ r := by
    intro x
    obtain ⟨c, hc, p, hp⟩ := x.property
    exact ⟨⟨c, hc⟩, p, hp⟩
  choose c p hp using hcenters
  have hadj : ∀ {x y : Near G S r}, (G.induce (Near G S r)).Adj x y →
      (centerGraph G S r).Reachable (c x) (c y) := by
    intro x y hxy
    change G.Adj (x : V) (y : V) at hxy
    by_cases h : c x = c y
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      refine ⟨h, ((p x).reverse.concat hxy).append (p y), ?_⟩
      simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
      have hx := hp x
      have hy := hp y
      omega
  have hreach : (centerGraph G S r).Reachable (c a) (c b) := by
    obtain ⟨w⟩ := hab
    induction w with
    | nil => exact .rfl
    | cons hxy w ih => exact (hadj hxy).trans ih
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  obtain ⟨q', hq'⟩ := centerGraph_walk_bound G S r q
  have hcard : q.length ≤ S.card := by
    have := hq.length_lt
    simpa using this.le
  have hmul := Nat.mul_le_mul_right (2 * r + 1) hcard
  refine ⟨(p a).append (q'.append (p b).reverse), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have ha := hp a
  have hb := hp b
  nlinarith

/-- If each component has bounded connecting walks in an ambient graph without
short odd closed walks, path parity supplies a two-coloring. -/
private theorem colorable_of_bounded_walks {W : Type v} (G : SimpleGraph V)
    (H : SimpleGraph W) (f : H →g G) (R : ℕ)
    (h : ShortOddFree G (2 * R + 1))
    (hbound : ∀ a b, H.Reachable a b →
      ∃ p : G.Walk (f a) (f b), p.length ≤ R) : H.Colorable 2 := by
  classical
  apply SimpleGraph.colorable_iff_forall_connectedComponent.mpr
  intro C
  obtain ⟨a, ha⟩ := C.nonempty_supp
  have hpaths : ∀ b : C, ∃ p : G.Walk (f a) (f b.val), p.length ≤ R := by
    intro b
    exact hbound a b.val (C.reachable_of_mem_supp ha b.property)
  choose p hp using hpaths
  refine ⟨SimpleGraph.Coloring.mk
    (fun b => (⟨(p b).length % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
  intro b c hbc heq
  change H.Adj b.val c.val at hbc
  have hparity : (p b).length % 2 = (p c).length % 2 := congrArg Fin.val heq
  have heven := h (f a) (((p b).concat (f.map_rel hbc)).append (p c).reverse) (by
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have hb := hp b
    have hc := hp c
    omega)
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse,
    Nat.even_iff] at heven
  omega

/-- A union of finitely many radius-`r` balls is bipartite if the ambient graph
has no odd closed walk up to `ballBound S.card r`. -/
theorem near_bipartite (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (h : ShortOddFree G (ballBound S.card r)) :
    (G.induce (Near G S r)).Colorable 2 := by
  apply colorable_of_bounded_walks G (G.induce (Near G S r))
    (Embedding.induce (Near G S r)).toHom ((S.card + 1) * (2 * r + 1))
  · simpa only [ballBound, Nat.mul_assoc] using h
  · intro a b hab
    exact near_walk_bound G S r hab

/-- Finite graphs without short odd closed walks are bipartite. -/
theorem finite_bipartite [Fintype V] (G : SimpleGraph V)
    (h : ShortOddFree G (2 * (Fintype.card V + 1) + 1)) : G.Colorable 2 := by
  classical
  let f : G →g G.induce (Near G Finset.univ 0) :=
    { toFun := fun a => ⟨a, a, Finset.mem_univ a, .nil, by simp⟩
      map_rel' := fun hab => hab }
  apply SimpleGraph.Colorable.of_hom f
  apply near_bipartite G Finset.univ 0
  simpa [ballBound] using h

end Erdos74Proof
