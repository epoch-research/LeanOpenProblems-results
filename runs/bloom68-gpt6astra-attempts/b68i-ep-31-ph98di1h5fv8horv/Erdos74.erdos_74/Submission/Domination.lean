import FormalConjecturesUtil

/-!
# Finite radius covers and bipartiteness

A graph covered by radius-`r` walks to a finite set of `p` centers is bipartite
if every closed walk of length at most `(2 * r + 1) * (2 * p)` is even.
Only the center set has to be finite; the vertex type can be infinite.

The proof uses the graph on centers whose edges can be realized by walks of
length at most `2 * r + 1`. A simple path in this finite graph gives a walk
of length strictly less than `(2 * r + 1) * p` between any two reachable
vertices of the original graph. Coloring each component by the parity of
short walks from a fixed vertex finishes the proof.

This file is independent of `Submission.Spec`.
-/

namespace Erdos74Domination

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V} {S : Set V} {r : ℕ}

/-- The graph of short connections between centers. -/
private def centerGraph (G : SimpleGraph V) (S : Set V) (r : ℕ) : SimpleGraph S where
  Adj s t := s ≠ t ∧ ∃ w : G.Walk s.1 t.1, w.length ≤ 2 * r + 1
  symm := ⟨by
    rintro s t ⟨hne, w, hw⟩
    exact ⟨hne.symm, w.reverse, by simpa using hw⟩⟩
  loopless := ⟨by
    intro s h
    exact h.1 rfl⟩

/-- Lift a walk on centers, replacing each edge with its short realization. -/
private lemma lift_center_walk {s t : S} (w : (centerGraph G S r).Walk s t) :
    ∃ q : G.Walk s.1 t.1, q.length ≤ (2 * r + 1) * w.length := by
  induction w with
  | nil => exact ⟨.nil, by simp⟩
  | @cons s t z h w ih =>
    obtain ⟨a, ha⟩ := h.2
    obtain ⟨b, hb⟩ := ih
    refine ⟨a.append b, ?_⟩
    simp only [Walk.length_append, Walk.length_cons]
    nlinarith

/-- Sending each vertex to a nearby center preserves reachability. -/
private lemma centers_reachable (c : V → S) (q : ∀ v, G.Walk v (c v).1)
    (hq : ∀ v, (q v).length ≤ r) {a b : V} (w : G.Walk a b) :
    (centerGraph G S r).Reachable (c a) (c b) := by
  induction w with
  | nil => exact .rfl
  | @cons a b z h w ih =>
    apply Reachable.trans (v := c b) ?_ ih
    by_cases hc : c a = c b
    · rw [hc]
    · apply Adj.reachable
      refine ⟨hc, (q a).reverse.append (Walk.cons h (q b)), ?_⟩
      simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons]
      have ha := hq a
      have hb := hq b
      omega

/-- A finite radius cover bounds the length of a walk between reachable vertices.

In particular every connected component has diameter strictly less than
`(2 * r + 1) * S.ncard`. No finiteness assumption on the vertex type is needed.
-/
theorem exists_short_walk_of_radius_cover (hS : S.Finite)
    (hcover : ∀ v : V, ∃ s ∈ S, ∃ w : G.Walk v s, w.length ≤ r)
    {a b : V} (hab : G.Reachable a b) :
    ∃ w : G.Walk a b, w.length < (2 * r + 1) * S.ncard := by
  classical
  let := hS.fintype
  have hex : ∀ v : V, ∃ s : S, ∃ w : G.Walk v s.1, w.length ≤ r := by
    intro v
    obtain ⟨s, hs, w, hw⟩ := hcover v
    exact ⟨⟨s, hs⟩, w, hw⟩
  choose c q hq using hex
  have hc := centers_reachable c q hq hab.some
  obtain ⟨w, hw⟩ := hc.exists_isPath
  obtain ⟨t, ht⟩ := lift_center_walk w
  have hwcard : w.length < S.ncard := by
    simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using hw.length_lt
  refine ⟨(q a).append (t.append (q b).reverse), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have ha := hq a
  have hb := hq b
  have hm := Nat.mul_le_mul_left (2 * r + 1) (Nat.succ_le_of_lt hwcard)
  nlinarith

/-- A uniform strict bound on component diameters reduces bipartiteness to
checking evenness of closed walks of length at most twice that bound. -/
theorem isBipartite_of_bounded_reachable_walks {D : ℕ}
    (hdiam : ∀ a b : V, G.Reachable a b → ∃ w : G.Walk a b, w.length < D)
    (heven : ∀ a : V, ∀ w : G.Walk a a, w.length ≤ 2 * D → Even w.length) :
    G.IsBipartite := by
  classical
  apply colorable_iff_forall_connectedComponent.mpr
  intro C
  obtain ⟨a, ha⟩ := C.nonempty_supp
  have hex : ∀ v : C, ∃ w : G.Walk a v.1, w.length < D :=
    fun v => hdiam a v.1 (C.reachable_of_mem_supp ha v.property)
  choose q hq using hex
  refine ⟨Coloring.mk (fun v => (⟨(q v).length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro v w hvw heq
  have hp : (q v).length % 2 = (q w).length % 2 := congrArg Fin.val heq
  have hvw' : G.Adj v.1 w.1 := hvw
  let loop : G.Walk a a := ((q v).concat hvw').append (q w).reverse
  have hloop : loop.length ≤ 2 * D := by
    dsimp [loop]
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have hv := hq v
    have hw := hq w
    omega
  have he := heven a loop hloop
  have he' : ((q v).length + 1 + (q w).length) % 2 = 0 := by
    simpa only [loop, Walk.length_append, Walk.length_concat, Walk.length_reverse,
      Nat.even_iff] using he
  omega

/-- The finite-center domination lemma, in the form that all sufficiently short
closed walks are even. The cutoff is `(2 * r + 1) * (2 * S.ncard)`.

The chosen walks to centers can be arbitrary; shortest paths, a spanning
forest, and finiteness of the whole graph are not required.
-/
theorem isBipartite_of_radius_cover_of_even_closed_walks (hS : S.Finite)
    (hcover : ∀ v : V, ∃ s ∈ S, ∃ w : G.Walk v s, w.length ≤ r)
    (heven : ∀ a : V, ∀ w : G.Walk a a,
      w.length ≤ (2 * r + 1) * (2 * S.ncard) → Even w.length) :
    G.IsBipartite := by
  apply isBipartite_of_bounded_reachable_walks
    (D := (2 * r + 1) * S.ncard)
  · intro a b hab
    exact exists_short_walk_of_radius_cover hS hcover hab
  · intro a w hw
    apply heven a w
    nlinarith

/-- If a finite radius-`r` cover has `p` centers, excluding odd closed walks up
to length `(2 * r + 1) * (2 * p)` forces bipartiteness. -/
theorem isBipartite_of_radius_cover_of_no_odd_closed_walk (hS : S.Finite)
    (hcover : ∀ v : V, ∃ s ∈ S, ∃ w : G.Walk v s, w.length ≤ r)
    (hnoOdd : ∀ a : V, ∀ w : G.Walk a a,
      w.length ≤ (2 * r + 1) * (2 * S.ncard) → ¬ Odd w.length) :
    G.IsBipartite := by
  apply isBipartite_of_radius_cover_of_even_closed_walks hS hcover
  intro a w hw
  exact Nat.not_odd_iff_even.mp (hnoOdd a w hw)

/-- A version with an explicit upper bound `p` on the number of centers.
Thus `S.ncard = p` can be supplied via its `.le` consequence. -/
theorem isBipartite_of_radius_cover {p : ℕ} (hS : S.Finite)
    (hcard : S.ncard ≤ p)
    (hcover : ∀ v : V, ∃ s ∈ S, ∃ w : G.Walk v s, w.length ≤ r)
    (hnoOdd : ∀ a : V, ∀ w : G.Walk a a,
      w.length ≤ (2 * r + 1) * (2 * p) → ¬ Odd w.length) :
    G.IsBipartite := by
  apply isBipartite_of_radius_cover_of_no_odd_closed_walk hS hcover
  intro a w hw
  exact hnoOdd a w (hw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hcard)))

/-- The contrapositive form supplies a short obstruction to bipartiteness. -/
theorem exists_short_odd_closed_walk_of_not_isBipartite (hS : S.Finite)
    (hcover : ∀ v : V, ∃ s ∈ S, ∃ w : G.Walk v s, w.length ≤ r)
    (hnot : ¬ G.IsBipartite) :
    ∃ a : V, ∃ w : G.Walk a a,
      Odd w.length ∧ w.length ≤ (2 * r + 1) * (2 * S.ncard) := by
  classical
  by_contra! h
  apply hnot
  apply isBipartite_of_radius_cover_of_no_odd_closed_walk hS hcover
  intro a w hw ho
  exact (not_lt_of_ge hw) (h a w ho)

end Erdos74Domination

#print axioms Erdos74Domination.exists_short_walk_of_radius_cover
#print axioms Erdos74Domination.isBipartite_of_bounded_reachable_walks
#print axioms Erdos74Domination.isBipartite_of_radius_cover_of_even_closed_walks
#print axioms Erdos74Domination.isBipartite_of_radius_cover_of_no_odd_closed_walk
#print axioms Erdos74Domination.isBipartite_of_radius_cover
#print axioms Erdos74Domination.exists_short_odd_closed_walk_of_not_isBipartite
