import FormalConjecturesUtil

/-! # Bipartite regions covered by few small balls -/

namespace Erdos74.Negative

open SimpleGraph

variable {V : Type*}

/-- A walk towards a center can be stopped the first time it encounters a
removed edge, since the endpoints of all such edges are themselves centers. -/
private lemma walk_to_center (G : SimpleGraph V) (W : Finset V) (E : Finset (Sym2 V))
    (hends : ∀ u v : V, s(u,v) ∈ E → u ∈ W) {v w : V} (p : G.Walk v w) (hw : w ∈ W) :
    ∃ z ∈ W, ∃ q : (G.deleteEdges (↑E : Set _)).Walk v z, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, hw, .nil, le_rfl⟩
  | @cons a b c h p ih =>
    by_cases hab : s(a,b) ∈ E
    · exact ⟨a, hends a b hab, .nil, Nat.zero_le _⟩
    · obtain ⟨z, hz, q, hq⟩ := ih hw
      refine ⟨z, hz, .cons (deleteEdges_adj.mpr ⟨h, hab⟩) q, ?_⟩
      simpa only [Walk.length_cons, Nat.add_le_add_iff_right] using hq

/-- The auxiliary finite graph joins centers which can be joined cheaply in H. -/
private def centerGraph (H : SimpleGraph V) (W : Finset V) (d : ℕ) : SimpleGraph W where
  Adj a b := a ≠ b ∧ ∃ p : H.Walk a.val b.val, p.length ≤ d
  symm.symm _ _ := by
    rintro ⟨h, p, hp⟩
    exact ⟨h.symm, p.reverse, by simpa using hp⟩
  loopless.irrefl _ h := h.1 rfl

private lemma expand_center_walk (H : SimpleGraph V) (W : Finset V) (d : ℕ)
    {a b : W} (p : (centerGraph H W d).Walk a b) :
    ∃ q : H.Walk a.val b.val, q.length ≤ p.length * d := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons h p ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨t, ht⟩ := h.2
    refine ⟨t.append q, ?_⟩
    rw [Walk.length_append, Walk.length_cons, Nat.add_mul]
    omega

private lemma reach_centers_short (H : SimpleGraph V) (W : Finset V) (d : ℕ)
    {a b : W} (h : (centerGraph H W d).Reachable a b) :
    ∃ q : H.Walk a.val b.val, q.length ≤ W.card * d := by
  obtain ⟨p, hp, _⟩ := h.exists_path_of_dist
  obtain ⟨q, hq⟩ := expand_center_walk H W d p
  have hl : p.length < W.card := by simpa using hp.length_lt
  exact ⟨q, hq.trans (Nat.mul_le_mul_right _ hl.le)⟩

private lemma ne_parity_of_near {H : SimpleGraph V} {d R : ℕ}
    (hshort : ∀ a (p : H.Walk a a), p.length ≤ R → Even p.length)
    (hd : 2*d+1 ≤ R) {a x y : V} (hx : ∃ p : H.Walk a x, p.length ≤ d)
    (hy : ∃ p : H.Walk a y, p.length ≤ d) (hxy : H.Adj x y) :
    H.dist a x % 2 ≠ H.dist a y % 2 := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  have hlx := (dist_le p).trans hp
  have hly := (dist_le q).trans hq
  obtain ⟨p', hp'⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
  have he := hshort a ((p'.concat hxy).append q'.reverse) (by simp [hp', hq']; omega)
  obtain ⟨k, hk⟩ := he
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, hp', hq'] at hk
  omega

/-- In a graph with no short odd walk after an edge correction, a region
covered by a few small-radius balls is bipartite provided it does not use
the deleted edges. The balls may overlap, so we use the finite graph of their
centers and root each of its connected components separately. -/
theorem layer_bipartite (G : SimpleGraph V) (X : Set V) (W : Finset V) (E : Finset (Sym2 V))
    (r R : ℕ)
    (hshort : ∀ v (p : (G.deleteEdges (↑E : Set (Sym2 V))).Walk v v), p.length ≤ R → Even p.length)
    (hR : 2 * (W.card * (2*r+1)+r) + 1 ≤ R)
    (hcover : ∀ v ∈ X, ∃ w ∈ W, ∃ p : G.Walk v w, p.length ≤ r)
    (hends : ∀ u v : V, s(u,v) ∈ E → u ∈ W)
    (hsafe : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → s(u,v) ∉ E) :
    (G.induce X).IsBipartite := by
  classical
  let H := G.deleteEdges (↑E : Set _)
  have hc : ∀ v : X, ∃ w : W, ∃ q : H.Walk v.val w.val, q.length ≤ r := by
    intro v
    obtain ⟨w, hw, p, hp⟩ := hcover v v.property
    obtain ⟨z, hz, q, hq⟩ := walk_to_center G W E hends p hw
    exact ⟨⟨z,hz⟩, q, hq.trans hp⟩
  choose c pc hc using hc
  let K := centerGraph H W (2*r+1)
  let rep (v : X) : W := (K.connectedComponentMk (c v)).out
  have rep_reach (v : X) : K.Reachable (rep v) (c v) :=
    ConnectedComponent.exact (K.connectedComponentMk (c v)).out_eq
  have near_rep (v : X) : ∃ q : H.Walk (rep v).val v.val, q.length ≤ W.card * (2*r+1) + r := by
    obtain ⟨q, hq⟩ := reach_centers_short H W (2*r+1) (rep_reach v)
    refine ⟨q.append (pc v).reverse, ?_⟩
    rw [Walk.length_append, Walk.length_reverse]
    exact Nat.add_le_add hq (hc v)
  refine ⟨Coloring.mk (fun v => ⟨H.dist (rep v).val v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro x y hxy hEq
  have h : H.Adj x.val y.val := deleteEdges_adj.mpr ⟨hxy, hsafe x x.property y y.property hxy⟩
  have same : rep x = rep y := by
    apply congrArg (fun k : K.ConnectedComponent => k.out)
    rcases eq_or_ne (c x) (c y) with he | he
    · exact congrArg _ he
    · apply ConnectedComponent.sound
      apply Adj.reachable
      refine ⟨he, (((pc x).reverse.concat h).append (pc y)), ?_⟩
      rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]
      have := hc x
      have := hc y
      omega
  have hy := near_rep y
  rw [← same] at hy
  apply ne_parity_of_near hshort hR (near_rep x) hy h
  simpa [same] using congrArg Fin.val hEq

end Erdos74.Negative
