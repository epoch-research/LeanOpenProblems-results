import Submission.RootedPowerLower
import Submission.CompleteBipartiteUpper

/-!
# The rooted `k`-leaf star and its power

The roots are exactly the `k` leaves, hence are independent.  The unique
nonroot is the center.  A disjoint `p`th rooted power identifies the roots
and has `p` distinct centers; it is isomorphic to `K_{k,p}` for every `p`,
including zero.  We verify the hypotheses of the general rooted-power lower
construction for this specific star.
-/

open Finset SimpleGraph
open E571CompleteBipartiteUpper

namespace E571CompleteBipartiteStar

/-- The star with `k` leaves and one center. -/
abbrev Star (k : ℕ) : SimpleGraph (Fin k ⊕ Fin 1) := K k 1

/-- The center is the only nonroot. -/
def center (k : ℕ) : Fin k ⊕ Fin 1 := Sum.inr 0

noncomputable def nonroots (k : ℕ) : Finset (Fin k ⊕ Fin 1) := {center k}

@[simp] theorem nonroots_card (k : ℕ) : (nonroots k).card = 1 := by simp [nonroots]

theorem nonroots_nonempty (k : ℕ) : (nonroots k).Nonempty := by simp [nonroots]

/-- Every root is one of the labelled leaves. -/
theorem root_eq_leaf (k : ℕ) (x : Fin k ⊕ Fin 1) (hx : x ∉ nonroots k) :
    ∃ i : Fin k, x = Sum.inl i := by
  cases x with
  | inl i => exact ⟨i, rfl⟩
  | inr j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [nonroots, center] at hx

/-- All the roots are mutually nonadjacent, even without a distinctness
hypothesis. -/
theorem roots_nonadj (k : ℕ) (x y : Fin k ⊕ Fin 1)
    (hx : x ∉ nonroots k) (hy : y ∉ nonroots k) : ¬ (Star k).Adj x y := by
  obtain ⟨i, rfl⟩ := root_eq_leaf k x hx
  obtain ⟨j, rfl⟩ := root_eq_leaf k y hy
  simp [Star, K]

/-- The actual root set, the complement of the singleton nonroot, is
independent. -/
theorem roots_independent (k : ℕ) :
    (Star k).IsIndepSet (((nonroots k)ᶜ : Finset (Fin k ⊕ Fin 1)) : Set (Fin k ⊕ Fin 1)) := by
  intro x hx y hy _
  exact roots_nonadj k x y (by simpa using hx) (by simpa using hy)

/-- Every root is adjacent to the unique center. -/
theorem root_adj_center (k : ℕ) (x : Fin k ⊕ Fin 1) (hx : x ∉ nonroots k) :
    (Star k).Adj x (center k) := by
  obtain ⟨i, rfl⟩ := root_eq_leaf k x hx
  simp [Star, K, center]

open Classical in
/-- The star has exactly `k` actual graph edges. -/
theorem star_edge_count (k : ℕ) : (Star k).edgeFinset.card = k := by
  classical
  have h := SimpleGraph.encard_edgeSet_completeBipartiteGraph
    (W₁ := Fin k) (W₂ := Fin 1)
  rw [← SimpleGraph.coe_edgeFinset] at h
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, Nat.cast_one, mul_one] at h
  exact_mod_cast h

/-- This is mathlib's ordinary star graph, with the given center. -/
theorem star_eq_starGraph (k : ℕ) : Star k = SimpleGraph.starGraph (center k) := by
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j => simp [Star, K, SimpleGraph.starGraph_adj, center]
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [Star, K, SimpleGraph.starGraph_adj, center]
  | inr i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases y with
    | inl j => simp [Star, K, SimpleGraph.starGraph_adj, center]
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [Star, K, center]

/-- The pattern is an actual tree, even in the degenerate `k=0` case. -/
theorem star_isTree (k : ℕ) : (Star k).IsTree := by
  rw [star_eq_starGraph]
  exact SimpleGraph.isTree_starGraph _

open Classical in
/-- Every root is genuinely a degree-one leaf. -/
theorem root_degree_one (k : ℕ) (r : E571RootedPower.Root (nonroots k)) :
    (Star k).degree r.1 = 1 := by
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨center k, root_adj_center k r.1 r.2, ?_⟩
  intro y hy
  have hne : r.1 ≠ center k := by simpa only [nonroots, Finset.mem_singleton] using r.2
  rw [star_eq_starGraph, SimpleGraph.starGraph_adj] at hy
  rcases hy.2 with hr | hy
  · exact (hne hr).elim
  · exact hy

open Classical in
/-- Every edge meets the singleton center. -/
theorem incident_nonroots_eq_edges (k : ℕ) :
    E571Greedy.incidentEdges (Star k) (nonroots k) = (Star k).edgeFinset := by
  classical
  ext e
  rw [E571Greedy.mem_incidentEdges_iff]
  constructor
  · exact And.left
  · intro he
    refine ⟨he, center k, by simp [nonroots], ?_⟩
    have hset : e ∈ (Star k).edgeSet := SimpleGraph.mem_edgeFinset.mp he
    rw [SimpleGraph.edgeSet_completeBipartiteGraph] at hset
    obtain ⟨⟨i,j⟩, rfl⟩ := hset
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [center]

/-- Singleton nonroot sets are balanced: the only nonempty subset contains
all of the star's edges. -/
theorem balanced (k : ℕ) : E571Greedy.BalancedDensity (Star k) (nonroots k) := by
  classical
  intro S hS
  rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
  · simp
  · change (Star k).edgeFinset.card * (nonroots k).card ≤
      (nonroots k).card * (E571Greedy.incidentEdges (Star k) (nonroots k)).card
    rw [incident_nonroots_eq_edges]
    simp

/-- Positive stars have no isolated vertices. -/
theorem no_isolated (k : ℕ) (hk : 0 < k) :
    ∀ x : Fin k ⊕ Fin 1, ∃ y, (Star k).Adj x y := by
  intro x
  cases x with
  | inl i => exact ⟨center k, by simp [Star, K, center]⟩
  | inr j =>
    exact ⟨Sum.inl ⟨0, hk⟩, by simp [Star, K]⟩

/-- The star is bipartite. -/
theorem star_bipartite (k : ℕ) : (Star k).IsBipartite := by
  change (completeBipartiteGraph (Fin k) (Fin 1)).Colorable 2
  simpa using (SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin k) (Fin 1)).colorable

/-- The `k` roots are the left side of the rooted-power vertex type. -/
theorem root_card (k : ℕ) :
    Fintype.card (E571RootedPower.Root (nonroots k)) = k := by
  rw [E571RootedPower.root_card]
  simp [Fintype.card_sum]

/-- One center in each copy gives exactly `p` nonroots in the power. -/
theorem copied_centers_card (k p : ℕ) :
    Fintype.card (Fin p × ↥(nonroots k)) = p := by
  simp [Fintype.card_prod]

noncomputable def rootsEquiv (k : ℕ) : E571RootedPower.Root (nonroots k) ≃ Fin k :=
  Fintype.equivFinOfCardEq (root_card k)

noncomputable def centersEquiv (k p : ℕ) : (Fin p × ↥(nonroots k)) ≃ Fin p :=
  Fintype.equivFinOfCardEq (copied_centers_card k p)

/-- This equivalence respects the root/nonroot partition. -/
noncomputable def powerEquiv (k p : ℕ) :
    E571RootedPower.Vertex (nonroots k) p ≃ Fin k ⊕ Fin p :=
  Equiv.sumCongr (rootsEquiv k) (centersEquiv k p)

/-- Every root is joined to every copied center. -/
theorem power_cross_adj (k p : ℕ) (r : E571RootedPower.Root (nonroots k))
    (i : Fin p) (u : ↥(nonroots k)) :
    (E571RootedPower.graph (Star k) (nonroots k) p).Adj
      (Sum.inl r) (Sum.inr (i,u)) := by
  have hu : u.1 = center k := Finset.mem_singleton.mp u.2
  refine ⟨i, r.1, u.1, ?_, ?_, ?_⟩
  · rw [hu]
    exact root_adj_center k r.1 r.2
  · exact E571RootedPower.vertexCopy_root _ _ _ _ r.2
  · exact E571RootedPower.vertexCopy_nonroot _ _ _ _ u.2

/-- There are no root-root edges. -/
theorem power_roots_nonadj (k p : ℕ) (r s : E571RootedPower.Root (nonroots k)) :
    ¬ (E571RootedPower.graph (Star k) (nonroots k) p).Adj (Sum.inl r) (Sum.inl s) := by
  intro h
  have hf := (E571RootedPower.foldHom (Star k) (nonroots k) p).map_adj h
  exact roots_nonadj k r.1 s.1 r.2 s.2 hf

/-- There are no center-center edges, including between different copies. -/
theorem power_centers_nonadj (k p : ℕ) (x y : Fin p × ↥(nonroots k)) :
    ¬ (E571RootedPower.graph (Star k) (nonroots k) p).Adj (Sum.inr x) (Sum.inr y) := by
  intro h
  have hx : x.2.1 = center k := Finset.mem_singleton.mp x.2.2
  have hy : y.2.1 = center k := Finset.mem_singleton.mp y.2.2
  have hf := (E571RootedPower.foldHom (Star k) (nonroots k) p).map_adj h
  change (Star k).Adj x.2.1 y.2.1 at hf
  rw [hx, hy] at hf
  exact (Star k).irrefl hf

/-- The actual disjoint rooted power is exactly `K_{k,p}` up to a bijective
graph isomorphism, with no restriction on the copy count. -/
noncomputable def powerIso (k p : ℕ) :
    E571RootedPower.graph (Star k) (nonroots k) p ≃g K k p where
  toEquiv := powerEquiv k p
  map_rel_iff' := by
    intro x y
    cases x with
    | inl r =>
      cases y with
      | inl s => simp [powerEquiv, K, power_roots_nonadj]
      | inr y =>
        obtain ⟨i,u⟩ := y
        simp [powerEquiv, K, power_cross_adj]
    | inr x =>
      cases y with
      | inl r =>
        obtain ⟨i,u⟩ := x
        have h := (power_cross_adj k p r i u).symm
        simp [powerEquiv, K, h]
      | inr y => simp [powerEquiv, K, power_centers_nonadj]

/-- Application of the general finite-field rooted-power lower construction
to the star.  A single positive copy count `p` and threshold `N` work for
all sufficiently large host orders. -/
theorem rooted_star_integral_lower (k : ℕ) (hk : 2 ≤ k) :
    ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N,
      n^(2*k-1) ≤ (2^k * (2^(k+1))^(2*k-1)) *
        (SimpleGraph.extremalNumber n (K k p))^k := by
  classical
  have hkpos : 0 < k := by omega
  have hsize : (nonroots k).card < 2*k := by simp; omega
  obtain ⟨p, N, hp, _, hN⟩ :=
    E571RootedPower.balanced_family_and_power_extremal_lower_exists_degree
      (Star k) (nonroots k) k (balanced k) (star_edge_count k) hkpos hsize
      (nonroots_nonempty k) (no_isolated k hkpos) (star_bipartite k)
  refine ⟨p, N, hp, ?_⟩
  intro n hn
  have hpoly := (hN n hn).2.2
  have hiso := SimpleGraph.extremalNumber_congr_right (n := n) (powerIso k p)
  simpa only [nonroots_card, hiso] using hpoly

end E571CompleteBipartiteStar
