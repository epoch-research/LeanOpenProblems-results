import FormalConjecturesUtil

/-!
# Small bipartiteness witnesses for graphs covered by rooted balls

If every vertex is joined to one of `s` specified roots by a walk of length at
most `r`, bipartiteness is certified by an induced subgraph on at most
`s + 2 * s^2 * (2*r + 2)` vertices.  For each ordered pair of roots and each
parity, choose one representative walk of length at most `2*r + 1`, whenever
such a walk exists.  A bipartition of the union of their supports extends to
the whole graph by following the short root-to-vertex walks.

The argument uses only finitely many representative walks, and in particular
also applies to infinite ambient graphs without any compactness argument.
-/

namespace Erdos74.RootedBipartite

universe u

variable {V : Type u}

/-- An explicit polynomial bound on the order of a rooted-radius bipartiteness
certificate. -/
def bound (s r : ℕ) : ℕ := s + 2 * s ^ 2 * (2 * r + 2)

/-- Increasing either the number of roots or the radius increases the bound. -/
theorem bound_mono {s s' r r' : ℕ} (hs : s ≤ s') (hr : r ≤ r') :
    bound s r ≤ bound s' r' := by
  unfold bound
  gcongr

/-- A convenient, slightly looser polynomial bound. -/
theorem bound_le_generous (s r : ℕ) :
    bound s r ≤ (2 * s + 1) ^ 2 * (2 * r + 3) := by
  unfold bound
  nlinarith

/-- A finite induced subgraph whose bipartiteness implies bipartiteness of the
whole graph.  Its order depends only on the number of roots and the radius,
not on the number of vertices in the balls. -/
theorem exists_bipartite_core (G : _root_.SimpleGraph V) (S : Finset V) (r : ℕ)
    (hcover : ∀ v : V, ∃ a ∈ S, ∃ p : G.Walk a v, p.length ≤ r) :
    ∃ W : Finset V, S ⊆ W ∧ W.card ≤ bound S.card r ∧
      ((G.induce (W : Set V)).IsBipartite → G.IsBipartite) := by
  classical
  let I := {i : S × S × Bool //
    ∃ p : G.Walk i.1.1 i.2.1.1,
      p.length ≤ 2 * r + 1 ∧ (Even p.length ↔ i.2.2 = true)}
  let q (i : I) : G.Walk i.1.1.1 i.1.2.1.1 := i.2.choose
  have hq (i : I) : (q i).length ≤ 2 * r + 1 ∧
      (Even (q i).length ↔ i.1.2.2 = true) := i.2.choose_spec
  let W : Finset V := S ∪ Finset.univ.biUnion (fun i : I ↦ (q i).support.toFinset)
  have hSW : S ⊆ W := Finset.subset_union_left
  have hsupport (i : I) : ∀ x ∈ (q i).support, x ∈ (W : Set V) := by
    intro x hx
    exact Finset.mem_union_right S
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hx⟩)
  have hI : Fintype.card I ≤ 2 * S.card ^ 2 := by
    calc
      Fintype.card I ≤ Fintype.card (S × S × Bool) := Fintype.card_subtype_le _
      _ = 2 * S.card ^ 2 := by simp [pow_two]; ring
  have hW : W.card ≤ bound S.card r := by
    calc
      W.card ≤ S.card + (Finset.univ.biUnion
          (fun i : I ↦ (q i).support.toFinset)).card := Finset.card_union_le _ _
      _ ≤ S.card + Fintype.card I * (2 * r + 2) := by
        gcongr
        simpa using Finset.card_biUnion_le_card_mul Finset.univ
          (fun i : I ↦ (q i).support.toFinset) (2 * r + 2) (by
            intro i _
            exact ((q i).support.toFinset_card_le.trans_eq (q i).length_support).trans
              (by have := (hq i).1; omega))
      _ ≤ bound S.card r := by
        unfold bound
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hI) _
  refine ⟨W, hSW, hW, ?_⟩
  intro hlocal
  let c : (G.induce (W : Set V)).Coloring Bool :=
    (G.induce (W : Set V)).recolorOfEquiv finTwoEquiv hlocal.some
  let rootColor (a : S) : Bool := c ⟨a.1, hSW a.2⟩
  have hparity (a b : S) (p : G.Walk a.1 b.1) (hp : p.length ≤ 2 * r + 1) :
      Even p.length ↔ (rootColor a = true ↔ rootColor b = true) := by
    let i : I := ⟨(a, b, decide (Even p.length)), p, hp, by simp⟩
    have hlen : ((q i).induce (W : Set V) (hsupport i)).length = (q i).length := by
      exact (_root_.SimpleGraph.Walk.length_map
        (_root_.SimpleGraph.Embedding.induce (W : Set V)).toHom
        ((q i).induce (W : Set V) (hsupport i))).symm.trans
          (congrArg _root_.SimpleGraph.Walk.length ((q i).map_induce (hsupport i)))
    have hc := c.even_length_iff_congr ((q i).induce (W : Set V) (hsupport i))
    rw [hlen] at hc
    have he : Even (q i).length ↔ Even p.length := by simpa [i] using (hq i).2
    exact he.symm.trans hc
  choose a ha p hp using hcover
  let color (v : V) : Bool := decide (Even (p v).length ↔ rootColor ⟨a v, ha v⟩ = true)
  have hvalid : ∀ {v w : V}, G.Adj v w → color v ≠ color w := by
    intro v w hvw heq
    have hshort : ((p v).concat hvw |>.append (p w).reverse).length ≤ 2 * r + 1 := by
      simp only [_root_.SimpleGraph.Walk.length_append,
        _root_.SimpleGraph.Walk.length_concat, _root_.SimpleGraph.Walk.length_reverse]
      have := hp v
      have := hp w
      omega
    have hpar := hparity ⟨a v, ha v⟩ ⟨a w, ha w⟩
      (((p v).concat hvw).append (p w).reverse) hshort
    simp only [_root_.SimpleGraph.Walk.length_append,
      _root_.SimpleGraph.Walk.length_concat, _root_.SimpleGraph.Walk.length_reverse,
      Nat.even_add, Nat.even_add_one] at hpar
    have heq' : (Even (p v).length ↔ rootColor ⟨a v, ha v⟩ = true) ↔
        (Even (p w).length ↔ rootColor ⟨a w, ha w⟩ = true) :=
      decide_eq_decide.mp heq
    tauto
  simpa using (_root_.SimpleGraph.Coloring.mk color hvalid).colorable

/-- Local bipartiteness up to the rooted-radius bound implies global
bipartiteness.  No finiteness assumption on the ambient vertex type is needed. -/
theorem isBipartite_of_local (G : _root_.SimpleGraph V) (S : Finset V) (r : ℕ)
    (hcover : ∀ v : V, ∃ a ∈ S, ∃ p : G.Walk a v, p.length ≤ r)
    (hlocal : ∀ W : Finset V, W.card ≤ bound S.card r →
      (G.induce (W : Set V)).IsBipartite) : G.IsBipartite := by
  obtain ⟨W, _, hW, hcore⟩ := exists_bipartite_core G S r hcover
  exact hcore (hlocal W hW)

/-- The local-to-global result with any larger chosen local order bound. -/
theorem isBipartite_of_local_of_le (G : _root_.SimpleGraph V) (S : Finset V) (r B : ℕ)
    (hcover : ∀ v : V, ∃ a ∈ S, ∃ p : G.Walk a v, p.length ≤ r)
    (hB : bound S.card r ≤ B)
    (hlocal : ∀ W : Finset V, W.card ≤ B →
      (G.induce (W : Set V)).IsBipartite) : G.IsBipartite :=
  isBipartite_of_local G S r hcover (fun W hW ↦ hlocal W (hW.trans hB))

/-- An orientation variant in which the covering walks go from vertices to
roots rather than from roots to vertices. -/
theorem isBipartite_of_local_to_roots (G : _root_.SimpleGraph V) (S : Finset V) (r : ℕ)
    (hcover : ∀ v : V, ∃ a ∈ S, ∃ p : G.Walk v a, p.length ≤ r)
    (hlocal : ∀ W : Finset V, W.card ≤ bound S.card r →
      (G.induce (W : Set V)).IsBipartite) : G.IsBipartite := by
  apply isBipartite_of_local G S r ?_ hlocal
  intro v
  obtain ⟨a, ha, p, hp⟩ := hcover v
  exact ⟨a, ha, p.reverse, by simpa using hp⟩

/-- A nonbipartite graph covered by finitely many rooted balls has a
nonbipartite induced subgraph of explicitly bounded finite order. -/
theorem exists_small_nonbipartite (G : _root_.SimpleGraph V) (S : Finset V) (r : ℕ)
    (hcover : ∀ v : V, ∃ a ∈ S, ∃ p : G.Walk a v, p.length ≤ r)
    (hG : ¬ G.IsBipartite) :
    ∃ W : Finset V, W.card ≤ bound S.card r ∧
      ¬ (G.induce (W : Set V)).IsBipartite := by
  obtain ⟨W, _, hW, hcore⟩ := exists_bipartite_core G S r hcover
  exact ⟨W, hW, fun h ↦ hG (hcore h)⟩

end Erdos74.RootedBipartite
