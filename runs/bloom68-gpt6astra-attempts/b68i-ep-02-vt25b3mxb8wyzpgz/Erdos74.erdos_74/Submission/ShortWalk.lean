import FormalConjecturesUtil

/-!
# A bounded odd closed-walk oracle from a finite radius cover

The bound is deliberately coarse.  After edge deletion, add the endpoints of
all deleted pairs to the centers.  A walk to an old center either survives or
can be stopped at the first deleted edge.  The new centers still cover with
the same radius, and there are at most `k + 2 * s` of them.

The auxiliary graph on the centers joins two distinct centers whenever there
is a walk of length at most `2 * r + 1` between them.  Paths in this finite
graph give bounded walks between any two reachable vertices.  Finally, parity
of bounded walks from one vertex in each component gives a proper two-coloring
unless there is a short odd closed walk.

No finiteness assumption on the ambient vertex type is needed.  In particular,
the results apply to finite graphs without using an edge-bipartization number,
a spanning tree, or any declarations from `Submission.Finite` or `Submission.Spec`.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}

/-- All endpoints of a finite set of unordered vertex pairs. -/
noncomputable def shortWalkEndpoints (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

lemma shortWalkEndpoints_card_le (E : Finset (Sym2 V)) :
    (shortWalkEndpoints E).card ≤ 2 * E.card := by
  classical
  unfold shortWalkEndpoints
  calc
    (E.biUnion Sym2.toFinset).card ≤ E.card * 2 :=
      Finset.card_biUnion_le_card_mul E Sym2.toFinset 2 (by
        intro e _
        rw [Sym2.card_toFinset]
        split_ifs <;> omega)
    _ = 2 * E.card := Nat.mul_comm _ _

lemma mem_shortWalkEndpoints_left {E : Finset (Sym2 V)} {v w : V}
    (h : s(v, w) ∈ E) : v ∈ shortWalkEndpoints E := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(v, w), h, by simp [Sym2.toFinset_mk_eq]⟩

/-- Truncate a walk at the first deleted edge, if there is one. -/
lemma walk_to_enlarged_centers [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (E : Finset (Sym2 V)) {v u : V} (p : G.Walk v u)
    (hu : u ∈ U) :
    ∃ w ∈ U ∪ shortWalkEndpoints E,
      ∃ q : (G.deleteEdges (↑E : Set (Sym2 V))).Walk v w,
        q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, Finset.mem_union_left _ hu, .nil, le_rfl⟩
  | @cons v w u h p ih =>
    by_cases he : s(v, w) ∈ E
    · exact ⟨v, Finset.mem_union_right _ (mem_shortWalkEndpoints_left he),
        .nil, Nat.zero_le _⟩
    · obtain ⟨z, hz, q, hq⟩ := ih hu
      refine ⟨z, hz, .cons (SimpleGraph.deleteEdges_adj.mpr ⟨h, he⟩) q, ?_⟩
      simpa only [Walk.length_cons] using Nat.add_le_add_right hq 1

/-- A radius cover persists after deletion if deleted-edge endpoints are added. -/
theorem radius_cover_deleteEdges [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (E : Finset (Sym2 V)) (r : ℕ)
    (hcover : ∀ v, ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ r) :
    ∀ v, ∃ u ∈ U ∪ shortWalkEndpoints E,
      ∃ p : (G.deleteEdges (↑E : Set (Sym2 V))).Walk v u, p.length ≤ r := by
  intro v
  obtain ⟨u, hu, p, hp⟩ := hcover v
  obtain ⟨w, hw, q, hq⟩ := walk_to_enlarged_centers G U E p hu
  exact ⟨w, hw, q, hq.trans hp⟩

private def shortWalkCenterGraph (G : SimpleGraph V) (U : Finset V) (r : ℕ) :
    SimpleGraph U where
  Adj x y := x ≠ y ∧ ∃ p : G.Walk x.val y.val, p.length ≤ 2 * r + 1
  symm := ⟨by
    rintro x y ⟨hne, p, hp⟩
    exact ⟨hne.symm, p.reverse, by simpa only [Walk.length_reverse] using hp⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma shortWalk_lift_centers (G : SimpleGraph V) (U : Finset V) (r : ℕ)
    {a b : U} (p : (shortWalkCenterGraph G U r).Walk a b) :
    ∃ q : G.Walk a.val b.val, q.length ≤ (2 * r + 1) * p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a b c h p ih =>
    obtain ⟨q, hq⟩ := h.2
    obtain ⟨t, ht⟩ := ih
    refine ⟨q.append t, ?_⟩
    simp only [Walk.length_append, Walk.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- In a graph with finitely many radius-`r` centers, any two reachable vertices
are joined by a walk whose length is bounded in terms of the number of centers.
The reachability hypothesis is essential in the disconnected case. -/
theorem bounded_walk_of_radius_cover (G : SimpleGraph V) (U : Finset V) (r : ℕ)
    (hcover : ∀ v, ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ r)
    {v w : V} (hvw : G.Reachable v w) :
    ∃ p : G.Walk v w, p.length ≤ (2 * r + 1) * U.card + 2 * r := by
  classical
  choose c hc p hp using hcover
  let center (v : V) : U := ⟨c v, hc v⟩
  let A := shortWalkCenterGraph G U r
  have hadj : ∀ {x y : V}, G.Adj x y → A.Reachable (center x) (center y) := by
    intro x y hxy
    by_cases he : center x = center y
    · rw [he]
    · apply SimpleGraph.Adj.reachable
      refine ⟨he, (p x).reverse.append (.cons hxy (p y)), ?_⟩
      simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons]
      have hx := hp x
      have hy := hp y
      omega
  have hwalk : ∀ {x y : V}, G.Walk x y → A.Reachable (center x) (center y) := by
    intro x y q
    induction q with
    | nil => exact .rfl
    | cons h q ih => exact (hadj h).trans ih
  obtain ⟨q, hq⟩ := (hwalk hvw.some).exists_isPath
  obtain ⟨t, ht⟩ := shortWalk_lift_centers G U r q
  have hqlen : q.length ≤ U.card := by
    simpa only [Fintype.card_coe] using hq.length_lt.le
  have ht' : t.length ≤ (2 * r + 1) * U.card :=
    ht.trans (Nat.mul_le_mul_left _ hqlen)
  refine ⟨(p v).append (t.append (p w).reverse), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have hv := hp v
  have hw := hp w
  omega

/-- A componentwise walk-diameter bound gives a bound on an odd closed walk in
a graph that is not two-colorable. -/
theorem bounded_odd_closedWalk_of_diameter (G : SimpleGraph V) (D : ℕ)
    (hdiam : ∀ {v w : V}, G.Reachable v w → ∃ p : G.Walk v w, p.length ≤ D)
    (hnot : ¬ G.Colorable 2) :
    ∃ v, ∃ p : G.Walk v v, Odd p.length ∧ p.length ≤ 2 * D + 1 := by
  classical
  by_contra hno
  apply hnot
  apply SimpleGraph.colorable_iff_forall_connectedComponent.mpr
  intro C
  obtain ⟨v, hv⟩ := C.nonempty_supp
  have hpaths : ∀ w : C, ∃ p : G.Walk v w.val, p.length ≤ D :=
    fun w => hdiam (C.reachable_of_mem_supp hv w.property)
  choose p hp using hpaths
  refine ⟨Coloring.mk (fun w => (⟨(p w).length % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
  intro x y hxy heq
  have hmod : (p x).length % 2 = (p y).length % 2 := congrArg Fin.val heq
  have hxy' : G.Adj x.val y.val := hxy
  let q : G.Walk v v := ((p x).concat hxy').append (p y).reverse
  have hqlen : q.length = (p x).length + 1 + (p y).length := by
    dsimp only [q]
    rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]
  have hodd : Odd q.length := by
    rw [hqlen, Nat.odd_iff]
    omega
  have hlen : q.length ≤ 2 * D + 1 := by
    rw [hqlen]
    have hx := hp x
    have hy := hp y
    omega
  exact hno ⟨v, q, hodd, hlen⟩

/-- A finite radius cover alone bounds the length of an odd closed walk. -/
theorem bounded_odd_closedWalk_of_radius_cover (G : SimpleGraph V)
    (U : Finset V) (r : ℕ)
    (hcover : ∀ v, ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ r)
    (hnot : ¬ G.Colorable 2) :
    ∃ v, ∃ p : G.Walk v v,
      Odd p.length ∧ p.length ≤ 2 * ((2 * r + 1) * U.card + 2 * r) + 1 :=
  bounded_odd_closedWalk_of_diameter G _
    (fun h => bounded_walk_of_radius_cover G U r hcover h) hnot

/-- Explicit bound for the edge-deletion oracle. -/
def shortWalkBound (k s r : ℕ) : ℕ :=
  2 * ((2 * r + 1) * (k + 2 * s) + 2 * r) + 1

/-- **Bounded odd closed-walk oracle.** If at most `k` centers cover `G` by
walks of length at most `r`, and deleting at most `s` pairs leaves a graph that
is not two-colorable, the deleted graph has an odd closed walk of length at
most `shortWalkBound k s r`.  The witness is a walk in the deleted graph itself,
so its edges automatically avoid `E`.  The pairs in `E` need not all be edges. -/
theorem bounded_odd_closedWalk_deleteEdges (G : SimpleGraph V)
    (U : Finset V) (E : Finset (Sym2 V)) (k s r : ℕ)
    (hU : U.card ≤ k) (hE : E.card ≤ s)
    (hcover : ∀ v, ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ r)
    (hnot : ¬ (G.deleteEdges (↑E : Set (Sym2 V))).Colorable 2) :
    ∃ v, ∃ p : (G.deleteEdges (↑E : Set (Sym2 V))).Walk v v,
      Odd p.length ∧ p.length ≤ shortWalkBound k s r := by
  classical
  let U' := U ∪ shortWalkEndpoints E
  have hcard : U'.card ≤ k + 2 * s := by
    have hends := shortWalkEndpoints_card_le E
    have hunion := Finset.card_union_le U (shortWalkEndpoints E)
    dsimp [U']
    omega
  obtain ⟨v, p, hp, hlen⟩ := bounded_odd_closedWalk_of_radius_cover
    (G.deleteEdges (↑E : Set (Sym2 V))) U' r
    (radius_cover_deleteEdges G U E r hcover) hnot
  refine ⟨v, p, hp, hlen.trans ?_⟩
  unfold shortWalkBound
  gcongr

/-- An edge of a walk in the deleted graph is not one of the deleted pairs. -/
lemma deleted_walk_avoids (G : SimpleGraph V) (E : Finset (Sym2 V))
    {v w : V} (p : (G.deleteEdges (↑E : Set (Sym2 V))).Walk v w)
    {e : Sym2 V} (he : e ∈ p.edges) : e ∉ E := by
  have h := p.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_deleteEdges] at h
  exact h.2

/-- A positive-length closed walk uses at most its length many vertices. -/
lemma shortWalk_support_card_le [DecidableEq V] {G : SimpleGraph V}
    {v : V} (p : G.Walk v v) (hp : 0 < p.length) :
    p.support.toFinset.card ≤ p.length := by
  cases p with
  | nil => simp at hp
  | cons h q =>
    simp only [Walk.support_cons, List.toFinset_cons, Walk.length_cons]
    rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr q.end_mem_support)]
    simpa only [Walk.length_support] using List.toFinset_card_le q.support

end E74
