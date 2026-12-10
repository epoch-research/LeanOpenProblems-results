import FormalConjecturesUtil

/-!
# Bounded certificates for short-walk edge transversals

A family of finite sets of cardinality at most `D`, with no transversal of
cardinality at most `k`, has a finite subfamily with the same property.  Its
cardinality is at most `certificateCountBound D k`.  We also bound the union
of an arbitrary second family of finite supports, using the *same* witnesses.

The index type and both ground types may be infinite.  In the graph application
an index is a short odd closed walk, its first finite set is its edge set, and
its second finite set is its vertex support.  Repeated vertices and edges are
allowed; neither a cycle nor a path hypothesis is needed.  The final theorem
extracts a finite induced subgraph on at most `certificateBound D k` vertices
which cannot be made bipartite by deleting at most `k` edges.

Both bounds are computable natural-number functions, although the existence
proof chooses witnesses classically.  This file is independent of `Submission.Spec`.
-/

namespace Erdos74Aux

universe u v w

/-- A bound on the number of sets in the branching certificate. -/
def certificateCountBound (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => D * certificateCountBound D k + 1

@[simp] theorem certificateCountBound_zero (D : ℕ) :
    certificateCountBound D 0 = 1 := rfl

@[simp] theorem certificateCountBound_succ (D k : ℕ) :
    certificateCountBound D (k + 1) = D * certificateCountBound D k + 1 := rfl

/-- A vertex-support bound when each witness uses at most `D + 1` vertices. -/
def certificateBound (D k : ℕ) : ℕ := certificateCountBound D k * (D + 1)

/-- The branching certificate, allowing a predicate that restricts the index family.
The predicate is retained by every selected index. -/
theorem exists_bounded_certificate_of_predicate
    {I : Type u} {α : Type v} (edges : I → Finset α) (D k : ℕ)
    (hcard : ∀ i, (edges i).card ≤ D) (P : I → Prop)
    (hmiss : ∀ E : Finset α, E.card ≤ k →
      ∃ i, P i ∧ Disjoint E (edges i)) :
    ∃ J : Finset I,
      J.card ≤ certificateCountBound D k ∧
      (∀ i ∈ J, P i) ∧
      ∀ E : Finset α, E.card ≤ k → ∃ i ∈ J, Disjoint E (edges i) := by
  classical
  induction k generalizing P with
  | zero =>
      obtain ⟨i, hi, _⟩ := hmiss ∅ (by simp)
      refine ⟨{i}, by simp, ?_, ?_⟩
      · intro j hj
        obtain rfl := Finset.mem_singleton.mp hj
        exact hi
      · intro E hE
        have hE0 : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hE)
        subst E
        exact ⟨i, Finset.mem_singleton_self i, Finset.disjoint_empty_left _⟩
  | succ k ih =>
      obtain ⟨i₀, hi₀, _⟩ := hmiss ∅ (by simp)
      have hbranch : ∀ e : {e // e ∈ edges i₀},
          ∃ J : Finset I,
            J.card ≤ certificateCountBound D k ∧
            (∀ i ∈ J, P i ∧ e.val ∉ edges i) ∧
            ∀ E : Finset α, E.card ≤ k → ∃ i ∈ J, Disjoint E (edges i) := by
        intro e
        apply ih (fun i => P i ∧ e.val ∉ edges i)
        intro E hE
        obtain ⟨i, hi, hdis⟩ := hmiss (insert e.val E)
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hE 1))
        refine ⟨i, ⟨hi, ?_⟩, ?_⟩
        · exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self _ _)
        · exact Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdis
      choose J hJcard hJpred hJmiss using hbranch
      refine ⟨insert i₀ ((edges i₀).attach.biUnion J), ?_, ?_, ?_⟩
      · calc
          (insert i₀ ((edges i₀).attach.biUnion J)).card
              ≤ ((edges i₀).attach.biUnion J).card + 1 := Finset.card_insert_le _ _
          _ ≤ (edges i₀).attach.card * certificateCountBound D k + 1 :=
            Nat.add_le_add_right
              (Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => hJcard e)) 1
          _ = (edges i₀).card * certificateCountBound D k + 1 := by
            rw [Finset.card_attach]
          _ ≤ D * certificateCountBound D k + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (hcard i₀)) 1
          _ = certificateCountBound D (k + 1) := rfl
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hi₀
        · obtain ⟨e, _, hie⟩ := Finset.mem_biUnion.mp hi
          exact (hJpred e i hie).1
      · intro E hE
        by_cases hdis : Disjoint E (edges i₀)
        · exact ⟨i₀, Finset.mem_insert_self _ _, hdis⟩
        · obtain ⟨e, heE, he₀⟩ := Finset.not_disjoint_iff.mp hdis
          have herase : (E.erase e).card ≤ k := by
            have := Finset.card_erase_add_one heE
            omega
          obtain ⟨i, hi, hdi⟩ := hJmiss ⟨e, he₀⟩ (E.erase e) herase
          refine ⟨i, Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨⟨e, he₀⟩, Finset.mem_attach _ _, hi⟩), ?_⟩
          apply Finset.disjoint_left.mpr
          intro a haE hai
          by_cases hae : a = e
          · subst a
            exact (hJpred ⟨e, he₀⟩ i hi).2 hai
          · exact Finset.disjoint_left.mp hdi (Finset.mem_erase.mpr ⟨hae, haE⟩) hai

/-- A bounded finite subfamily still has no transversal of cardinality at most `k`. -/
theorem exists_bounded_certificate
    {I : Type u} {α : Type v} (edges : I → Finset α) (D k : ℕ)
    (hcard : ∀ i, (edges i).card ≤ D)
    (hmiss : ∀ E : Finset α, E.card ≤ k → ∃ i, Disjoint E (edges i)) :
    ∃ J : Finset I, J.card ≤ certificateCountBound D k ∧
      ∀ E : Finset α, E.card ≤ k → ∃ i ∈ J, Disjoint E (edges i) := by
  obtain ⟨J, hJ, _, hmissJ⟩ :=
    exists_bounded_certificate_of_predicate edges D k hcard (fun _ => True)
      (fun E hE => by
        obtain ⟨i, hi⟩ := hmiss E hE
        exact ⟨i, trivial, hi⟩)
  exact ⟨J, hJ, hmissJ⟩

/-- A single finite certificate has bounded edge union and bounded support union.
The support bound `S` is independent of the edge bound `D`. -/
theorem exists_bounded_support_certificate
    {I : Type u} {α : Type v} {V : Type w} [DecidableEq α] [DecidableEq V]
    (edges : I → Finset α) (support : I → Finset V) (D S k : ℕ)
    (hedges : ∀ i, (edges i).card ≤ D)
    (hsupport : ∀ i, (support i).card ≤ S)
    (hmiss : ∀ E : Finset α, E.card ≤ k → ∃ i, Disjoint E (edges i)) :
    ∃ J : Finset I,
      J.card ≤ certificateCountBound D k ∧
      (J.biUnion edges).card ≤ certificateCountBound D k * D ∧
      (J.biUnion support).card ≤ certificateCountBound D k * S ∧
      ∀ E : Finset α, E.card ≤ k → ∃ i ∈ J, Disjoint E (edges i) := by
  obtain ⟨J, hJ, hmissJ⟩ := exists_bounded_certificate edges D k hedges hmiss
  refine ⟨J, hJ, ?_, ?_, hmissJ⟩
  · exact (Finset.card_biUnion_le_card_mul J edges D (fun i _ => hedges i)).trans
      (Nat.mul_le_mul_right D hJ)
  · exact (Finset.card_biUnion_le_card_mul J support S (fun i _ => hsupport i)).trans
      (Nat.mul_le_mul_right S hJ)

/-- The short-walk-ready interface: witnesses have at most `D` edges and `D + 1`
vertices.  There is one finite collection whose vertex union has cardinality at
most `certificateBound D k` and which still defeats every `k`-edge transversal. -/
theorem exists_bounded_vertex_certificate
    {I : Type u} {α : Type v} {V : Type w} [DecidableEq α] [DecidableEq V]
    (edges : I → Finset α) (vertices : I → Finset V) (D k : ℕ)
    (hedges : ∀ i, (edges i).card ≤ D)
    (hvertices : ∀ i, (vertices i).card ≤ D + 1)
    (hmiss : ∀ E : Finset α, E.card ≤ k → ∃ i, Disjoint E (edges i)) :
    ∃ J : Finset I,
      J.card ≤ certificateCountBound D k ∧
      (J.biUnion edges).card ≤ certificateCountBound D k * D ∧
      (J.biUnion vertices).card ≤ certificateBound D k ∧
      ∀ E : Finset α, E.card ≤ k → ∃ i ∈ J, Disjoint E (edges i) :=
  exists_bounded_support_certificate edges vertices D (D + 1) k hedges hvertices hmiss

/- Specialization to short odd closed walks. -/

/-- An odd closed walk of length at most `D`.  There is no simplicity assumption. -/
structure ShortOddClosedWalk {V : Type u} (G : SimpleGraph V) (D : ℕ) where
  base : V
  walk : G.Walk base base
  odd_length : Odd walk.length
  length_le : walk.length ≤ D

namespace ShortOddClosedWalk

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {D : ℕ}

/-- The distinct edges traversed by the walk. -/
def edgeFinset (p : ShortOddClosedWalk G D) : Finset (Sym2 V) := p.walk.edges.toFinset

/-- The distinct vertices visited by the walk. -/
def vertexFinset (p : ShortOddClosedWalk G D) : Finset V := p.walk.support.toFinset

theorem card_edgeFinset_le (p : ShortOddClosedWalk G D) : p.edgeFinset.card ≤ D := by
  exact p.walk.edges.toFinset_card_le.trans (by simpa using p.length_le)

theorem card_vertexFinset_le (p : ShortOddClosedWalk G D) :
    p.vertexFinset.card ≤ D + 1 := by
  exact p.walk.support.toFinset_card_le.trans
    (by simpa using Nat.add_le_add_right p.length_le 1)

end ShortOddClosedWalk

/-- The abstract certificate applied to short odd closed walks, retaining the walks
as finite witnesses as well as bounding both unions. -/
theorem exists_bounded_shortWalk_certificate
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (D k : ℕ)
    (hmiss : ∀ E : Finset (Sym2 V), E.card ≤ k →
      ∃ p : ShortOddClosedWalk G D, Disjoint E p.edgeFinset) :
    ∃ J : Finset (ShortOddClosedWalk G D),
      J.card ≤ certificateCountBound D k ∧
      (J.biUnion ShortOddClosedWalk.edgeFinset).card ≤ certificateCountBound D k * D ∧
      (J.biUnion ShortOddClosedWalk.vertexFinset).card ≤ certificateBound D k ∧
      ∀ E : Finset (Sym2 V), E.card ≤ k → ∃ p ∈ J, Disjoint E p.edgeFinset :=
  exists_bounded_vertex_certificate _ _ D k
    ShortOddClosedWalk.card_edgeFinset_le ShortOddClosedWalk.card_vertexFinset_le hmiss

/-- A subgraph containing an odd closed walk is not bipartite. -/
theorem not_isBipartite_of_odd_closedWalk_le
    {V : Type u} {G : SimpleGraph V} {A : G.Subgraph} {v : V}
    (p : G.Walk v v) (hodd : Odd p.length) (hle : p.toSubgraph ≤ A) :
    ¬ A.coe.IsBipartite := by
  intro hB
  let q := p.mapToSubgraph.map (SimpleGraph.Subgraph.inclusion hle)
  have hlen : p.mapToSubgraph.length = p.length := by
    calc
      p.mapToSubgraph.length = (p.mapToSubgraph.map p.toSubgraph.hom).length :=
        (SimpleGraph.Walk.length_map _ _).symm
      _ = p.length := congrArg SimpleGraph.Walk.length p.map_mapToSubgraph_hom
  have heven : Even q.length :=
    SimpleGraph.two_colorable_iff_forall_loop_even.mp hB _ q
  have hqodd : Odd q.length := by
    simpa only [q, SimpleGraph.Walk.length_map, hlen] using hodd
  exact (Nat.not_even_iff_odd.mpr hqodd) heven

/-- An odd closed walk survives deletion of any finite edge set disjoint from its
edge finset, even when vertices or edges are repeated by the walk. -/
theorem not_isBipartite_deleteEdges_of_odd_closedWalk
    {V : Type u} [DecidableEq V] {G : SimpleGraph V} {A : G.Subgraph} {v : V}
    (p : G.Walk v v) (hodd : Odd p.length) (hle : p.toSubgraph ≤ A)
    (E : Finset (Sym2 V)) (hdis : Disjoint E p.edges.toFinset) :
    ¬ (A.deleteEdges (E : Set (Sym2 V))).coe.IsBipartite := by
  apply not_isBipartite_of_odd_closedWalk_le p hodd
  refine ⟨hle.1, ?_⟩
  intro a b hab
  refine ⟨hle.2 hab, ?_⟩
  exact Finset.disjoint_right.mp hdis
    (List.mem_toFinset.mpr (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hab))

/-- If no `k` edges hit all odd closed walks of length at most `D`, a finite induced
subgraph on at most `certificateBound D k` vertices cannot be bipartized by deleting
at most `k` edges.  The ambient graph and vertex type need not be finite. -/
theorem exists_bounded_nonbipartizable_subgraph
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (D k : ℕ)
    (hmiss : ∀ E : Finset (Sym2 V), E.card ≤ k →
      ∃ (v : V) (p : G.Walk v v),
        Odd p.length ∧ p.length ≤ D ∧ Disjoint E p.edges.toFinset) :
    ∃ A : G.Subgraph,
      A.IsInduced ∧ A.verts.Finite ∧ A.verts.ncard ≤ certificateBound D k ∧
      ∀ E : Finset (Sym2 V), E.card ≤ k →
        ¬ (A.deleteEdges (E : Set (Sym2 V))).coe.IsBipartite := by
  classical
  have hmiss' : ∀ E : Finset (Sym2 V), E.card ≤ k →
      ∃ p : ShortOddClosedWalk G D, Disjoint E p.edgeFinset := by
    intro E hE
    obtain ⟨v, p, hpodd, hplen, hdis⟩ := hmiss E hE
    exact ⟨⟨v, p, hpodd, hplen⟩, hdis⟩
  obtain ⟨J, _, _, hJverts, hJmiss⟩ := exists_bounded_shortWalk_certificate G D k hmiss'
  let W := J.biUnion ShortOddClosedWalk.vertexFinset
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (W : Set V)
  refine ⟨A, ?_, W.finite_toSet, ?_, ?_⟩
  · exact (SimpleGraph.Subgraph.isInduced_iff_exists_eq_induce_top A).mpr ⟨_, rfl⟩
  · simpa only [A, SimpleGraph.Subgraph.induce_verts, Set.ncard_coe_finset] using hJverts
  · intro E hE
    obtain ⟨p, hpJ, hpdis⟩ := hJmiss E hE
    apply not_isBipartite_deleteEdges_of_odd_closedWalk p.walk p.odd_length _ E hpdis
    refine p.walk.toSubgraph_le_induce_support.trans
      (SimpleGraph.Subgraph.induce_mono_right ?_)
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨p, hpJ, List.mem_toFinset.mpr hx⟩

end Erdos74Aux
