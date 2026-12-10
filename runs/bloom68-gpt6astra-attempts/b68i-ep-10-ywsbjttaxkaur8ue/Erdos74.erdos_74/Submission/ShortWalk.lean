import Submission.GraphCore

/-!
# Bounded certificates for short odd closed walks

A search tree of depth `r` gives a finite obstruction to hitting all short odd
closed walks with `r` edges.  Its vertex bound depends only on the walk-length
bound and the deletion budget, not on the ambient graph.
-/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- A uniform vertex bound for the bounded-depth transversal search tree. -/
def shortWalkBound (L : ℕ) : ℕ → ℕ
  | 0 => L + 1
  | r + 1 => (L + 1) + (L + 1) * shortWalkBound L r

@[simp] theorem shortWalkBound_zero (L : ℕ) : shortWalkBound L 0 = L + 1 := rfl

@[simp] theorem shortWalkBound_succ (L r : ℕ) :
    shortWalkBound L (r + 1) = (L + 1) + (L + 1) * shortWalkBound L r := rfl

namespace ShortWalkAux

/-- A bounded-support certificate for a family of bounded-size hyperedges.
The predicate `P` allows the induction to restrict to hyperedges avoiding an edge. -/
private theorem bounded_certificate {α β ι : Type*}
    (edge : ι → Finset α) (support : ι → Finset β) (L r : ℕ)
    (he : ∀ i, (edge i).card ≤ L + 1)
    (hv : ∀ i, (support i).card ≤ L + 1)
    (P : ι → Prop)
    (h : ∀ T : Finset α, T.card ≤ r → ∃ i, P i ∧ Disjoint (edge i) T) :
    ∃ S : Finset β, S.card ≤ shortWalkBound L r ∧
      ∀ T : Finset α, T.card ≤ r →
        ∃ i, P i ∧ support i ⊆ S ∧ Disjoint (edge i) T := by
  classical
  induction r generalizing P with
  | zero =>
      obtain ⟨i, hi, _⟩ := h ∅ (by simp)
      refine ⟨support i, hv i, ?_⟩
      intro T hT
      have hT' : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
      subst T
      exact ⟨i, hi, Finset.Subset.refl _, by simp⟩
  | succ r ih =>
      obtain ⟨i₀, hi₀, _⟩ := h ∅ (by simp)
      have hbranch : ∀ e : α,
          ∃ S : Finset β, S.card ≤ shortWalkBound L r ∧
            ∀ T : Finset α, T.card ≤ r →
              ∃ i, (P i ∧ e ∉ edge i) ∧ support i ⊆ S ∧ Disjoint (edge i) T := by
        intro e
        apply ih (fun i => P i ∧ e ∉ edge i)
        intro T hT
        have hcard : (insert e T).card ≤ r + 1 :=
          (Finset.card_insert_le e T).trans (Nat.add_le_add_right hT 1)
        obtain ⟨i, hi, hd⟩ := h (insert e T) hcard
        refine ⟨i, ⟨hi, ?_⟩, hd.mono_right (Finset.subset_insert e T)⟩
        intro hei
        exact Finset.disjoint_left.mp hd hei (Finset.mem_insert_self e T)
      choose S hS using hbranch
      refine ⟨support i₀ ∪ (edge i₀).biUnion S, ?_, ?_⟩
      · calc
          (support i₀ ∪ (edge i₀).biUnion S).card
              ≤ (support i₀).card + ((edge i₀).biUnion S).card :=
            Finset.card_union_le _ _
          _ ≤ (L + 1) + (edge i₀).card * shortWalkBound L r :=
            Nat.add_le_add (hv i₀)
              (Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => (hS e).1))
          _ ≤ (L + 1) + (L + 1) * shortWalkBound L r :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (he i₀)) _
          _ = shortWalkBound L (r + 1) := rfl
      · intro T hT
        by_cases hd : Disjoint (edge i₀) T
        · exact ⟨i₀, hi₀, Finset.subset_union_left, hd⟩
        · obtain ⟨e, hei, heT⟩ := Finset.not_disjoint_iff.mp hd
          have hcard : (T.erase e).card ≤ r := by
            have := Finset.card_erase_add_one heT
            omega
          obtain ⟨i, ⟨hPi, havoid⟩, hsub, hdis⟩ := (hS e).2 (T.erase e) hcard
          refine ⟨i, hPi, ?_, ?_⟩
          · intro v hv'
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hei, hsub hv'⟩)
          · apply Finset.disjoint_left.mpr
            intro a ha haT
            by_cases hae : a = e
            · exact havoid (hae ▸ ha)
            · exact Finset.disjoint_left.mp hdis ha (Finset.mem_erase.mpr ⟨hae, haT⟩)

private abbrev ShortOddWalk {V : Type u} (G : SimpleGraph V) (L : ℕ) :=
  {p : Σ v : V, G.Walk v v // Odd p.2.length ∧ p.2.length ≤ L}

private theorem avoiding_walk {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {L : ℕ} (E : Finset (Sym2 V))
    (h : ¬ OddBound (G.deleteEdges (E : Set (Sym2 V))) (L + 1)) :
    ∃ p : ShortOddWalk G L, Disjoint p.1.2.edges.toFinset E := by
  classical
  simp only [OddBound, not_forall, not_le] at h
  obtain ⟨v, w, ho, hlen⟩ := h
  let p : G.Walk v v := w.mapLe (G.deleteEdges_le _)
  have hpodd : Odd p.length := by simpa [p] using ho
  have hplen : p.length ≤ L := by simpa [p] using Nat.le_of_lt_succ hlen
  refine ⟨⟨⟨v, p⟩, hpodd, hplen⟩, ?_⟩
  apply Finset.disjoint_left.mpr
  intro e he heE
  have hew : e ∈ w.edges := by
    simpa only [p, Walk.edges_mapLe_eq_edges, List.mem_toFinset] using he
  have heG : e ∈ G.edgeSet \ (E : Set (Sym2 V)) := by
    simpa only [SimpleGraph.edgeSet_deleteEdges] using w.edges_subset_edgeSet hew
  exact heG.2 heE

private theorem finite_edgeSet {V : Type u} {G : SimpleGraph V} {A : G.Subgraph}
    (hA : A.verts.Finite) : A.edgeSet.Finite := by
  let := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

private theorem not_bipartite_of_odd_walk {V : Type u} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (ho : Odd w.length) {A : G.Subgraph}
    (hw : w.toSubgraph ≤ A) : ¬ A.coe.IsBipartite := by
  intro hb
  have hb' : w.toSubgraph.coe.IsBipartite :=
    SimpleGraph.Colorable.of_hom (Subgraph.inclusion hw) hb
  have heven := (SimpleGraph.two_colorable_iff_forall_loop_even.mp hb') _ w.mapToSubgraph
  have hlen : w.mapToSubgraph.length = w.length := by
    simpa only [Walk.length_map] using! congrArg Walk.length w.map_mapToSubgraph_hom
  exact (Nat.not_odd_iff_even.mpr (hlen ▸ heven)) ho

end ShortWalkAux

open ShortWalkAux in
/-- Failure of an `r`-edge transversal for short odd closed walks has a finite
subgraph certificate on at most `shortWalkBound L r` vertices.  In fact the
certificate constructed in the proof is an induced subgraph. -/
theorem shortWalk_obstruction {V : Type u} (G : SimpleGraph V) (L r : ℕ)
    (h : ¬ ∃ E : Finset (Sym2 V), E.card ≤ r ∧
      OddBound (G.deleteEdges (E : Set (Sym2 V))) (L + 1)) :
    ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard ≤ shortWalkBound L r ∧
      ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.ncard ≤ r →
        ¬ (A.deleteEdges E).coe.IsBipartite := by
  classical
  let edge : ShortOddWalk G L → Finset (Sym2 V) := fun p => p.1.2.edges.toFinset
  let support : ShortOddWalk G L → Finset V := fun p => p.1.2.support.toFinset
  have he : ∀ p, (edge p).card ≤ L + 1 := by
    intro p
    calc
      (edge p).card ≤ p.1.2.edges.length := List.toFinset_card_le _
      _ = p.1.2.length := p.1.2.length_edges
      _ ≤ L + 1 := Nat.le_succ_of_le p.2.2
  have hv : ∀ p, (support p).card ≤ L + 1 := by
    intro p
    calc
      (support p).card ≤ p.1.2.support.length := List.toFinset_card_le _
      _ = p.1.2.length + 1 := p.1.2.length_support
      _ ≤ L + 1 := Nat.add_le_add_right p.2.2 1
  have hno : ∀ T : Finset (Sym2 V), T.card ≤ r →
      ∃ p : ShortOddWalk G L, True ∧ Disjoint (edge p) T := by
    intro T hT
    obtain ⟨p, hp⟩ := avoiding_walk T (fun hb => h ⟨T, hT, hb⟩)
    exact ⟨p, trivial, hp⟩
  obtain ⟨S, hcard, hcert⟩ := bounded_certificate edge support L r he hv (fun _ => True) hno
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hAfin : A.verts.Finite := S.finite_toSet
  refine ⟨A, hAfin, ?_, ?_⟩
  · change (S : Set V).ncard ≤ shortWalkBound L r
    simpa only [Set.ncard_coe_finset] using hcard
  · intro E hE hc hb
    have hEf : E.Finite := (finite_edgeSet hAfin).subset hE
    have hTc : hEf.toFinset.card ≤ r := by
      rwa [← Set.ncard_eq_toFinset_card E hEf]
    obtain ⟨p, _, hpS, hpd⟩ := hcert hEf.toFinset hTc
    have hle : p.1.2.toSubgraph ≤ A.deleteEdges E := by
      constructor
      · intro v hv'
        exact hpS (List.mem_toFinset.mpr (p.1.2.mem_verts_toSubgraph.mp hv'))
      · intro v w hvw
        have hew : s(v, w) ∈ p.1.2.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hvw
        refine ⟨?_, ?_⟩
        · exact ⟨hpS (List.mem_toFinset.mpr (p.1.2.fst_mem_support_of_mem_edges hew)),
            hpS (List.mem_toFinset.mpr (p.1.2.snd_mem_support_of_mem_edges hew)),
            hvw.adj_sub⟩
        · intro hevw
          exact Finset.disjoint_left.mp hpd (List.mem_toFinset.mpr hew)
            (hEf.mem_toFinset.mpr hevw)
    exact not_bipartite_of_odd_walk p.1.2 p.2.1 hle hb

/-- If every sufficiently small finite subgraph can be made bipartite with `r`
edge deletions, then `r` edges meet every odd closed walk of length at most `L`.
No finiteness assumption on the ambient vertex type is needed. -/
theorem shortWalk_transversal {V : Type u} (G : SimpleGraph V) (L r : ℕ)
    (hlocal : ∀ A : G.Subgraph, A.verts.Finite →
      A.verts.ncard ≤ shortWalkBound L r →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ r) :
    ∃ E : Finset (Sym2 V), E.card ≤ r ∧
      OddBound (G.deleteEdges (E : Set (Sym2 V))) (L + 1) := by
  classical
  by_contra h
  obtain ⟨A, hf, hc, hbad⟩ := shortWalk_obstruction G L r h
  obtain ⟨E, hE, hb, hcard⟩ := hlocal A hf hc
  exact hbad E hE hcard hb

/-- The finite-ambient-graph version, with finiteness of each subgraph automatic. -/
theorem shortWalk_transversal_finite {V : Type u} [Finite V]
    (G : SimpleGraph V) (L r : ℕ)
    (hlocal : ∀ A : G.Subgraph, A.verts.ncard ≤ shortWalkBound L r →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ r) :
    ∃ E : Finset (Sym2 V), E.card ≤ r ∧
      OddBound (G.deleteEdges (E : Set (Sym2 V))) (L + 1) :=
  shortWalk_transversal G L r (fun A _ => hlocal A)

/-- On a fixed finite vertex type, a uniform odd-walk threshold forces
bipartiteness for every graph.  The threshold is uniform in the graph. -/
theorem exists_oddBound_bipartite_threshold (V : Type u) [Finite V] :
    ∃ L : ℕ, ∀ H : SimpleGraph V, OddBound H L → H.IsBipartite := by
  classical
  have heach : ∀ H : SimpleGraph V, ∃ n : ℕ, OddBound H n → H.IsBipartite := by
    intro H
    by_cases hb : H.IsBipartite
    · exact ⟨0, fun _ => hb⟩
    · have hwalk : ∃ v : V, ∃ w : H.Walk v v, Odd w.length := by
        by_contra! hnot
        apply hb
        apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
        intro v w
        exact Nat.not_odd_iff_even.mp (hnot v w)
      obtain ⟨v, w, ho⟩ := hwalk
      refine ⟨w.length + 1, ?_⟩
      intro hn
      have := hn v w ho
      omega
  choose n hn using heach
  obtain ⟨L, hL⟩ := Finite.exists_le n
  refine ⟨L, fun H hH => hn H ?_⟩
  intro v w ho
  exact (hL H).trans (hH v w ho)

end Erdos74Proof
