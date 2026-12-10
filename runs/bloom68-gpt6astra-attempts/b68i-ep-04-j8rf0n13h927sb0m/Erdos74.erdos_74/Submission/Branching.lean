import Submission.Basic

/-!
# Finite witnesses for short odd-walk resilience

A branching construction retains only finitely many edges while preserving the
existence of a short odd closed walk after any fewer than `t` ambient edge deletions.
No finiteness assumption on the vertex type is needed.
-/

namespace Erdos74Proof

open SimpleGraph

variable {V : Type*}

/-- A short odd closed walk persists on passing to a supergraph. -/
theorem ShortOdd.mono {G H : SimpleGraph V} {L : ℕ}
    (hGH : G ≤ H) (h : ShortOdd G L) : ShortOdd H L := by
  rcases h with ⟨v, w, ho, hL⟩
  exact ⟨v, w.mapLe hGH, by simpa only [Walk.length_mapLe] using ho,
    by simpa only [Walk.length_mapLe] using hL⟩

/-- A graph with an odd closed walk is not bipartite. -/
theorem ShortOdd.not_isBipartite {G : SimpleGraph V} {L : ℕ}
    (h : ShortOdd G L) : ¬ G.IsBipartite := by
  rcases h with ⟨v, w, ho, _⟩
  intro hb
  exact (Nat.not_odd_iff_even.mpr
    (two_colorable_iff_forall_loop_even.mp hb v w)) ho

/-- The edge version of the branching argument. The conclusion retains the full
short-odd-walk resilience, not just non-bipartiteness. This also holds for `t = 0`.
The deletion sets need not consist of edges of `G`. -/
theorem finite_edges_of_shortOdd_resilience (G : SimpleGraph V) (ℓ t : ℕ)
    (h : ∀ E : Finset (Sym2 V), E.card < t →
      ShortOdd (G.deleteEdges (E : Set (Sym2 V))) ℓ) :
    ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet ∧
      S.card ≤ (ℓ + 1) ^ (t + 1) ∧
      ∀ E : Finset (Sym2 V), E.card < t →
        ShortOdd ((fromEdgeSet (S : Set (Sym2 V))).deleteEdges
          (E : Set (Sym2 V))) ℓ := by
  classical
  induction t generalizing G with
  | zero =>
      refine ⟨∅, by simp, by simp, ?_⟩
      intro E hE
      omega
  | succ t ih =>
      have hroot : ShortOdd G ℓ := by
        simpa only [Finset.coe_empty, deleteEdges_empty] using h ∅ (by simp)
      rcases hroot with ⟨v, p, hpodd, hplen⟩
      let R : Finset (Sym2 V) := p.edges.toFinset
      have hRsub : (R : Set (Sym2 V)) ⊆ G.edgeSet := by
        intro e he
        exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)
      have hRcard : R.card ≤ ℓ := by
        exact (List.toFinset_card_le p.edges).trans (by simpa using hplen)
      have hbranch (e : Sym2 V) :
          ∃ S : Finset (Sym2 V),
            (S : Set (Sym2 V)) ⊆ (G.deleteEdges {e}).edgeSet ∧
            S.card ≤ (ℓ + 1) ^ (t + 1) ∧
            ∀ E : Finset (Sym2 V), E.card < t →
              ShortOdd ((fromEdgeSet (S : Set (Sym2 V))).deleteEdges
                (E : Set (Sym2 V))) ℓ := by
        apply ih
        intro E hE
        have hcard : (insert e E).card < t + 1 :=
          lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega)
        simpa only [deleteEdges_deleteEdges, Finset.coe_insert, Set.singleton_union]
          using h (insert e E) hcard
      choose F hFsub hFcard hFres using hbranch
      let S : Finset (Sym2 V) := R ∪ R.biUnion F
      have hSsub : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
        intro e he
        rcases Finset.mem_union.mp he with he | he
        · exact hRsub he
        · obtain ⟨f, _, hef⟩ := Finset.mem_biUnion.mp he
          have hf := hFsub f hef
          rw [edgeSet_deleteEdges] at hf
          exact hf.1
      have hScard : S.card ≤ (ℓ + 1) ^ (t + 1 + 1) := by
        have hpow : ℓ ≤ (ℓ + 1) ^ (t + 1) :=
          (Nat.le_succ ℓ).trans (le_self_pow (by omega) (by omega))
        calc
          S.card ≤ R.card + (R.biUnion F).card := Finset.card_union_le _ _
          _ ≤ ℓ + ℓ * (ℓ + 1) ^ (t + 1) :=
            Nat.add_le_add hRcard
              ((Finset.card_biUnion_le_card_mul R F _ (fun e _ => hFcard e)).trans
                (Nat.mul_le_mul_right _ hRcard))
          _ ≤ (ℓ + 1) ^ (t + 1) + ℓ * (ℓ + 1) ^ (t + 1) :=
            Nat.add_le_add_right hpow _
          _ = (ℓ + 1) ^ (t + 1 + 1) := by rw [pow_succ]; ring
      refine ⟨S, hSsub, hScard, ?_⟩
      intro E hE
      by_cases hit : ∃ e ∈ R, e ∈ E
      · obtain ⟨e, heR, heE⟩ := hit
        have herase : (E.erase e).card < t := by
          have hpos : 0 < E.card := Finset.card_pos.mpr ⟨e, heE⟩
          rw [Finset.card_erase_of_mem heE]
          omega
        apply ShortOdd.mono (h := hFres e (E.erase e) herase)
        intro a b hab
        rw [deleteEdges_adj, fromEdgeSet_adj] at hab ⊢
        refine ⟨⟨Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, heR, hab.1.1⟩), hab.1.2⟩, ?_⟩
        have hf := hFsub e hab.1.1
        rw [edgeSet_deleteEdges] at hf
        intro habE
        apply hab.2
        exact Finset.mem_erase.mpr ⟨by simpa using hf.2, habE⟩
      · have hpS : ∀ e, e ∈ p.edges →
            e ∈ ((fromEdgeSet (S : Set (Sym2 V))).deleteEdges
              (E : Set (Sym2 V))).edgeSet := by
          intro e he
          rw [edgeSet_deleteEdges, edgeSet_fromEdgeSet]
          refine ⟨⟨Finset.mem_union_left _ (List.mem_toFinset.mpr he),
            G.edgeSet_subset_compl_diagSet (p.edges_subset_edgeSet he)⟩, ?_⟩
          intro heE
          exact hit ⟨e, List.mem_toFinset.mpr he, heE⟩
        refine ⟨v, p.transfer _ hpS, ?_, ?_⟩
        · simpa only [Walk.length_transfer] using hpodd
        · simpa only [Walk.length_transfer] using hplen

/-- Adding isolated ambient vertices to a bipartite subgraph preserves bipartiteness. -/
private theorem bipartite_spanningCoe_of_coe {G : SimpleGraph V} (A : G.Subgraph)
    (h : A.coe.IsBipartite) : A.spanningCoe.IsBipartite := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨Coloring.mk (fun v => if hv : v ∈ A.verts then c ⟨v, hv⟩ else 0) ?_⟩
  intro v w hvw
  have hv : v ∈ A.verts := A.edge_vert hvw
  have hw : w ∈ A.verts := A.edge_vert (A.adj_symm hvw)
  simpa only [dif_pos hv, dif_pos hw] using
    c.valid (show A.coe.Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw)

/-- Short odd-walk resilience has a finite subgraph witness, with the ambient
edge-deletion interface and the bound used in `obstructionBound`.

The proof in fact does not need the positivity hypotheses. -/
theorem finite_subgraph_of_shortOdd_resilience (G : SimpleGraph V) (ℓ t : ℕ)
    (_hℓ : 1 ≤ ℓ) (_ht : 1 ≤ t)
    (h : ∀ E : Finset (Sym2 V), E.card < t →
      ShortOdd (G.deleteEdges (E : Set (Sym2 V))) ℓ) :
    ∃ A : G.Subgraph, A.verts.Finite ∧
      A.verts.ncard ≤ 2 * (ℓ + 1) ^ (t + 1) ∧
      ∀ E : Finset (Sym2 V), E.card < t →
        ¬ (A.deleteEdges (E : Set (Sym2 V))).coe.IsBipartite := by
  classical
  obtain ⟨S, hSsub, hScard, hSres⟩ := finite_edges_of_shortOdd_resilience G ℓ t h
  let W : Finset V := S.biUnion Sym2.toFinset
  have hWcard : W.card ≤ 2 * S.card := by
    calc
      W.card ≤ S.card * 2 := Finset.card_biUnion_le_card_mul S Sym2.toFinset 2
        (fun e _ => by rw [Sym2.card_toFinset]; split_ifs <;> omega)
      _ = 2 * S.card := Nat.mul_comm _ _
  let A : G.Subgraph :=
    { verts := (W : Set V)
      Adj := (fromEdgeSet (S : Set (Sym2 V))).Adj
      adj_sub := fun hadj => hSsub hadj.1
      edge_vert := fun {v w} hadj =>
        Finset.mem_biUnion.mpr ⟨s(v, w), hadj.1, by simp⟩
      symm := (fromEdgeSet (S : Set (Sym2 V))).symm }
  refine ⟨A, W.finite_toSet, ?_, ?_⟩
  · change (W : Set V).ncard ≤ _
    rw [Set.ncard_coe_finset]
    exact hWcard.trans (Nat.mul_le_mul_left 2 hScard)
  · intro E hE hb
    have hb' := bipartite_spanningCoe_of_coe (A.deleteEdges (E : Set (Sym2 V))) hb
    have hsp : A.spanningCoe = fromEdgeSet (S : Set (Sym2 V)) := rfl
    rw [← Subgraph.deleteEdges_spanningCoe_eq, hsp] at hb'
    exact (hSres E hE).not_isBipartite hb'

end Erdos74Proof
