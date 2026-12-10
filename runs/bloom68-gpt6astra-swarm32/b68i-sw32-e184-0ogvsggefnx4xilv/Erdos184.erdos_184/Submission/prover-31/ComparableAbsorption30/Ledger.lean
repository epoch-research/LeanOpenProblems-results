import Submission.ComparableAbsorption30.TokenData
import Submission.TokenGraphStep.Outputs
import Submission.TerminalCleanup

/-!
# Exact original-edge completion of a comparable token run

The surviving store is cleaned by the proved mixed-role terminal theorem.  It
is then joined with the already emitted genuine cycles in the original graph.
All ever-created resources, including emitted spokes, remain permanently spent.
-/

set_option linter.style.openClassical false
open scoped Classical
open Finset SimpleGraph

namespace ComparableAbsorption30

variable {V : Type*} [Fintype V]
variable {G F : SimpleGraph V} {N : V → Finset V} {prior : Finset (Sym2 V)}

namespace Token

open Classical in
/-- The whole original footprint is the source graph plus exactly some fresh
owned spokes.  No bank is charged for another owner's terminal occurrence. -/
theorem history_physical_ledger
    (created : Finset (Token G F N prior))
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hinj : Set.InjOn source (created : Set (Token G F N prior)))
    (hcover : created.image source = F.edgeFinset) :
    ∃ spokes : Finset (Sym2 V),
      spokes ⊆ Finset.univ.biUnion (fun v => neighborBank v (N v)) ∧
      Disjoint spokes F.edgeFinset ∧ Disjoint spokes prior ∧
      created.biUnion (data G F N prior).resources = F.edgeFinset ∪ spokes ∧
      (∀ v, (spokes ∩ neighborBank v (N v)).card ≤ F.degree v) := by
  classical
  let history := created.biUnion (data G F N prior).resources
  have hsource (t : Token G F N prior) : t.source ∈ (data G F N prior).resources t := by
    exact (data G F N prior).edge_mem_resources t (1 : Fin 3)
  have hFsub : F.edgeFinset ⊆ history := by
    intro e he
    rw [← hcover] at he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_biUnion.mpr ⟨t, ht, hsource t⟩
  have hprior : Disjoint history prior := by
    apply Finset.disjoint_left.mpr
    intro e he hp
    obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp he
    rw [data_resources] at he
    exact Finset.disjoint_left.mp t.prior_disjoint he hp
  have hsub : history ⊆ F.edgeFinset ∪ Finset.univ.biUnion (fun v => neighborBank v (N v)) := by
    intro e he
    obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp he
    rw [data_resources, path_eq_length3Path t.path, length3Path_edges] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨t.path 1, Finset.mem_univ _, ?_⟩
      rw [Sym2.eq_swap]
      exact mem_neighborBank.mpr t.left_mem
    · exact Finset.mem_union_left _ (F.mem_edgeFinset.mpr t.middle_adj)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨t.path 2, Finset.mem_univ _, mem_neighborBank.mpr t.right_mem⟩
  let spokes := history \ F.edgeFinset
  refine ⟨spokes, ?_, Finset.sdiff_disjoint, hprior.mono_left Finset.sdiff_subset,
    (Finset.union_sdiff_of_subset hFsub).symm, ?_⟩
  · intro e he
    obtain ⟨hh, hf⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_union.mp (hsub hh)).resolve_left hf
  · intro v
    have hb : (history ∩ neighborBank v (N v)).card ≤ F.degree v := by
      have h := path_history_bank_budget F N created Token.path ∅ howned hF
        (fun t _ => t.middle_adj) (fun t _ => t.left_mem) (fun t _ => t.right_mem) hinj v
      have heq : (data G F N prior).resources = (fun t => pathEdges t.path) :=
        funext data_resources
      simpa only [Finset.empty_union, Finset.empty_inter, Finset.card_empty,
        zero_add, history, heq] using h
    exact (Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.Subset.rfl)).trans hb

open Classical in
omit [Fintype V] in
/-- Genuine paths supplied to terminal cleanup with exact immutable edges. -/
theorem isTokenPath (t : Token G F N prior) :
    TerminalCleanup.IsTokenPath ((data G F N prior).walk t)
      ((data G F N prior).labels t) ((data G F N prior).resources t) 3 := by
  refine ⟨(data G F N prior).walk_isPath t, ?_, ?_, ?_⟩
  · rw [(data G F N prior).walk_length]
  · intro x hx hxa hxb
    exact (data G F N prior).walk_internal_mem_labels t hx hxa hxb
  · rw [← (data G F N prior).walk_edges_toFinset t, Walk.coe_edges_toFinset]

end Token

open Classical in
/-- Finish the current store and combine it with all emitted original cycles.
The output remains on the original `G.Subgraph` type and covers exactly the
whole immutable resource history, not the whole ambient graph by fiat. -/
theorem exists_completed_family
    (M : ℕ) (hM : 3 ≤ M) (hdegree : ∀ v, F.degree v ≤ M)
    (terminals : Finset V) (hterm : ∀ v, 0 < F.degree v → N v ⊆ terminals)
    (state : TokenStore.State (Token G F N prior))
    (hstate : TokenStore.Valid Token.source (Token.data G F N prior).key
      (Token.data G F N prior).resources (TokenPath.GoodBatch (Token.data G F N prior))
      (fun _ => 1) (M : ℝ) state) :
    ∃ pieces : Finset G.Subgraph,
      (∀ H ∈ pieces, ColoredLift.GoodPiece H) ∧
      Set.PairwiseDisjoint (pieces : Set G.Subgraph) Subgraph.edgeSet ∧
      (⋃ H ∈ pieces, H.edgeSet) =
        (state.created.biUnion (Token.data G F N prior).resources : Set (Sym2 V)) ∧
      pieces.card ≤ state.emitted.card + state.stored.card / M + 12 * terminals.card * M := by
  classical
  let D := Token.data G F N prior
  have hfreq (x : V) : (state.stored.filter (fun t => x ∈ D.labels t)).card ≤ M := by
    apply (Finset.card_le_card (Finset.filter_subset_filter _ hstate.stored_subset_created)).trans
    exact (Token.history_label_budget state.created hstate.source_injective x).trans (hdegree x)
  obtain ⟨Q, hQedge, hQdec⟩ := TerminalCleanup.supported_store_hasDecomposition
    state.stored terminals (fun t => t.path 0) (fun t => t.path 3) G D.labels D.resources
    (fun t _ => D.walk t) (ell := 3) (s := 2) hM hstate.key_injective
    (fun t _ => D.endpoints_ne (by omega) t) (fun t _ => Token.endpoints_mem terminals hterm t)
    (fun t _ => Token.isTokenPath t) (fun t _ => D.labels_nonempty (by omega) t)
    (fun t _ => (D.labels_card t).le) hfreq hstate.stored_resource_pairwise
  have hQG : Q ≤ G := by
    apply SimpleGraph.edgeSet_subset_edgeSet.mp
    rw [hQedge]
    intro e he
    obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp he
    exact D.resources_subset_edgeSet t he
  obtain ⟨residual, hresgood, hresdec, hrescard⟩ := hQdec
  obtain ⟨paid, hpaidgood, hpaidpair, hdis, hledger, hpaidcard⟩ :=
    TokenGraphStep.exists_paid_cycles_ledger D Token.source (fun _ => 1) (M : ℝ) state hstate
  let promoted := promoteDecomposition hQG residual
  have hpromote : (⋃ H ∈ promoted, H.edgeSet) = Q.edgeSet := hresdec.promote_iUnion hQG
  have hcross : ∀ H ∈ paid, ∀ K ∈ promoted, Disjoint H.edgeSet K.edgeSet := by
    intro H hH K hK
    apply hdis.symm.mono
    · exact Set.subset_iUnion₂_of_subset H hH Set.Subset.rfl
    · intro e he
      rw [← hQedge, ← hpromote]
      exact Set.mem_iUnion₂.mpr ⟨K, hK, he⟩
  refine ⟨paid ∪ promoted, ?_, ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hp | hr
    · exact Or.inl (hpaidgood H hp)
    · obtain ⟨K, hK, rfl⟩ := (mem_promoteDecomposition hQG residual H).mp hr
      exact (hresgood K hK).promote hQG
  · simpa only [Finset.coe_union] using hpaidpair.union (hresdec.promote_pairwiseDisjoint hQG)
      (fun H hH K hK _ => hcross H hH K hK)
  · calc
      (⋃ H ∈ paid ∪ promoted, H.edgeSet) =
          (⋃ H ∈ paid, H.edgeSet) ∪ (⋃ H ∈ promoted, H.edgeSet) := by
        ext e
        simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_union]
        aesop
      _ = (⋃ H ∈ paid, H.edgeSet) ∪ (state.stored.biUnion D.resources : Set (Sym2 V)) := by
        rw [hpromote, hQedge]
      _ = (state.created.biUnion D.resources : Set (Sym2 V)) := by
        rw [Set.union_comm]
        exact hledger.symm
  · have hp : promoted.card = residual.card := promoteDecomposition_card hQG residual
    have hr : residual.card ≤ state.stored.card / M + 12 * terminals.card * M := by
      simpa using hrescard
    have hu := Finset.card_union_le paid promoted
    omega

end ComparableAbsorption30
