import Submission.FarAbsorptionCost5
import Submission.GroupedTokenCleanup5
import Submission.TokenOutputAssembly5
import Submission.FarInsertion18
import Submission.FarSourceData12

/-!
# Completing a far-edge insertion run

The existing finite store is cleaned separately at each original creation bin.
All original resources are then reassembled with the emitted cycles and parity
edges. The output is a native finite family of good subgraphs with its exact
physical footprint and the uniform `3*n + 40*Bfar` bound. This file does not
assume a cleanup oracle: the terminal decompositions are constructed by the
nonproper set-label theorem in `GroupedTokenCleanup5`.
-/

namespace FarAbsorption5

open SimpleGraph
open scoped BigOperators

variable {V T I : Type*} [Fintype V] [DecidableEq V] [DecidableEq T] [DecidableEq I]
  {G : SimpleGraph V}

/-- Immutable reciprocal credit of a source, at its original creation bin. -/
noncomputable def sourceCredit (rank : I → ℕ) (i : I) : ℝ :=
  1 / (4096 * (OwnedBankScales.D (rank i) : ℝ) ^ 2)

omit [DecidableEq I] in
lemma sourceCredit_nonneg (rank : I → ℕ) (i : I) : 0 ≤ sourceCredit rank i := by
  unfold sourceCredit
  positivity

open scoped Classical in
omit [DecidableEq I] in
/-- Group immutable source credit without counting a source at multiple scales. -/
theorem sourceCredit_sum_by_rank (S : Finset I) (J : Finset ℕ) (rank : I → ℕ)
    (hrank : ∀ i ∈ S, rank i ∈ J) :
    (∑ i ∈ S, sourceCredit rank i) =
      ∑ j ∈ J, ((S.filter (fun i => rank i = j)).card : ℝ) /
        (4096 * (OwnedBankScales.D j : ℝ) ^ 2) := by
  unfold sourceCredit
  rw [← Finset.sum_fiberwise_of_maps_to' hrank
    (fun j => 1 / (4096 * (OwnedBankScales.D j : ℝ) ^ 2))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]

open scoped Classical in
omit [DecidableEq T] in
/-- Source injection on the complete immutable history bounds any stored bin. -/
theorem stored_bin_card_le_sources (source : T → I) (rank : I → ℕ)
    (history stored : Finset T) (S : Finset I)
    (hinj : Set.InjOn source (history : Set T))
    (hsub : stored ⊆ history) (hcoverage : history.image source ⊆ S) (j : ℕ) :
    (stored.filter (fun t => rank (source t) = j)).card ≤
      (S.filter (fun i => rank i = j)).card := by
  apply Finset.card_le_card_of_injOn source
  · intro t ht
    obtain ⟨ht, hj⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨hcoverage (Finset.mem_image_of_mem source (hsub ht)), hj⟩
  · exact hinj.mono (fun _ ht => hsub (Finset.mem_filter.mp ht).1)

open scoped Classical in
omit [Fintype V] [DecidableEq T] in
/-- A fixed source label set controls the actual stored label frequency in its
creation bin. No properness or disjointness of these label sets is needed. -/
theorem stored_bin_label_count_le_sources (source : T → I) (rank : I → ℕ)
    (history stored : Finset T) (S : Finset I)
    (labels : T → Finset V) (sourceLabels : I → Finset V)
    (hinj : Set.InjOn source (history : Set T))
    (hsub : stored ⊆ history) (hcoverage : history.image source ⊆ S)
    (hlabels : ∀ t ∈ stored, labels t ⊆ sourceLabels (source t)) (j : ℕ) (v : V) :
    ((stored.filter (fun t => rank (source t) = j)).filter
      (fun t => v ∈ labels t)).card ≤
      ((S.filter (fun i => rank i = j)).filter (fun i => v ∈ sourceLabels i)).card := by
  apply Finset.card_le_card_of_injOn source
  · intro t ht
    obtain ⟨ht, hv⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht, hj⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hcoverage (Finset.mem_image_of_mem source (hsub ht)), hj⟩, hlabels t ht hv⟩
  · exact hinj.mono (fun _ ht => hsub
      (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1)

open scoped Classical in
/-- Complete terminal and parity assembly of a far insertion ledger. The only
algorithmic premise is its actual valid finite state and source coverage;
all terminal cleanup, output conversion, and cost summation are proved here. -/
theorem exists_pieces_of_valid
    (D : TokenPath.PathData G T 4) (source : T → I) (rank : I → ℕ)
    (S : Finset I) (J K : Finset ℕ) (terminals U : ℕ → Finset V) (a : ℕ → ℕ)
    (state : TokenStore.State T)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D)
      (fun t => sourceCredit rank (source t)) (1 / 128) state)
    (hcoverage : state.created.image source = S)
    (hrank : ∀ i ∈ S, rank i ∈ J)
    (hcount : ∀ j ∈ J, 2 * (S.filter (fun i => rank i = j)).card ≤
      a j * OwnedBankScales.D j)
    {n : ℕ} (hmass : (∑ j ∈ J, a j) ≤ n)
    (hclass : ∀ j ∈ J, ∀ v : V,
      ((state.stored.filter (fun t => rank (source t) = j)).filter
        (fun t => v ∈ D.labels t)).card ≤ OwnedBankScales.D j ^ 2)
    (hterm : ∀ t ∈ state.stored,
      D.path t 0 ∈ terminals (rank (source t)) ∧
        D.path t (Fin.last 4) ∈ terminals (rank (source t)))
    (hcover : ∀ j ∈ J,
      terminals j ⊆ (K.filter (fun k => j + 6 ≤ k)).biUnion U)
    (P : SimpleGraph V) (hP : P ≤ G) (hparity : P.edgeFinset.card ≤ n)
    (hdisj : Disjoint P.edgeSet (↑(state.created.biUnion D.resources) : Set (Sym2 V))) :
    ∃ F : Finset G.Subgraph,
      (∀ H ∈ F, GlobalDecomposition26.Good H.coe) ∧
      (F : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      GlobalDecomposition26.footprint F = P.edgeFinset ∪ state.created.biUnion D.resources ∧
      F.card ≤ 3 * n + 40 * ∑ k ∈ K.filter (fun k => 6 ≤ k),
        (U k).card * OwnedBankScales.D (k - 6) ^ 2 := by
  classical
  let count : ℕ → ℕ := fun j => (S.filter (fun i => rank i = j)).card
  let storedCount : ℕ → ℕ := fun j =>
    (state.stored.filter (fun t => rank (source t) = j)).card
  let budget : ℕ := ∑ j ∈ J,
    (storedCount j / OwnedBankScales.D j ^ 2 +
      20 * (terminals j).card * OwnedBankScales.D j ^ 2)
  have hcap (j : ℕ) : 3 ≤ OwnedBankScales.D j ^ 2 := by
    have hh := OwnedBankScales.two_le_D j
    nlinarith only [hh]
  have hsource (t : T) (ht : t ∈ state.stored) : source t ∈ S := by
    rw [← hcoverage]
    exact Finset.mem_image_of_mem source (hstate.stored_subset_created ht)
  obtain ⟨Q, hQ, hcleanup⟩ := GroupedTokenCleanup5.grouped_store_hasDecomposition_four
    D state.stored J (fun t => rank (source t)) terminals (fun j => OwnedBankScales.D j ^ 2)
    (fun t ht => hrank (source t) (hsource t ht)) hstate.key_injective
    hstate.stored_resource_pairwise (fun j _ => hcap j) hclass hterm
  change ColoredLift.HasDecomposition Q budget at hcleanup
  obtain ⟨F, hgood, hpair, hfoot, hcard⟩ :=
    TokenOutputAssembly5.exists_parity_created_singleEdges_pieces D hstate hQ hcleanup hP hdisj
  have hstored (j : ℕ) : storedCount j ≤ count j :=
    stored_bin_card_le_sources source rank state.created state.stored S hstate.source_injective
      hstate.stored_subset_created hcoverage.subset j
  have honline : (state.emitted.card : ℝ) / 128 ≤
      ∑ j ∈ J, (count j : ℝ) / (4096 * (OwnedBankScales.D j : ℝ) ^ 2) := by
    have hh := hstate.cost_le_source_credit (sourceCredit rank) hcoverage
      (fun _ _ => rfl) (fun i _ => sourceCredit_nonneg rank i)
    rw [sourceCredit_sum_by_rank S J rank hrank] at hh
    simpa only [count, div_eq_mul_inv, one_mul] using hh
  have hterminal : (budget : ℝ) ≤
      (∑ j ∈ J, (count j : ℝ) / (OwnedBankScales.D j : ℝ) ^ 2) +
        20 * ∑ j ∈ J, ((terminals j).card : ℝ) * (OwnedBankScales.D j : ℝ) ^ 2 := by
    have hh := GroupedTokenCleanup5.sum_cleanup_budget_four_cast_le J storedCount
      (fun j => (terminals j).card) (fun j => OwnedBankScales.D j ^ 2)
    simp only [Nat.cast_pow] at hh
    apply hh.trans
    apply add_le_add _ le_rfl
    apply Finset.sum_le_sum
    intro j _
    exact div_le_div_of_nonneg_right (by exact_mod_cast hstored j) (sq_nonneg _)
  have htotal := FarAbsorptionCost5.far_cost_D_sq_nat_le J K terminals U a count
    hcount hmass hparity hcover honline hterminal
  exact ⟨F, hgood, hpair, hfoot, hcard.trans htotal⟩


open scoped Classical in
/-- Finite original vertex ranks, including isolated and rank-zero vertices. -/
def ranks (ρ : V → ℕ) : Finset ℕ := Finset.univ.image ρ

open scoped Classical in
omit [DecidableEq V] in
/-- The rank fibers partition the original vertex set exactly. -/
lemma sum_rank_card (ρ : V → ℕ) :
    (∑ j ∈ ranks ρ, (Finset.univ.filter (fun v : V => ρ v = j)).card) =
      Fintype.card V := by
  simpa only [Finset.card_univ] using
    GroupedTokenCleanup5.sum_rank_filter_card (Finset.univ : Finset V) (ranks ρ) ρ
      (fun v _ => Finset.mem_image_of_mem ρ (Finset.mem_univ v))

open scoped Classical in
/-- The far pool mass charged only at the actual finitely many original ranks. -/
def farMass (ρ : V → ℕ) (U : ℕ → Finset V) : ℕ :=
  ∑ k ∈ (ranks ρ).filter (fun k => 6 ≤ k),
    (U k).card * OwnedBankScales.D (k - 6) ^ 2

open scoped Classical in
omit [DecidableEq T] in
/-- The full insertion-and-cleanup theorem for physical two-edge source data.
Unlike `exists_pieces_of_valid`, this theorem constructs the online state using
`FarInsertion18.exists_insertion_run`. Its remaining source counting premises
are supplied by the actual whole-star pairing adapter. -/
theorem exists_source_absorption
    (D : FarInsertion18.SourceData G I) (ρ : V → ℕ)
    (hD : FarInsertion18.Bounds D ρ) (U : ℕ → Finset V)
    (hpool : ∀ v : V, D.N v ⊆ U (ρ v))
    (hcount : ∀ j : ℕ,
      2 * (D.sourceIds.filter (fun i => ρ (D.center i) = j)).card ≤
        (Finset.univ.filter (fun v : V => ρ v = j)).card * OwnedBankScales.D j)
    (hlabels : ∀ j : ℕ, ∀ v : V,
      (D.sourceIds.filter (fun i => ρ (D.center i) = j ∧ v ∈ D.sourceLabels i)).card ≤
        OwnedBankScales.D j ^ 2)
    (P : SimpleGraph V) (hP : P ≤ G) (hparity : P.edgeFinset.card ≤ Fintype.card V)
    (hPdisj : Disjoint P.edgeFinset (D.allMiddles ∪ D.allBanks)) :
    ∃ (spent : Finset (Sym2 V)) (paid : Finset G.Subgraph),
      spent ⊆ D.allBanks ∧ Disjoint spent D.prior ∧ Disjoint spent D.allMiddles ∧
      (∀ v : V, (spent ∩ D.bank v).card ≤
        (D.sourceIds.filter (fun i => v = D.left i ∨ v = D.right i)).card) ∧
      (∀ v : V, ((D.prior ∪ spent) ∩ D.bank v).card ≤ OwnedBankScales.R (ρ v)) ∧
      (∀ H ∈ paid, GlobalDecomposition26.Good H.coe) ∧
      (paid : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      GlobalDecomposition26.footprint paid = (P.edgeFinset ∪ D.allMiddles) ∪ spent ∧
      paid.card ≤ 3 * Fintype.card V + 40 * farMass ρ U := by
  classical
  obtain ⟨state, _hrun, hvalid, hcoverage, _hcard, _hcredit⟩ :=
    FarInsertion18.exists_insertion_run hD
  let rank : I → ℕ := fun i => ρ (D.center i)
  let terms : ℕ → Finset V := fun j => ((ranks ρ).filter (fun k => j + 6 ≤ k)).biUnion U
  let a : ℕ → ℕ := fun j => (Finset.univ.filter (fun v : V => ρ v = j)).card
  have hstate : TokenStore.Valid FarInsertion18.Config.source D.pathData.key D.pathData.resources
      (TokenPath.GoodBatch D.pathData)
      (fun t => sourceCredit rank t.source) (1 / 128) state := hvalid
  have hsource (q : FarInsertion18.Config D) : q.source ∈ D.sourceIds := q.source_mem
  have hclass (j : ℕ) (_hj : j ∈ ranks ρ) (v : V) :
      ((state.stored.filter (fun q => rank q.source = j)).filter
        (fun q => v ∈ D.pathData.labels q)).card ≤ OwnedBankScales.D j ^ 2 := by
    have hh := stored_bin_label_count_le_sources FarInsertion18.Config.source rank
      state.created state.stored D.sourceIds D.pathData.labels D.sourceLabels
      hstate.source_injective hstate.stored_subset_created hcoverage.subset
      (fun q _ => (D.pathData_labels_source q).subset) j v
    apply hh.trans
    simpa only [Finset.filter_filter, rank] using hlabels j v
  have hterm : ∀ q ∈ state.stored,
      D.pathData.path q 0 ∈ terms (rank q.source) ∧
        D.pathData.path q (Fin.last 4) ∈ terms (rank q.source) := by
    intro q _
    constructor
    · apply Finset.mem_biUnion.mpr
      refine ⟨ρ (D.left q.source), Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem ρ (Finset.mem_univ _), hD.left_far q.source q.source_mem⟩, ?_⟩
      exact hpool _ q.first_mem
    · apply Finset.mem_biUnion.mpr
      refine ⟨ρ (D.right q.source), Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem ρ (Finset.mem_univ _), hD.right_far q.source q.source_mem⟩, ?_⟩
      exact hpool _ q.last_mem
  have hres : state.created.biUnion D.pathData.resources =
      D.allMiddles ∪ D.consumedSpokes state.created := D.created_resources_eq state.created hcoverage
  have hdisj : Disjoint P.edgeSet
      (↑(state.created.biUnion D.pathData.resources) : Set (Sym2 V)) := by
    rw [hres, ← SimpleGraph.coe_edgeFinset P]
    apply Finset.disjoint_coe.mpr
    exact hPdisj.mono_right (Finset.union_subset_union_right
      (D.consumedSpokes_subset_banks state.created))
  obtain ⟨paid, hgood, hpair, hfoot, hbound⟩ := exists_pieces_of_valid D.pathData
    FarInsertion18.Config.source rank D.sourceIds (ranks ρ) (ranks ρ) terms U a state
    hstate hcoverage (fun i _ => Finset.mem_image_of_mem ρ (Finset.mem_univ _))
    (fun j _ => hcount j) (sum_rank_card ρ).le hclass hterm (fun _ _ => Finset.Subset.refl _)
    P hP hparity hdisj
  refine ⟨D.consumedSpokes state.created, paid, D.consumedSpokes_subset_banks _,
    D.consumedSpokes_disjoint_prior _, D.consumedSpokes_disjoint_middles _,
    D.consumedSpokes_owner_bound _ hstate.source_injective,
    hD.prior_consumed_bank_bound _ hstate.source_injective,
    hgood, hpair, ?_, hbound⟩
  rw [hres, ← Finset.union_assoc] at hfoot
  exact hfoot

end FarAbsorption5
