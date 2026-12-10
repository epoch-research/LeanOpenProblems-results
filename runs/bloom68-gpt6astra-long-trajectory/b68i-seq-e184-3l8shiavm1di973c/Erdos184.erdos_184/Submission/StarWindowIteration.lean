import Submission.StarWindowIterationComponents

/-!
# Conditional fixed-cutoff composition, NOT unconditional target completion

`FixedStarPacking CUTOFF` below is precisely the fixed-beta packing conclusion
from architecture §1, with only its graph/set/scale hypotheses. No analytic
oracle, reference invariant, or routing premise is hidden in this proposition.

Assuming this one proposition, the fixed ledger is chosen BEFORE the graph.
Strong induction is on actual edge count and covers ALL smaller finite even
graphs, on all vertex types, without an inherited window. Actual component
partitions are assembled with exact disjointness and a summed bill. The only
Big-O conversion is the existing `PhysicalGraph.EvenGraphReduction`.
-/

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

open SimpleGraph PhysicalGraph SelectiveScaffold StarWindowCompletion StarWindowPotential
  StarWindowPayment
open scoped Classical

universe u

namespace StarWindowIteration

/-- The HONEST remaining fixed-beta LSMW packing proposition. The returned
fields are ONLY the exact top-level physical packing conclusion. In particular
coverage is of full ORIGINAL ambient stars, and ambient connectedness is NOT
an input. This definition is neither an axiom nor a claim of its existence. -/
def FixedStarPacking (CUTOFF : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (Ω P : Finset V) (h : ℝ),
    EvenGraph G → P.Nonempty → P ⊆ Ω →
    (∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) →
    (Ω.card : ℝ) / 4 ≤ P.card →
    (∀ v ∈ P, h ≤ (G.degree v : ℝ)) →
    (CUTOFF : ℝ) ≤ h → (Ω.card : ℝ) ≤ h ^ (1001 / 1000 : ℝ) →
    ∃ D : Finset G.Subgraph, ∃ S : Finset V,
      S ⊆ P ∧ S.Nonempty ∧ S ≠ Finset.univ ∧
      (1 / (2 : ℝ)^44) * Ω.card ≤ S.card ∧
      (∀ C ∈ D, IsCycle C.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
      (∀ v ∈ S, ∀ w, G.Adj v w → ∃ C ∈ D, C.Adj v w) ∧
      (D.card : ℝ) < 20 * Ω.card

/-- One enlargement, independent of every graph, component, or scale. No
explicit value such as `ceil(exp(2^24))` is asserted for the LSMW cutoff. -/
noncomputable def fixedCutoff (CUTOFF : ℕ) : ℕ :=
  max CUTOFF (max ProtectedRotation.subpowerCutoff (2^50))

noncomputable def ledger (CUTOFF : ℕ) : ℝ := fixedCutoff CUTOFF

lemma cutoff_le_fixed (CUTOFF : ℕ) : CUTOFF ≤ fixedCutoff CUTOFF := le_max_left _ _

lemma subpower_le_fixed (CUTOFF : ℕ) : ProtectedRotation.subpowerCutoff ≤ fixedCutoff CUTOFF :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma large_le_fixed (CUTOFF : ℕ) : 2^50 ≤ fixedCutoff CUTOFF :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma ledger_large (CUTOFF : ℕ) : (2 : ℝ)^50 ≤ ledger CUTOFF := by
  unfold ledger
  exact_mod_cast large_le_fixed CUTOFF

lemma ledger_one (CUTOFF : ℕ) : 1 ≤ ledger CUTOFF := by
  have h := ledger_large CUTOFF
  norm_num at h
  linarith

lemma ledger_pos (CUTOFF : ℕ) : 0 < ledger CUTOFF := lt_of_lt_of_le (by norm_num) (ledger_one CUTOFF)

lemma ledger_packing (CUTOFF : ℕ) : (2 : ℝ)^44 ≤ ledger CUTOFF := by
  have h := ledger_large CUTOFF
  norm_num at h ⊢
  linarith

/-- Quantifier order of the once-fixed ledger choice. -/
theorem fixed_choice (CUTOFF : ℕ) :
    ∃ H : ℕ, CUTOFF ≤ H ∧ ProtectedRotation.subpowerCutoff ≤ H ∧ 2^50 ≤ H ∧
      ledger CUTOFF = (H : ℝ) :=
  ⟨fixedCutoff CUTOFF, cutoff_le_fixed _, subpower_le_fixed _, large_le_fixed _, rfl⟩

/-- Every positive connected even parent has a paid edge-decreasing operation.
The only unproved-in-this-module input is the EXACT packing proposition. -/
theorem paid_step {CUTOFF : ℕ} (hpack : FixedStarPacking.{u} CUTOFF)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hg : G.Connected) (hp : G ≠ ⊥) (he : EvenGraph G) :
    ∃ D : Finset G.Subgraph,
      (∀ C ∈ D, IsCycle C.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
      EvenGraph (remainder G D) ∧
      (remainder G D).edgeFinset.card < G.edgeFinset.card ∧
      (D.card : ℝ) ≤ ledger CUTOFF *
        (PhiLambda (ledger CUTOFF) G - PhiLambda (ledger CUTOFF) (remainder G D)) := by
  letI : Nonempty V := hg.nonempty
  by_cases hhigh : fixedCutoff CUTOFF ≤ G.minDegree
  · rcases ProtectedRotation.heavy_cycle_or_adaptive_subpower
      ((subpower_le_fixed CUTOFF).trans hhigh) with hheavy | hpatch
    · obtain ⟨v, C, hc, hw⟩ := hheavy
      have hcycles : ∀ B ∈ ({C.toSubgraph} : Finset G.Subgraph), IsCycle B.coe := by
        intro B hB
        have hBC := Finset.mem_singleton.mp hB
        subst B
        exact walk_isCycle_toSubgraph hc
      have hd : Set.PairwiseDisjoint (({C.toSubgraph} : Finset G.Subgraph) : Set G.Subgraph)
          Subgraph.edgeSet := by
        intro A hA B hB hne
        simp only [Finset.mem_coe, Finset.mem_singleton] at hA hB
        exact (hne (hA.trans hB.symm)).elim
      have hsmall : (remainder G {C.toSubgraph}).edgeFinset.card < G.edgeFinset.card := by
        apply remainder_edges_lt
        exact ⟨v, C.snd, C.toSubgraph, by simp, C.toSubgraph_adj_snd hc.not_nil⟩
      have hpaid := heavy_cycle_paid (ledger_one CUTOFF) hg C hc (by convert hw using 1; congr!)
      refine ⟨{C.toSubgraph}, hcycles, hd, remainder_even he hcycles hd, hsmall, ?_⟩
      simp only [Finset.card_singleton, Nat.cast_one]
      have hΛ := ledger_one CUTOFF
      nlinarith
    · obtain ⟨P, h, hP, hmin, _, hfour, hpower⟩ := hpatch
      let Ω := ProtectedRotation.closedNeighborhood G P
      have hPΩ : P ⊆ Ω := ProtectedRotation.subset_closedNeighborhood G P
      have hstars : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω := by
        intro v hv w hvw
        exact (ProtectedRotation.mem_closedNeighborhood G P w).mpr (Or.inr ⟨v, hv, hvw⟩)
      have hdensity : (Ω.card : ℝ) / 4 ≤ P.card := by
        have h4 : (Ω.card : ℝ) ≤ 4 * (P.card : ℝ) := by exact_mod_cast hfour
        linarith
      have hcut : (CUTOFF : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast (cutoff_le_fixed CUTOFF).trans (hhigh.trans hmin.minDegree_le)
      obtain ⟨D, S, _hSP, hS, hs, hret, hc, hd, hcover, hbill⟩ :=
        hpack G Ω P (h : ℝ) he hP hPΩ hstars hdensity
          (fun v hv => by exact_mod_cast hmin.2 v hv) hcut hpower
      have hpaid := star_packing_paid (ledger_packing CUTOFF) hg hP hPΩ hstars hs hret hcover hbill
      have hnonneg : 0 ≤ PhiLambda (ledger CUTOFF) G -
          PhiLambda (ledger CUTOFF) (remainder G D) :=
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)).trans hpaid.1
      have hsmall : (remainder G D).edgeFinset.card < G.edgeFinset.card := by
        obtain ⟨v, hv⟩ := hS
        have hpos : 0 < G.degree v := lt_of_lt_of_le (by norm_num) (degree_ge_two_of_connected_even hg hp he v)
        obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr ((degree_pos _ _).mp hpos)
        exact remainder_edges_lt ⟨v, w, hcover v hv w hw⟩
      exact ⟨D, hc, hd, remainder_even he hc hd, hsmall,
        hpaid.2.2.trans (mul_le_mul_of_nonneg_right (ledger_large CUTOFF) hnonneg)⟩
  · have hlow : (G.minDegree : ℝ) < ledger CUTOFF := by
      unfold ledger
      exact_mod_cast Nat.lt_of_not_ge hhigh
    obtain ⟨D, hc, hd, heR, hsmall, _, _, hbill⟩ :=
      low_degree_paid (ledger_pos CUTOFF) hg hp he hlow
    exact ⟨D, hc, hd, heR, hsmall, hbill⟩

/-- Strong induction on ACTUAL edge count, with all smaller even graphs in
its hypothesis. No selected pool, degree window, reference, or gap is inherited. -/
theorem potential_bound_of_fixedStarPacking {CUTOFF : ℕ} (hpack : FixedStarPacking.{u} CUTOFF)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (he : EvenGraph G) :
    ∃ D : Finset G.Subgraph, (∀ C ∈ D, IsCycle C.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ ledger CUTOFF * PhiLambda (ledger CUTOFF) G := by
  suffices ∀ n, ∀ {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U),
      H.edgeFinset.card = n → EvenGraph H →
      ∃ D : Finset H.Subgraph, (∀ C ∈ D, IsCycle C.coe) ∧ IsDecomposition H D ∧
        (D.card : ℝ) ≤ ledger CUTOFF * PhiLambda (ledger CUTOFF) H from
    this G.edgeFinset.card G rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ H hn heH
    apply assemble_component_bills (ledger CUTOFF) (ledger CUTOFF) H
    intro c
    by_cases hb : c.toSimpleGraph = ⊥
    · refine ⟨∅, by simp, ?_, ?_⟩
      · constructor
        · intro C hC; simp at hC
        · simpa only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty, edgeSet_bot] using
            (congrArg SimpleGraph.edgeSet hb).symm
      · simp [hb]
    · obtain ⟨D, hc, hd, heR, hsmall, hbill⟩ :=
        paid_step hpack c.toSimpleGraph c.connected_toSimpleGraph hb (component_even heH c)
      have hsmalln : (remainder c.toSimpleGraph D).edgeFinset.card < n :=
        hsmall.trans_le ((component_edges_le H c).trans_eq hn)
      obtain ⟨E, hcE, hdE, hbillE⟩ :=
        ih (remainder c.toSimpleGraph D).edgeFinset.card hsmalln _ rfl heR
      obtain ⟨F, hcF, hdF, hcardF⟩ := assemble_remainder hc hd hcE hdE
      refine ⟨F, hcF, hdF, ?_⟩
      have hcardR : (F.card : ℝ) ≤ (D.card : ℝ) + (E.card : ℝ) := by exact_mod_cast hcardF
      nlinarith

/-- The conditional even-graph theorem, with one absolute real constant. -/
theorem evenCycleBound_of_fixedStarPacking {CUTOFF : ℕ} (hpack : FixedStarPacking.{u} CUTOFF) :
    EvenCycleBound.{u} (2 * ledger CUTOFF) := by
  intro V _ _ G he
  obtain ⟨D, hc, hd, hb⟩ := potential_bound_of_fixedStarPacking hpack G he
  refine ⟨D, hc, hd, hb.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (PhiLambda_le_twice_card (ledger_pos CUTOFF).le G) (ledger_pos CUTOFF).le
  nlinarith

/-- The same absolute bound with a finite NATURAL constant. -/
theorem evenCycleBoundNat_of_fixedStarPacking {CUTOFF : ℕ} (hpack : FixedStarPacking.{u} CUTOFF) :
    EvenCycleBoundNat.{u} (2 * fixedCutoff CUTOFF) := by
  intro V _ _ G he
  obtain ⟨D, hc, hd, hb⟩ := evenCycleBound_of_fixedStarPacking hpack G he
  refine ⟨D, hc, hd, ?_⟩
  unfold ledger at hb
  exact_mod_cast hb

/-- Existential cutoff stays outside ALL graph quantifiers. This is a LOCAL
CONDITIONAL REDUCTION, not an unconditional proof of any packing theorem. -/
theorem exists_evenCycleBound_of_exists_fixedStarPacking
    (hpack : ∃ CUTOFF : ℕ, FixedStarPacking.{u} CUTOFF) :
    ∃ C : ℝ, EvenCycleBound.{u} C := by
  obtain ⟨CUTOFF, hp⟩ := hpack
  exact ⟨2 * ledger CUTOFF, evenCycleBound_of_fixedStarPacking hp⟩

/-- Arbitrary-graph linear bound; all parity-forest single edges are counted. -/
theorem linear_bound_of_fixedStarPacking {CUTOFF : ℕ} (hpack : FixedStarPacking.{u} CUTOFF)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ C ∈ D, IsCycleOrEdge C.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ (2 * ledger CUTOFF + 1) * (Fintype.card V : ℝ) :=
  linear_bound_of_even_cycle_bound (evenCycleBound_of_fixedStarPacking hpack) G

/-- Target-shaped consequence, still CONDITIONAL ONLY on the exact fixed
packing proposition. The Big-O proof is the pre-existing reduction. -/
theorem target_of_exists_fixedStarPacking
    (hpack : ∃ CUTOFF : ℕ, FixedStarPacking.{u} CUTOFF) : TargetProperty.{u} :=
  target_of_even_cycle_bound (exists_evenCycleBound_of_exists_fixedStarPacking hpack)

end StarWindowIteration
