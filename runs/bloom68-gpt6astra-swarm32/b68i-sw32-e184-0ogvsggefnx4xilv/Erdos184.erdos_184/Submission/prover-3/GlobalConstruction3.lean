import Submission.CFSTheorem24
import Submission.ComparableAssembly32
import Submission.OwnedCanonicalLedger20
import Submission.FarAbsorptionActual5
import Submission.FarOwnedSourceData12
import Submission.FarPoolBudget1
import Submission.FinalCleanup6

/-!
# The complete owned-spoke construction

All choices below are made from the proved graph-facing components.  In
particular there is only one reservoir, one comparable preprocessing record,
and one cleanup of the exact final residual.
-/

noncomputable section
open scoped Classical BigOperators
open SimpleGraph GlobalDecomposition26
set_option autoImplicit false
set_option linter.style.openClassical false

namespace GlobalConstruction3

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {O : OwnedOrientation23.Ownership G}

/-- Canonical physical banks and the selected pools discharge the graph-facing
far absorber's hypotheses, and the reservoir budget pays its whole cost. -/
theorem far_absorption (R : OwnedReservoir.Reservoir 4 O) (B : SimpleGraph V)
    (hBG : B ≤ G) (prior : Finset (Sym2 V))
    (hB : Disjoint B.edgeFinset (ComparableAssembly32.banks R))
    (hprior : prior ⊆ ComparableAssembly32.banks R)
    (hgood : ∀ v w, B.Adj v w → v ∉ OwnedReservoir.badVertices O R.pool)
    (hquota : ∀ v, (prior ∩ ComparableAssembly32.bank R v).card ≤
      12 * OwnedSpokeScales.threshold (OwnedDegreeBins.rank (G.degree v)) ^ 2) :
    ∃ (spent : Finset (Sym2 V)) (paid : Finset G.Subgraph),
      spent ⊆ ComparableAssembly32.banks R \ prior ∧
      (∀ H ∈ paid, Good H.coe) ∧
      (paid : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      footprint paid = (OwnedCanonicalLedger20.farSource G B).edgeFinset ∪ spent ∧
      (paid.card : ℝ) ≤ 163 * (Fintype.card V : ℝ) := by
  classical
  cases Subsingleton.elim (inferInstance : DecidableRel G.Adj)
    (fun a b => Classical.propDecidable (G.Adj a b))
  let ρ := FarOwnedSourceData12.rank G
  let N := FarOwnedSourceData12.bankN R
  have hbank : (Finset.univ.biUnion fun v => FarInsertion18.spokes v (N v)) =
      ComparableAssembly32.banks R := by
    rw [ComparableAssembly32.banks_eq_canonical]
    rfl
  have hcap : ∀ v, (prior ∩ FarInsertion18.spokes v (N v)).card ≤
      12 * OwnedBankScales.t (ρ v) ^ 2 := by
    intro v
    dsimp only [N]
    rw [FarOwnedSourceData12.spokes_bankN_eq, OwnedReservoirBanks.bank_eq]
    exact hquota v
  have hhead : ∀ i : FarSourceData12.Id G B ρ, ∀ v,
      v ∈ FarStarPairing.heads (FarStarRemainder12.N G B ρ)
        (FarStarRemainder12.P G B ρ) i →
      8 * OwnedBankScales.R (ρ v) ≤ (N v).card := by
    intro i v hv
    have hf := FarStarPairing.heads_far (FarStarRemainder12.N G B ρ)
      (FarStarRemainder12.P G B ρ) ρ (FarStarRemainder12.far_of_mem_N G B ρ) i hv
    have hn := FarStarPairing.heads_subset (FarStarRemainder12.N G B ρ)
      (FarStarRemainder12.P G B ρ) i hv
    have he := FarStarRemainder12.F_le_eligible G B ρ
      (FarStarRemainder12.adj_of_mem_N G B ρ i.1 v hn)
    have hp : 0 < ρ v := by omega
    have hg := hgood v i.1 (B.adj_symm he)
    rw [FarOwnedSourceData12.bankN_card]
    exact OwnedReservoirBanks.initial_bank_large R v hp hg
  have hFb : Disjoint (FarStarRemainder12.F G B ρ).edgeFinset
      (Finset.univ.biUnion fun v => FarInsertion18.spokes v (N v)) := by
    rw [hbank]
    exact hB.mono_left (SimpleGraph.edgeFinset_mono
      (FarStarRemainder12.F_le_eligible G B ρ))
  obtain ⟨S, D, hS, hSprior, _, _, _, hg, hd, hf, hc, _⟩ :=
    FarAbsorptionActual5.exists_absorption G B ρ hBG
      (fun v => FarOwnedSourceData12.degree_le_bound (G := G) v) N prior
      (FarOwnedSourceData12.bankN_adj R) (FarOwnedSourceData12.bankN_pairwise R)
      (by simpa only [hbank] using hprior) hcap hhead R.pool
      (FarOwnedSourceData12.bankN_subset_pool R) hFb
  refine ⟨S, D, ?_, hg, hd, ?_, ?_⟩
  · exact Finset.subset_sdiff.mpr ⟨by simpa only [hbank] using hS, hSprior⟩
  · rw [OwnedCanonicalLedger20.farSource_eq_native_remainder]
    exact hf
  · have hb : D.card ≤ 163 * Fintype.card V :=
      FarPoolBudget1.far_count_le R (FarAbsorption5.ranks ρ) hc
    exact_mod_cast hb

/-- An absolute slope once the single CFS constant has been fixed. -/
def totalConstant (K : ℝ) : ℝ :=
  (OwnedSpokeScales.degreeBound 0 : ℝ) + 600 * (1 + 2 * K) + 749 +
    FinalCleanup6.cleanupConstant

/-- The actual four paid phases and the single actual residual cleanup. -/
theorem decompose (K : ℝ) (hK : 0 ≤ K)
    (happrox : CFSApproximation.OrderApproximation.{u} K ((1 : ℝ) / 10))
    (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ totalConstant K * Fintype.card V := by
  classical
  obtain ⟨O, ⟨R⟩⟩ := OwnedReservoir.exists_owned_reservoir G (q := 4) (by omega)
  let B := OwnedInitialStage19.eligible R 0
  have hBG : B ≤ G := OwnedInitialStage19.eligible_le R 0
  have hB : Disjoint B.edgeFinset (ComparableAssembly32.banks R) := by
    rw [← OwnedCanonicalLedger20.reserved_edgeFinset_eq_banks]
    exact SimpleGraph.disjoint_edgeFinset.mpr
      (OwnedInitialStage19.disjoint_reserved_eligible R 0).symm
  have hgood : ∀ v w, B.Adj v w → v ∉ OwnedReservoir.badVertices O R.pool := by
    intro v w h
    exact (OwnedInitialStage19.eligible_owners R h).2.1
  have hlarge : ∀ v w, B.Adj v w → 1 ≤ OwnedDegreeBins.rank (G.degree v) := by
    intro v w h
    exact (OwnedInitialStage19.eligible_owners R h).1
  let A := ComparableAssembly32.Preprocess.preprocess R happrox hK B hBG 1
    (by omega) hB hgood hlarge
  obtain ⟨C⟩ := A.exists_absorption
  obtain ⟨SF, DF, hSF, hgF, hdF, hfF, hcF⟩ :=
    far_absorption R B hBG C.spent hB C.spent_subset hgood C.owner_budget
  have hSC' : C.spent ⊆ (OwnedInitialStage19.reserved R).edgeFinset := by
    simpa only [OwnedCanonicalLedger20.reserved_edgeFinset_eq_banks] using C.spent_subset
  have hSF' : SF ⊆ (OwnedInitialStage19.reserved R).edgeFinset \ C.spent := by
    simpa only [OwnedCanonicalLedger20.reserved_edgeFinset_eq_banks] using hSF
  obtain ⟨DI, hgI, hdI, hfI, hcI⟩ :=
    OwnedCanonicalLedger20.exists_initial_family_with_footprint_real R 0
  let L := OwnedCanonicalLedger20.ofRecords R 0 A C.spent SF hSC' hSF'
  let pieces : Fin 4 → Finset G.Subgraph := ![DI, A.batch.paidUnion, C.pieces, DF]
  have hfoot : ∀ i, footprint (pieces i) = L.paid i :=
    OwnedCanonicalLedger20.four_footprints R 0 A C.spent SF hSC' hSF'
      DI C.pieces DF hfI C.footprint_eq hfF
  have hlocal : ∀ i, (pieces i : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet := by
    intro i
    fin_cases i
    · exact hdI
    · exact A.batch.paidUnion_pairwise
    · exact C.pairwise
    · exact hdF
  have hpaidGood : ∀ i, ∀ H ∈ pieces i, Good H.coe := by
    intro i
    fin_cases i
    · exact hgI
    · exact fun _ h => A.batch.paidUnion_globalGood h
    · exact C.good
    · exact hgF
  let n : ℝ := Fintype.card V
  let cost : Fin 4 → ℝ :=
    ![((OwnedSpokeScales.degreeBound 0 : ℝ) + 4) * n,
      600 * (1 + 2 * K) * n, 582 * n, 163 * n]
  have hcost : ∀ i, ((pieces i).card : ℝ) ≤ cost i := by
    intro i
    fin_cases i
    · exact hcI
    · exact A.paid_card_le hK
    · exact C.card_le
    · exact hcF
  have hs := OwnedCanonicalLedger20.residual_edgeSets_disjoint R 0 A C.spent SF hSC' hSF'
  have hR : L.residualGraph ≤
      (FarExceptionActual9.exceptions G B ⊔ A.batch.parked) ⊔
        OwnedReservoirProfile.unusedGraph R (C.spent ∪ SF) := by
    rw [show L.residualGraph =
      FarExceptionActual9.exceptions G B ⊔ A.batch.parked ⊔
        OwnedBankGraph.availableGraph G (OwnedBankOrientationBridge.owner O)
          (OwnedInitialStage19.ownerPool R) (C.spent ∪ SF) from
        OwnedCanonicalLedger20.residualGraph_source R 0 A C.spent SF hSC' hSF']
    exact le_rfl
  have hcleanup := FinalCleanup6.exists_cleanup_unused R A.batch (C.spent ∪ SF)
    L.residualGraph hBG
    (ComparableAssembly32.Preprocess.sum_input_verts_le G B hBG
      (OwnedComparable2.indices G 1)) hs.1 hs.2.1 hs.2.2 hR
  obtain ⟨D, hg, hd, hc⟩ := L.exists_finish_bound_four pieces hfoot L.residualGraph
    L.residualGraph_edgeFinset cost (FinalCleanup6.cleanupConstant * n)
    hlocal hpaidGood hcost hcleanup
  refine ⟨D, hg, hd, hc.trans_eq ?_⟩
  have halgebra (a b c m : ℝ) :
      (a + 4) * m + 600 * (1 + 2 * b) * m + 582 * m + 163 * m + c * m =
        (a + 600 * (1 + 2 * b) + 749 + c) * m := by ring
  exact halgebra _ _ _ _

/-- One constant, chosen before the vertex type's finite data and the graph,
works for all finite simple graphs. Every substantive input is proved above. -/
theorem exists_linear_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * Fintype.card W := by
  obtain ⟨K, hK, happrox⟩ := CFSTheorem24.exists_orderApproximation.{u}
  refine ⟨totalConstant K, ?_, ?_⟩
  · unfold totalConstant
    have hpart : (0 : ℝ) ≤ 600 * (1 + 2 * K) :=
      mul_nonneg (by norm_num) (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hK))
    exact add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) hpart)
      (by norm_num)) FinalCleanup6.cleanupConstant_nonneg
  · intro W _ _ G
    exact decompose K hK happrox G

end GlobalConstruction3
