import Submission.Proof.F160BridgeInterfaces
import Submission.Proof.NormalFormTools
import Submission.Proof.ThresholdEndpoint
import Submission.Proof.InactiveEndpoint
import Submission.Proof.MixedCoverageEndpoint
import Submission.Proof.ActualXLedger
import Submission.Proof.F160Cleanup

/-!
# Unconditional density-free bounded clean normal form

All real parameters, the bound K on the frozen graph B, and every order cutoff
are selected before the host. Every graph is on the ORIGINAL carrier V. Grids
are used only in the unchanged threshold host G₀, not asserted to survive a
paid deletion. The actual X ledger is applied before the rank-ten clean cut;
its X value can only decrease under that last cut with the SAME B.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset SimpleGraph
open scoped Classical
namespace F160Bridge
noncomputable section
open NormalForm
attribute [local instance 2000] WeakSector.graphDecidable

/-- No density, light-count, high-degree-window, packing, model, or normal-form
hypothesis: the exact common proposition is proved for every D, ε, ζ > 0. -/
theorem bounded_clean_normal_form : BoundedCleanNormalForm := by
  intro D ε ζ hD hε hζ
  let a : ℝ := min (ε / 8) (D / 4)
  let σ : ℝ := min (ε / 128) (ζ / 16)
  have ha : 0 < a := by dsimp [a]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have haε : a ≤ ε / 8 := min_le_left _ _
  have hσε : σ ≤ ε / 128 := min_le_left _ _
  have hσζ : σ ≤ ζ / 16 := min_le_right _ _
  -- Mixed coverage already absorbs the factor D internally in its W budget.
  obtain ⟨u₀,hu₀,Nm,hNm,hmixed⟩ :=
    MixedCoverage.source_free_statistics_cutoff.{0} D a (ζ / 8) hD ha (by positivity)
  let uStar : ℝ := min u₀ (min (σ / (2240 * D)) 2)
  have huStar : 0 < uStar := by dsimp [uStar]; positivity
  have huMixed : uStar ≤ u₀ := min_le_left _ _
  have huInactive : uStar ≤ σ / (2240 * D * 1) := by
    simpa only [mul_one] using
      ((min_le_right u₀ (min (σ / (2240 * D)) 2)).trans (min_le_left _ _))
  have huTwo : uStar ≤ 2 / ((1 : ℝ) * 1) := by
    simpa only [one_mul,div_one] using
      ((min_le_right u₀ (min (σ / (2240 * D)) 2)).trans (min_le_right _ _))
  obtain ⟨K,Nt,_hNt,hthreshold⟩ :=
    InitialThreshold.initial_threshold_clustering.{0} D (ε / 4) uStar hD
      (by positivity) huStar
  -- M = k = 1; the active/inactive theorem supplies a uniform prehost cutoff.
  obtain ⟨Ni,_hNi,hinactive⟩ :=
    InactiveGrid.canonical_active_inactive.{0} D σ hD hσ 1 (by norm_num)
      1 (by norm_num) uStar huStar.le huInactive huTwo
  obtain ⟨Nc,hcleanup⟩ := Density160.paid_cleanup K D (ε / 4) hD (by positivity)
  obtain ⟨Ns,_hNs,hsqrt⟩ := Subdivision.exists_order_sqrt_gt (18 * D / ζ)
  let N := max Nm (max Nt (max Ni (max Nc Ns)))
  refine ⟨N,hNm.trans (le_max_left _ _),?_⟩
  intro V _ G hn hfree hdegree
  have hbounds : Nm ≤ Fintype.card V ∧ Nt ≤ Fintype.card V ∧
      Ni ≤ Fintype.card V ∧ Nc ≤ Fintype.card V ∧ Ns ≤ Fintype.card V := by
    simpa only [N,max_le_iff] using hn
  obtain ⟨hnm,hnt,hni,hnc,hns⟩ := hbounds
  have hnpos : 0 < Fintype.card V := lt_of_lt_of_le (by omega : 0 < Nm) hnm
  let : Nonempty V := Fintype.card_pos_iff.mp hnpos
  -- The first paid graph is genuinely clustered at a bounded frozen B.
  obtain ⟨G₀,B,hG₀G,hbill₀,hcl₀,h9₀,hmeso₀,hB⟩ :=
    hthreshold V G hnt hfree hdegree
  have hfree₀ : F160.graph.Free G₀ := free_mono hG₀G hfree
  have hdegree₀ := degree_cap_mono hG₀G hdegree
  obtain ⟨C,_hCeq,hCsub,hCbill,hL,_hactive,hgrids⟩ :=
    hinactive V G₀ B hni hfree₀ hdegree₀ hmeso₀
  have hCsub₀ : C ⊆ G₀.edgeFinset := hCsub.trans
    (SimpleGraph.edgeFinset_mono (show G₀ \ InactiveGrid.active G₀ ≤ G₀ from
      fun _ _ he => he.1))
  let Gcut := G₀.deleteEdges C
  let G₁ := realPeel Gcut a
  have hGcut₀ : Gcut ≤ G₀ := G₀.deleteEdges_le C
  have hG₁cut : G₁ ≤ Gcut := realPeel_le Gcut a
  have hG₁₀ : G₁ ≤ G₀ := hG₁cut.trans hGcut₀
  have hG₁G : G₁ ≤ G := hG₁₀.trans hG₀G
  have hcl₁ : ActualContext.LocallyClustered G₁ B :=
    ModelAudit.clustered_subgraph hG₁₀ hcl₀
  have h9₁ : SquareCore.LocalNine G₁ B :=
    InitialThreshold.localNine_mono hG₁₀ le_rfl h9₀
  have hdegree₁ := degree_cap_mono hG₁₀ hdegree₀
  have hfloor : ∀ x, 0 < G₁.degree x →
      a * Real.sqrt (Fintype.card V) ≤ (G₁.degree x : ℝ) :=
    realPeel_degree Gcut a
  have hmeso₁ : SingleWeak.OffBMesocap G₁ (B.edgeFinset : Set (Sym2 V))
      (u₀ * Real.sqrt (Fintype.card V)) :=
    offBMesocap_mono hG₁₀
      (mul_le_mul_of_nonneg_right huMixed (Real.sqrt_nonneg _)) hmeso₀
  let T₁ := InactiveGrid.active G₀ ⊓ G₁
  have hTG : T₁ ≤ G₁ := inf_le_right
  have hgrids₁ : MixedCoverage.Grids T₁ G₀ := grids_restrict inf_le_left hgrids
  have hinactive₁ : G₁ \ T₁ ≤ Gcut \ InactiveGrid.active G₀ :=
    difference_inter_le hG₁cut
  have hL₁ : (InactiveGrid.L (G₁ \ T₁) B : ℝ) ≤ σ * (Fintype.card V : ℝ)^2 := by
    calc
      _ ≤ (InactiveGrid.L (Gcut \ InactiveGrid.active G₀) B : ℝ) :=
        Nat.cast_le.mpr (inactive_L_mono hinactive₁ B)
      _ ≤ _ := by simpa only [div_one] using hL
  -- G₁ has a positive-current-degree floor; the free ambient graph is still G₀.
  have hstats := hmixed V T₁ G₁ G₀ B hTG hG₁₀ hnm hdegree₁ hfloor h9₁
    hmeso₁ hgrids₁ hfree₀
  have hW : (MixedCoverage.Wstar T₁ G₁ B : ℝ) ≤ ζ / 8 * (Fintype.card V : ℝ)^2 :=
    hstats.2.le
  have hledger := ActualLedger.X_ledger_real T₁ G₁ B hTG hcl₁ h9₁
  have hσpay := mul_le_mul_of_nonneg_right hσζ (sq_nonneg (Fintype.card V : ℝ))
  have hepay := remaining_edges_bill G₁ hζ hdegree₁ (hsqrt _ hns).le
  have hX₁ : (ModelAudit.X G₁ B : ℝ) ≤ ζ * (Fintype.card V : ℝ)^2 := by
    nlinarith only [hledger,hW,hL₁,hσpay,hepay]
  -- The paid rank-ten/clean theorem is used only after actual clustering exists.
  have hmax₁ : (G₁.maxDegree : ℝ) ≤ D * Real.sqrt (Fintype.card V) := by
    obtain ⟨x,hx⟩ := G₁.exists_maximal_degree_vertex
    rw [hx]
    exact hdegree₁ x
  obtain ⟨Cclean,hCclean,hcleanbill,hJ₁,_hmaxJ,_hiso,hclJ,_hsep,hrank,hclean,_hlight⟩ :=
    hcleanup V G₁ B hnc hB hmax₁ (free_mono hG₁₀ hfree₀) hcl₁
  let J := G₁.deleteEdges Cclean
  have hXJ : (ModelAudit.X J B : ℝ) ≤ ζ * (Fintype.card V : ℝ)^2 :=
    (Nat.cast_le.mpr (ModelAudit.X_mono hJ₁ hcl₁)).trans hX₁
  refine ⟨J,B,hJ₁.trans hG₁G,?_,hclJ,hrank,hclean,hXJ⟩
  -- Four physical bills telescope on one original carrier. No vertex loss term.
  have hecut := InitialThreshold.edge_loss_of_cut G₀ C hCsub₀
  have hpeel := realPeel_bill Gcut a ha.le
  have heclean := InitialThreshold.edge_loss_of_cut G₁ Cclean hCclean
  rw [F160.Upper.rpow_three_halves (Nat.cast_nonneg _)] at hcleanbill
  have hcoeff : ε / 4 + 16 * σ + a + ε / 4 ≤ ε := by linarith only [haε,hσε,hε]
  have htotal := mul_le_mul_of_nonneg_right hcoeff
    (show 0 ≤ (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) by positivity)
  change (G₀.edgeFinset.card : ℝ) - (Gcut.edgeFinset.card : ℝ) = _ at hecut
  change (Gcut.edgeFinset.card : ℝ) - (G₁.edgeFinset.card : ℝ) ≤ _ at hpeel
  change (G₁.edgeFinset.card : ℝ) - (J.edgeFinset.card : ℝ) = _ at heclean
  nlinarith only [hbill₀,hecut,hCbill,hpeel,heclean,hcleanbill,htotal]

end
end F160Bridge
