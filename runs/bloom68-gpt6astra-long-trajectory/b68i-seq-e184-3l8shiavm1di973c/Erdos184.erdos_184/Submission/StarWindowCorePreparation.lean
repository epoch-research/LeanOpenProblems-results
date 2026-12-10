import Submission.StarWindowCoreScales
import Submission.StarWindowPeelingOwnership

/-!
# Actual full-star preparation from raw finite graph data

`exists_fullStar_preparation` constructs every certificate in its result from
an actual finite trim/split execution. Its inputs are only graph/finite-set
hypotheses and explicit numeric gates. In particular, no core partition,
Cheeger inequality, connected planning graph, parity, or bounded ambient helper
degree is assumed. `exists_scaled_fullStar_preparation` uses the unchanged
geometry scales and an abstract positive retuning, with `1/100` as a corollary.

The original loss ledger is frozen BEFORE whole-core discards. The only later
use of that ledger is for retained-anchor incidences, never for all edges of
discarded cores. This tranche does not assert the LSMW physical consumer or EG.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A fully constructed preparation result. All proof fields are OUTPUTS of
`exists_fullStar_preparation`; none is a premise of that existence theorem. -/
structure FullStarPreparation (Ω P : Finset V) (h d t q a F : ℝ) where
  execution : Peeling (fullStarGraph G Ω P) d a Ω
  cut_bound : (execution.cuts.card : ℝ) ≤ a * F * (Ω.card : ℝ)
  original_loss_bound : (execution.loss.card : ℝ) < 2 * (Ω.card : ℝ) * d
  anchor_mass : 3 * (Ω.card : ℝ) / 16 ≤
    (anchors G P t (retainedCores G P t execution.cores)).card
  sum_order : (∑ U ∈ retainedCores G P t execution.cores, U.card) ≤ Ω.card
  anchor_density : ∀ U ∈ retainedCores G P t execution.cores,
    (U.card : ℝ) / 32 ≤ (goodEligible G P t U).card
  helper_minimum : ∀ U ∈ retainedCores G P t execution.cores,
    ∀ v : (↑U : Set V), d ≤ ((fullStarGraph G Ω P).induce (↑U : Set V)).degree v
  anchor_bounds : ∀ U ∈ retainedCores G P t execution.cores,
    ∀ v ∈ goodEligible G P t U,
      (externalDegree G U v : ℝ) ≤ t ∧
      h - t ≤ (degreeWithin (fullStarGraph G Ω P) U v : ℝ) ∧
      degreeWithin (fullStarGraph G Ω P) U v + externalDegree G U v = G.degree v
  order_gt_half : ∀ U ∈ retainedCores G P t execution.cores, h / 2 < (U.card : ℝ)
  core_count : ((retainedCores G P t execution.cores).card : ℝ) < 2 * (Ω.card : ℝ) / h
  core_gap : ∀ U ∈ retainedCores G P t execution.cores,
    HasGap ((fullStarGraph G Ω P).induce (↑U : Set V)) (a ^ 2 / (2 * (Ω.card : ℝ)))
  core_connected : ∀ U ∈ retainedCores G P t execution.cores,
    ((fullStarGraph G Ω P).induce (↑U : Set V)).Connected
  incidence_identity :
    (∑ x ∈ Ω, (externalRank G P t (retainedCores G P t execution.cores) x : ℝ)) =
      ∑ v ∈ anchors G P t (retainedCores G P t execution.cores),
        (anchorDeficit G P t (retainedCores G P t execution.cores) v : ℝ)
  incidence_bound :
    (∑ x ∈ Ω, (externalRank G P t (retainedCores G P t execution.cores) x : ℝ)) <
      4 * (Ω.card : ℝ) * d
  exceptional_disjoint :
    Disjoint (exceptional G Ω P t q (retainedCores G P t execution.cores))
      (anchors G P t (retainedCores G P t execution.cores))
  exceptional_bound :
    ((exceptional G Ω P t q (retainedCores G P t execution.cores)).card : ℝ) <
      4 * (Ω.card : ℝ) * d / q

/-- Complete finite preparation with explicit numerical gates. The execution,
partition, gap, first-trim records, retained mass, and exception budget are all
proved from the raw original full-star data. -/
theorem exists_fullStar_preparation {Ω P : Finset V} (hΩ : Ω.Nonempty) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    {h d t q a F : ℝ} (hh : 0 < h) (hd : 0 < d) (ht : 0 < t) (hq : 0 < q) (ha : 0 < a)
    (hdegree : ∀ v ∈ P, h ≤ (G.degree v : ℝ)) (hdensity : (Ω.card : ℝ) / 4 ≤ (P.card : ℝ))
    (hF : (Nat.log 2 Ω.card : ℝ) ≤ F)
    (hcut : a * F * (Ω.card : ℝ) < (Ω.card : ℝ) * d)
    (hmass : 4 * d / h + 4 * d / t ≤ (1 / 32 : ℝ))
    (hhalf : t ≤ h / 2) (htq : t ≤ q) :
    Nonempty (FullStarPreparation G Ω P h d t q a F) := by
  classical
  obtain ⟨T⟩ := exists_peeling (fullStarGraph G Ω P) d a Ω
  have hN : (0 : ℝ) < Ω.card := by exact_mod_cast Finset.card_pos.mpr hΩ
  have hR := retainedCores_subset G P t T.cores
  have hRC : (↑(retainedCores G P t T.cores) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ hU _ hW hne => T.cores_disjoint (hR hU) (hR hW) hne
  have hloss := T.loss_card_lt_two hd.le ha.le hF hcut
  have horder : ∀ U ∈ retainedCores G P t T.cores, h / 2 < (U.card : ℝ) :=
    fun _ hU => retained_order_gt G hP hclosed hdegree hhalf T hU
  have hsum := retained_sum_order_le G t T
  have hinc := retained_incidence_le G hP hclosed T hR (t := t)
  have hsupport :
      (∑ x ∈ Ω, (externalRank G P t (retainedCores G P t T.cores) x : ℝ)) =
        ∑ x, (externalRank G P t (retainedCores G P t T.cores) x : ℝ) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp only [externalRank_outside_support G hP hclosed hx, Nat.cast_zero]
  refine ⟨{
    execution := T
    cut_bound := T.cuts_card_le ha.le hF
    original_loss_bound := hloss
    anchor_mass := retained_anchor_mass G hP hclosed T hh ht hdegree hdensity hloss hmass
    sum_order := hsum
    anchor_density := fun _ hU => retainedCores_density G P t hU
    helper_minimum := ?_
    anchor_bounds := ?_
    order_gt_half := horder
    core_count := core_count_lt hh hN horder (by exact_mod_cast hsum)
    core_gap := ?_
    core_connected := ?_
    incidence_identity := hsupport.trans hinc.1
    incidence_bound := ?_
    exceptional_disjoint := exceptional_disjoint_anchors G Ω P htq hRC
    exceptional_bound := exceptional_card_lt G hP hclosed T hR hq hloss
  }⟩
  · intro U hU v
    rw [degree_induce_eq_degreeWithin]
    exact (T.cores_valid U (hR hU)).min_degree v v.property
  · intro U hU v hv
    have hv' := (mem_goodEligible G P t U v).mp hv
    exact ⟨hv'.2.2, good_reference_degree G hP hclosed hdegree hv,
      eligible_reference_degree_add_external G Ω P hP hclosed hv'.1⟩
  · intro U hU
    apply (T.cores_valid U (hR hU)).hasGap _ ha.le hN
    exact_mod_cast Finset.card_le_card (T.cores_subset U (hR hU))
  · intro U hU
    exact (T.cores_valid U (hR hU)).connected _ ha
  · rw [hsupport]
    linarith [hinc.2]

/-- The specified scale specialization, with `u` abstract and positive. -/
abbrev ScaledFullStarPreparation (Ω P : Finset V) (h u : ℝ) :=
  FullStarPreparation G Ω P h (coreScale h) (trimScale h) (exceptionScale h)
    (coreCutThreshold h u Ω.card) (coreLogFactor Ω.card)

/-- Actual-edge preparation at the specified unchanged geometry scales.
Only the numeric mass gate is deferred to a future fixed-cutoff theorem. -/
theorem exists_scaled_fullStar_preparation {Ω P : Finset V} (hPne : P.Nonempty) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    {h u : ℝ} (hh : 1 ≤ h) (hu : 0 < u) (hmass : CoreMassGate h)
    (hdegree : ∀ v ∈ P, h ≤ (G.degree v : ℝ)) (hdensity : (Ω.card : ℝ) / 4 ≤ (P.card : ℝ)) :
    Nonempty (ScaledFullStarPreparation G Ω P h u) := by
  have hh0 : 0 < h := lt_of_lt_of_le (by norm_num) hh
  have hΩ : Ω.Nonempty := hPne.mono hP
  exact exists_fullStar_preparation G hΩ hP hclosed hh0 (coreScale_pos hh0)
    (trimScale_pos hh0) (exceptionScale_pos hh0) (coreCutThreshold_pos hh0 u Ω.card)
    hdegree hdensity (log_le_coreLogFactor Ω.card)
    (coreCutThreshold_budget_lt hh hu (Finset.card_pos.mpr hΩ))
    (hmass.ratios hh0) (hmass.trim_le_half hh0) (trimScale_le_exceptionScale hh)

/-- The new `u = 1/100` preparation, not the obsolete `1/10` tuning. -/
theorem exists_retuned_fullStar_preparation {Ω P : Finset V} (hPne : P.Nonempty) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    {h : ℝ} (hh : 1 ≤ h) (hmass : CoreMassGate h)
    (hdegree : ∀ v ∈ P, h ≤ (G.degree v : ℝ)) (hdensity : (Ω.card : ℝ) / 4 ≤ (P.card : ℝ)) :
    Nonempty (ScaledFullStarPreparation G Ω P h plannedRetuning) :=
  exists_scaled_fullStar_preparation G hPne hP hclosed hh plannedRetuning_pos hmass hdegree hdensity

namespace ScaledFullStarPreparation

variable {G} {Ω P : Finset V} {h u : ℝ}

/-- The recorded cut budget keeps the abstract `h^(-u)` factor. -/
lemma cut_budget (Q : ScaledFullStarPreparation G Ω P h u) :
    (Q.execution.cuts.card : ℝ) ≤ (Ω.card : ℝ) * coreScale h * h ^ (-u) / 64 := by
  simpa only [coreCutThreshold_budget] using Q.cut_bound

/-- The requested exceptional exponent is `-3η/4 = -3/800`, independent of `u`. -/
lemma exceptional_power_bound (Q : ScaledFullStarPreparation G Ω P h u) (hh : 0 < h) :
    ((exceptional G Ω P (trimScale h) (exceptionScale h)
      (retainedCores G P (trimScale h) Q.execution.cores)).card : ℝ) <
      4 * (Ω.card : ℝ) * h ^ (-3 * coreEta / 4) := by
  have hb := Q.exceptional_bound
  rw [mul_div_assoc, coreScale_div_exceptionScale hh] at hb
  simpa only [coreEta, show (-3 * (1 / 200 : ℝ) / 4) = -3 / 800 by norm_num] using hb

/-- The precise existing gap API on each actual unchanged retained reference. -/
lemma gap (Q : ScaledFullStarPreparation G Ω P h u) {U : Finset V}
    (hU : U ∈ retainedCores G P (trimScale h) Q.execution.cores) :
    HasGap ((fullStarGraph G Ω P).induce (↑U : Set V)) (coreGap h u Ω.card) := Q.core_gap U hU

end ScaledFullStarPreparation
end StarWindow
