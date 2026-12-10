import Submission.StarWindowCutoffOldGates
import Submission.StarWindowCutoffMatrix
import Submission.StarWindowCutoffProbability

/-!
# One fixed natural cutoff for every retuned local star window

The cutoff is selected BEFORE the original natural order `N` and real scale
`h`, hence before any graph, sample, list, host, history, or later component.
All eleven old gates and the complete polynomial matrix/probability gates are
OUTPUTS. There is no assumed uniform asymptotic estimate or analytic oracle.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open Filter Topology
noncomputable section
namespace StarWindowCutoff
open ScaleData

/-- Finite eventual conjunction of every actual inequality, uniformly in `N`. -/
theorem eventually_gates : UniformEventually Gates := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_gap_upper,
    eventually_mass, eventually_qr_bill, eventually_exception_bill,
    eventually_selected_size, eventually_source_diet, eventually_shared_palette,
    eventually_weighted_column, eventually_small_risk, eventually_reservoir_log,
    eventually_taboo, eventually_bulk_compensator, eventually_matrix_budget,
    eventually_scalar_probability, eventually_selected_probability]
    with h hh hgap hmass hqr hexc hsel hsource hpalette hcolumn hrisk hres htaboo hbulk
      hmatrix hscalar hselected N hw
  let D := scaleData N h
  have h1 : 1 ≤ D.h := by change 1 ≤ h; linarith
  have h0 : 0 < D.h := D.h_pos h1
  have hN := D.order_pos h1 hw
  have hm : D.B6 < 1 / 16 := hmatrix N hw
  obtain ⟨hp6, hc6, hr6, hh6, hpc6, hpre6⟩ := matrix_budget_components D hm
  have hs : D.scalarFailure < 1 / 32 := hscalar N hw
  have ht : D.selectedFailure < 1 / 32 := hselected N hw
  have hpre := preprocessing_budget D hs ht hpc6
  exact {
    h_two := hh
    order_window := hw
    d0_pos := D.d0_pos h0
    t_pos := D.t_pos h0
    q0_pos := D.q0_pos h0
    gamma_pos := D.gamma_pos h0 hN
    dStar_pos := D.dStar_pos h0
    lambdaStar_pos := D.lambdaStar_pos h0 hN
    g_pos := D.g_pos h0 hN
    s_pos := D.s_pos h1 hw
    q_pos := D.q_pos h0
    kStar_pos := D.kStar_pos h1 hw
    ell_pos := D.ell_pos
    q_le_order := D.q_le_order h1 hw
    gap_upper := hgap N hw
    local_gap := D.local_gap_of_gap_upper h0 (hgap N hw)
    mass := hmass N hw
    qr_bill := hqr N hw
    exception_bill := hexc N hw
    selected_size := hsel N hw
    source_diet := hsource N hw
    shared_palette := hpalette N hw
    weighted_column := hcolumn N hw
    small_risk := hrisk N hw
    reservoir_log := hres N hw
    taboo := htaboo N hw
    bulk_compensator := hbulk N hw
    matrix_budget := hm
    puncture_matrix := hp6
    color_matrix := hc6
    reservoir_matrix := hr6
    host_matrix := hh6
    matrix_preprocessing := hpre6
    scalar_probability := hs
    selected_probability := ht
    markov_probability := markov_probability
    preprocessing_probability := hpre.1
    positive_probability := hpre.2 }

/-- Complete all-real uniform cutoff. The natural witness precedes BOTH `N,h`. -/
theorem exists_fixed_cutoff :
    ∃ H0 : ℕ, 2 ≤ H0 ∧ ∀ (N : ℕ) (h : ℝ),
      (H0 : ℝ) ≤ h → h + 1 ≤ (N : ℝ) →
      (N : ℝ) ≤ h ^ (1001 / 1000 : ℝ) → Gates (scaleData N h) := by
  obtain ⟨H, hH⟩ := eventually_atTop.mp eventually_gates
  refine ⟨max 2 ⌈H⌉₊, le_max_left _ _, ?_⟩
  intro N h hh hlo hhi
  apply hH h _ N ⟨hlo, hhi⟩
  calc
    H ≤ (⌈H⌉₊ : ℝ) := Nat.le_ceil H
    _ ≤ (max 2 ⌈H⌉₊ : ℕ) := by exact_mod_cast le_max_right 2 ⌈H⌉₊
    _ ≤ h := hh

/-- A canonical once-fixed natural cutoff, independent of every input. -/
def fixedCutoff : ℕ := Classical.choose exists_fixed_cutoff

lemma fixedCutoff_two : 2 ≤ fixedCutoff := (Classical.choose_spec exists_fixed_cutoff).1

/-- Public application theorem, containing no numerical gate hypothesis. -/
theorem gates_of_large (N : ℕ) (h : ℝ) (hh : (fixedCutoff : ℝ) ≤ h)
    (hlo : h + 1 ≤ (N : ℝ)) (hhi : (N : ℝ) ≤ h ^ (1001 / 1000 : ℝ)) :
    Gates (scaleData N h) :=
  (Classical.choose_spec exists_fixed_cutoff).2 N h hh hlo hhi

/-- Enlarging the single cutoff once preserves all gates for all future calls. -/
theorem gates_of_larger_cutoff {H0 : ℕ} (hH0 : fixedCutoff ≤ H0)
    (N : ℕ) (h : ℝ) (hh : (H0 : ℝ) ≤ h)
    (hlo : h + 1 ≤ (N : ℝ)) (hhi : (N : ℝ) ≤ h ^ (1001 / 1000 : ℝ)) :
    Gates (scaleData N h) := by
  apply gates_of_large N h _ hlo hhi
  exact (by exact_mod_cast hH0 : (fixedCutoff : ℝ) ≤ (H0 : ℝ)).trans hh

/-- A prescribed extra fixed threshold can be imposed BEFORE `N,h`, e.g. by
an iteration assembler. This asserts no graph-packing conclusion. -/
theorem exists_fixed_cutoff_ge (K : ℕ) :
    ∃ H0 : ℕ, K ≤ H0 ∧ 2 ≤ H0 ∧ ∀ (N : ℕ) (h : ℝ),
      (H0 : ℝ) ≤ h → h + 1 ≤ (N : ℝ) →
      (N : ℝ) ≤ h ^ (1001 / 1000 : ℝ) → Gates (scaleData N h) := by
  refine ⟨max fixedCutoff K, le_max_right _ _, fixedCutoff_two.trans (le_max_left _ _), ?_⟩
  exact fun N h hh hlo hhi => gates_of_larger_cutoff (le_max_left _ _) N h hh hlo hhi

namespace Gates
variable {D : ScaleData} (hD : Gates D)
include hD

lemma coreMassGate : StarWindow.CoreMassGate D.h := hD.mass
lemma order_pos : 0 < (D.N : ℝ) := D.order_pos (by linarith [hD.h_two]) hD.order_window
lemma Rsm_pos : 0 < D.Rsm := D.Rsm_pos (by linarith [hD.h_two]) hD.order_window
lemma Bret_pos : 0 < D.Bret := D.Bret_pos (by linarith [hD.h_two]) hD.order_window
lemma probability_interval : 0 < 1 - D.preprocessingFailure ∧ 1 - D.preprocessingFailure ≤ 1 :=
  ⟨hD.positive_probability, by linarith [preprocessingFailure_nonneg D]⟩

/-- Raw local reservoir gate, at the REQUIRED tolerance `xi/4`. -/
lemma reservoir_polynomial :
    512 * (D.N : ℝ) * Psi D.N (6 * (2 ^ 14 : ℝ) / D.g) (reservoirXi / 4) < 1 / 16 :=
  hD.reservoir_matrix

/-- Raw initial-plus-color allowance for the finite preprocessing experiment. -/
lemma preprocessing_polynomial :
    (D.N : ℝ) * Psi D.N (D.Rsm / 2) (p / 2) +
      (16 * (D.N : ℝ) ^ 2 * Psi D.N (4 * D.Rsm) (1 / 128) +
        (D.q : ℝ) * D.N * Psi (2 * (D.N : ℝ) ^ 2 / D.q) (4 * D.Rsm) (1 / 128)) < 1 / 8 :=
  hD.matrix_preprocessing

end Gates
end StarWindowCutoff
