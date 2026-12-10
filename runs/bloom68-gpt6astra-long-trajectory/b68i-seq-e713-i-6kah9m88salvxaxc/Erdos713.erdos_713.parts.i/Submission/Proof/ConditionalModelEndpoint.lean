import Submission.Proof.UnrestrictedCleanForm
import Submission.Proof.OriginalHostRepair

/-! Conditional R140 endpoint. This proves only the implication between the
BYTE-IDENTICAL common propositions. BoundedCleanNormalForm is a hypothesis;
neither it nor NearCriticalModels is asserted as an unconditional fact. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open TripleCore
open scoped Classical
namespace F160Bridge
noncomputable section
attribute [local instance 2000] Classical.decEq

/-- A uniform explicit density window, independent of every later cutoff. -/
def modelDelta (η : ℝ) : ℝ := η / modelBudgetConstant

theorem modelDelta_pos {η : ℝ} (hη : 0 < η) : 0 < modelDelta η :=
  div_pos hη modelBudgetConstant_pos

theorem modelDelta_budget (η : ℝ) : modelBudgetConstant * modelDelta η = η := by
  dsimp [modelDelta]
  exact mul_div_cancel₀ η modelBudgetConstant_pos.ne'

/-- The exact common-interface implication. Every normal-form, score, energy,
repair, carrier/order, and source-free transport used here is proved in the
owned source closure; the sole universal input is the named proposition hBF.
This works for every η>0, without assuming η≤1. -/
theorem boundedCleanNormalForm_implies_nearCriticalModels :
    BoundedCleanNormalForm → NearCriticalModels := by
  intro hBF η hη
  let t := modelDelta η
  have ht : 0 < t := modelDelta_pos hη
  -- D(t) is fixed INSIDE this density-free theorem before hBF is invoked.
  obtain ⟨N0,hN0,hform⟩ := unrestricted_clean_form hBF ht
  -- The original order is chosen last, after both uniform finite cutoffs.
  obtain ⟨N1,_hN1,hratio⟩ := degree_ratio_cutoff (degreeThreshold_pos t) ht
  refine ⟨t,ht,max N0 N1,hN0.trans (le_max_left _ _),?_⟩
  intro n hn hdiv G hf hdense
  have hN0n : N0 ≤ n := (le_max_left _ _).trans hn
  have hN1n : N1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.succ_le_iff.mp hN0) hN0n
  obtain ⟨J,B,hJG,_hfreeJ,hpaid,hdegree,hcl,hr,hclean,hX⟩ :=
    hform (Fin n) G (by simpa only [Fintype.card_fin] using hN0n) hf
  simp only [Fintype.card_fin] at hpaid hdegree hX
  have hdenseJ : (Real.sqrt 3/2-2*t)*densityScale n ≤ (J.edgeFinset.card : ℝ) := by
    change (Real.sqrt 3/2-t)*densityScale n ≤ (G.edgeFinset.card : ℝ) at hdense
    nlinarith only [hdense,hpaid]
  obtain ⟨Z,M,_hedge,hmodel,hXi⟩ := original_host_model G J B hJG hcl hr hclean
    hn0 hdiv ht hdegree (hratio n hN1n) hdenseJ hX hpaid
  have hbudget : modelBudgetConstant*t = η := modelDelta_budget η
  rw [hbudget] at hmodel hXi
  exact ⟨Z,M,hmodel,hXi⟩

end
end F160Bridge
