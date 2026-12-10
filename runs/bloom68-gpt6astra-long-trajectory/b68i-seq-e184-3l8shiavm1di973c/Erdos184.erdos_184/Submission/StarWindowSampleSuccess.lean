import Submission.StarWindowSamplePuncture
import Submission.StarWindowColorOwnerA

/-! # A passing original sample is produced, not assumed

The actual original product jointly passes all sample, source, core-survivor,
and aggregate bad-row tests. No return/color law is used in this calculation.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSample
open FiniteLaw StarWindowFiniteKernel StarWindowBernoulli StarWindowSource
open StarWindowAtom StarWindowAtom.Prepared StarWindowPreprocess StarWindowCutoff
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Ω P : Finset V} (D : ScaleData)
variable (Q : StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning)

structure Passing (z : V → Bool) : Prop where
  size_lower : p * D.N / 16 ≤ ((selectedSet z).card : ℝ)
  size_upper : ((selectedSet z).card : ℝ) ≤ 2 * p * D.N
  scalar : ScalarPass G D Q z
  cores : CorePass G D Q z
  omission_rows : debt G D Q z ≤ 1600 * p * D.N

def failureBudget : ℝ := D.P6 + 5 * (D.N : ℝ) * Real.exp (-D.s) + D.selectedFailure + 97/1600

/-- Exact original-prefix allowance. Returns/colors are separate conditional
experiments and are not illicitly asserted independent of this prefix. -/
theorem original_failure (T : Gates D) (hN : Ω.card = D.N) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) :
    (law (anchors G Q)).prob (fun z => ¬Passing G D Q z) ≤ failureBudget D := by
  let sizeGood := fun z : V → Bool =>
    p * D.N / 16 ≤ ((selectedSet z).card : ℝ) ∧ ((selectedSet z).card : ℝ) ≤ 2 * p * D.N
  have hsize := cardinality_failure (anchors G Q)
    (by simpa only [hN] using Q.anchor_mass) (anchors_order G D Q hN hP)
  have hscalar := scalar_failure G D Q T hN hP hclosed
  have hcores := puncture_failure G D Q T hN
  have hdebt := debt_failure G D Q T hN
  have hi : (law (anchors G Q)).prob (fun z => ¬Passing G D Q z) ≤
      (law (anchors G Q)).prob (fun z =>
        (¬sizeGood z ∨ ¬ScalarPass G D Q z) ∨
        (¬CorePass G D Q z ∨ 1600 * p * D.N < debt G D Q z)) := by
    apply prob_mono
    intro z hz
    by_contra hn
    simp only [not_or, not_not, not_lt] at hn
    exact hz ⟨hn.1.1.1,hn.1.1.2,hn.1.2,hn.2.1,hn.2.2⟩
  apply hi.trans
  have h1 := prob_or_le (law (anchors G Q)) (fun z => ¬sizeGood z) (fun z => ¬ScalarPass G D Q z)
  have h2 := prob_or_le (law (anchors G Q)) (fun z => ¬CorePass G D Q z)
    (fun z => 1600 * p * D.N < debt G D Q z)
  have h3 := prob_or_le (law (anchors G Q))
    (fun z => ¬sizeGood z ∨ ¬ScalarPass G D Q z)
    (fun z => ¬CorePass G D Q z ∨ 1600 * p * D.N < debt G D Q z)
  change (law (anchors G Q)).prob (fun z => ¬sizeGood z) ≤ D.selectedFailure at hsize
  unfold failureBudget
  linarith

lemma failureBudget_lt_one (T : Gates D) : failureBudget D < 1 := by
  have hsc := scalar_one_block T
  have hp := T.puncture_matrix
  have hs := T.selected_probability
  have hsp := T.scalar_probability
  unfold failureBudget
  nlinarith

/-- Every output is chosen under the original unconditioned p/zero product. -/
theorem exists_passing_sample (T : Gates D) (hN : Ω.card = D.N) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) :
    ∃ z : V → Bool, 0 < (law (anchors G Q)).weight z ∧ Passing G D Q z := by
  obtain ⟨z,hz,hpass⟩ := exists_positive_outside (law (anchors G Q)) (fun z => ¬Passing G D Q z)
    ((original_failure G D Q T hN hP hclosed).trans_lt (failureBudget_lt_one D T))
  exact ⟨z,hz,not_not.mp hpass⟩

/-- Translate the passing ORIGINAL sample to Owner A's primitive tests, with
its actual planning-core degrees (not ambient helper degrees). -/
theorem originalTests (T : Gates D) (hN : Ω.card = D.N) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    (z : V → Bool) (hz : 0 < (law (anchors G Q)).weight z) (hzpass : Passing G D Q z) :
    StarWindowColor.OriginalTests G (anchors G Q) (selectedSet z) (exceptions G Q) (home G Q)
      p D.t D.s D.d0 D.h D.q (oldDegree G Q) (refDegree G Q z) := by
  refine {
    selected_anchors := selected_subset (anchors G Q) z hz
    anchors_hosted := fun v hv => anchor_hosted G Q hv
    exceptions_disjoint := Q.exceptional_disjoint
    p_nonneg := p_pos.le
    p_small := p_small
    s_nonneg := T.s_pos.le
    t_nonneg := T.t_pos.le
    d0_pos := T.d0_pos
    h_pos := StarWindowPreprocess.h_pos T
    q_pos := T.q_pos
    t_order := ?_
    external_exposure := fun v hv => exposure G D Q hP hclosed v (selected_subset _ z hz hv)
    internal_scalar := hzpass.scalar.internal
    external_scalar := hzpass.scalar.external
    normal_source := hzpass.scalar.normal
    exceptional_source := hzpass.scalar.exceptional
    reference_degrees := ?_
    source_gate := T.source_diet
    shared_gate := by simpa only [ScaleData.Bret, StarWindowSource.Bret, zpow_neg, zpow_ofNat, one_div] using T.shared_palette
    return_union_gate := ?_ }
  · intro i
    have ht := t_le_half T
    exact ht.trans (by simpa only [host_order G Q] using (Q.order_gt_half i.val i.property).le)
  · apply reference_degrees G Q z (t_le_half T) T.d0_pos
    intro i
    have hc := (hzpass.cores i).2
    convert hc using 1
    simp only [ScaleData.lambdaStar, ScaleData.gamma, StarWindow.coreGap, hN]
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show ((anchors G Q).card : ℝ) ≤ D.N by exact_mod_cast anchors_order G D Q hN hP)
      (Real.exp_pos _).le)
    exact return_union T
end StarWindowSample
