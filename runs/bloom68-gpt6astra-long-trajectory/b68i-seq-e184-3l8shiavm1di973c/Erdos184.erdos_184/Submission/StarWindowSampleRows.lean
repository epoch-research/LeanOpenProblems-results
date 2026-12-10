import Submission.StarWindowSampleSource

/-! # Raw degree and prospective-source tests under the original product

Only support-sized rows and one source-private test per anchor are unioned.
All raw rows are tested, including rows at prospective selected centers.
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
variable (T : Gates D) (hN : Ω.card = D.N) (hP : P ⊆ Ω)
variable (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)

/-- One source-private host per receiver, fixed before the product draw. -/
def receiverHost (y : anchors G Q) : Host G Q := Classical.choose (anchor_hosted G Q y.property)
lemma receiverHost_spec (y : anchors G Q) : home G Q y.val = some (receiverHost G D Q y) :=
  Classical.choose_spec (anchor_hosted G Q y.property)

include hN hP in
lemma anchors_order : (anchors G Q).card ≤ D.N := by
  rw [←hN]
  exact Finset.card_le_card (anchors_support G Q hP)
include hP hclosed in
lemma exposure (v : V) (hv : v ∈ anchors G Q) :
    ((externalRow G (home G Q) v).card : ℝ) ≤ D.t :=
  (anchor_row_bounds G Q hP hclosed hv).2

def InternalPass (z : V → Bool) : Prop := ∀ v,
  (selectedCount (selectedSet z) (internalRow G (home G Q) v) : ℝ) ≤
    2 * p * oldDegree G Q v + D.s

def ExternalPass (z : V → Bool) : Prop := ∀ v ∉ exceptions G Q,
  (selectedCount (selectedSet z) (StarWindowReturn.externalAnchors G (anchors G Q) (home G Q) v) : ℝ) ≤
    2 * p * D.q + D.s

def NormalPass (z : V → Bool) : Prop := ∀ y ∈ anchors G Q,
  normalSelectedLoad G (anchors G Q) (exceptions G Q) (selectedSet z) (home G Q) y ≤
    2 * (p * D.t) + (D.t / 32) * D.s

def ExceptionalPass (z : V → Bool) : Prop := ∀ j y, y ∈ anchors G Q → home G Q y = some j →
  exceptionalSelectedLoad G (anchors G Q) (exceptions G Q) (selectedSet z) (home G Q) j y ≤
    2 * (p * D.t) + (D.t / 32) * D.s

include T hN hP hclosed in
lemma internal_failure : (law (anchors G Q)).prob (fun z => ¬InternalPass G D Q z) ≤
    (D.N : ℝ) * Real.exp (-D.s) := by
  let A := anchors G Q
  let row := internalRow (StarWindow.fullStarGraph G Ω P) (home G Q)
  have hi : (law A).prob (fun z => ¬InternalPass G D Q z) ≤
      (law A).prob (fun z => ∃ v ∈ Ω, 2 * (p * (row v).card) + D.s < count (row v) z) := by
    apply prob_mono_support
    intro z hz hn
    by_contra hnone
    apply hn
    intro v
    rw [internal_count_planning G Q hP hclosed (selectedSet z) (selected_subset A z hz) v,
      selectedCount_eq_count]
    change count (row v) z ≤ 2 * p * (row v).card + D.s
    by_cases hv : v ∈ Ω
    · exact le_of_not_gt (fun hb => hnone ⟨v,hv, by simpa [mul_assoc] using hb⟩)
    · have he := internal_row_empty_off_support G Q hv
      change row v = ∅ at he
      rw [he]
      simpa using T.s_pos.le
  apply hi.trans
  apply (prob_union_le _ Ω _).trans
  calc
    _ ≤ ∑ _v ∈ Ω, Real.exp (-D.s) := by
      apply Finset.sum_le_sum
      intro v _
      exact selected_upper_tail (probability A) (probability_nonneg A) (probability_one A)
        (row v) p_pos.le (fun w _ => probability_le A w) D.s
    _ = _ := by simp [hN]

include T hN hP hclosed in
lemma external_failure : (law (anchors G Q)).prob (fun z => ¬ExternalPass G D Q z) ≤
    (D.N : ℝ) * Real.exp (-D.s) := by
  let A := anchors G Q
  let row := StarWindowReturn.externalAnchors G A (home G Q)
  have hi : (law A).prob (fun z => ¬ExternalPass G D Q z) ≤
      (law A).prob (fun z => ∃ v ∈ Ω, v ∉ exceptions G Q ∧ 2 * p * D.q + D.s < count (row v) z) := by
    apply prob_mono
    intro z hn
    by_contra hnone
    apply hn
    intro v hvX
    rw [selectedCount_eq_count]
    by_cases hv : v ∈ Ω
    · exact le_of_not_gt (fun hb => hnone ⟨v,hv,hvX,hb⟩)
    · have he := externalAnchors_empty_outside G A (home G Q) Ω (anchors_closed G Q hclosed) hv
      change row v = ∅ at he
      change count (row v) z ≤ _
      rw [he]
      have hp := p_pos.le
      have hs := T.s_pos.le
      simp only [count, Finset.sum_empty]
      positivity
  apply hi.trans
  apply (prob_union_le _ Ω _).trans
  calc
    _ ≤ ∑ _v ∈ Ω, Real.exp (-D.s) := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hvX : v ∈ exceptions G Q
      · simpa [hvX, Distribution.prob] using (Real.exp_pos (-D.s)).le
      · have hr : ((row v).card : ℝ) ≤ D.q :=
          (external_order G Q hP hclosed T.q0_pos.le hvX).trans D.q0_le_q
        apply (prob_mono _ (fun z hz => ?_)).trans
          (selected_upper_tail (probability A) (probability_nonneg A) (probability_one A)
            (row v) p_pos.le (fun w _ => probability_le A w) D.s)
        nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*p by positivity [p_pos]), hz.2]
    _ = _ := by simp [hN]

include T hN hP hclosed in
lemma normal_failure : (law (anchors G Q)).prob (fun z => ¬NormalPass G D Q z) ≤
    (D.N : ℝ) * Real.exp (-D.s) := by
  have he : (fun z => ¬NormalPass G D Q z) =
      (fun z => ∃ y ∈ anchors G Q,
        2 * (p * D.t) + (D.t / 32) * D.s <
          normalSelectedLoad G (anchors G Q) (exceptions G Q) (selectedSet z) (home G Q) y) := by
    funext z
    simp [NormalPass]
  rw [he]
  apply (prob_union_le _ (anchors G Q) _).trans
  calc
    _ ≤ ∑ _y ∈ anchors G Q, Real.exp (-D.s) := by
      apply Finset.sum_le_sum
      intro y hy
      exact normal_source_test_tail G (anchors G Q) (exceptions G Q) (home G Q)
        (probability _) (probability_nonneg _) (probability_one _) p_pos.le T.t_pos
        (probability_le _) (exposure G D Q hP hclosed) hy D.s
    _ = ((anchors G Q).card : ℝ) * Real.exp (-D.s) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast anchors_order G D Q hN hP) (Real.exp_pos _).le

include T hN hP hclosed in
lemma exceptional_failure : (law (anchors G Q)).prob (fun z => ¬ExceptionalPass G D Q z) ≤
    (D.N : ℝ) * Real.exp (-D.s) := by
  let test := fun (y : anchors G Q) (z : V → Bool) =>
    exceptionalSelectedLoad G (anchors G Q) (exceptions G Q) (selectedSet z) (home G Q)
      (receiverHost G D Q y) y.val ≤ 2 * (p * D.t) + (D.t / 32) * D.s
  have hi : (law (anchors G Q)).prob (fun z => ¬ExceptionalPass G D Q z) ≤
      (law (anchors G Q)).prob (fun z => ¬∀ y, test y z) := by
    apply prob_mono
    intro z hz hall
    apply hz
    intro j y hy hj
    have he : receiverHost G D Q ⟨y,hy⟩ = j :=
      Option.some.inj ((receiverHost_spec G D Q ⟨y,hy⟩).symm.trans hj)
    simpa only [test, he] using hall ⟨y,hy⟩
  apply hi.trans
  apply (all_tests_failure _ test (fun _ => Real.exp (-D.s)) ?_).trans
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast anchors_order G D Q hN hP) (Real.exp_pos _).le
  · intro y
    simp only [test, not_le]
    exact exceptional_source_test_tail G (anchors G Q) (exceptions G Q) (home G Q)
      (probability _) (probability_nonneg _) (probability_one _) p_pos.le T.t_pos
      (probability_le _) (exposure G D Q hP hclosed) (receiverHost G D Q y) y.property D.s

structure ScalarPass (z : V → Bool) : Prop where
  internal : InternalPass G D Q z
  external : ExternalPass G D Q z
  normal : NormalPass G D Q z
  exceptional : ExceptionalPass G D Q z

include T hN hP hclosed in
theorem scalar_failure : (law (anchors G Q)).prob (fun z => ¬ScalarPass G D Q z) ≤
    4 * (D.N : ℝ) * Real.exp (-D.s) := by
  have hi : (law (anchors G Q)).prob (fun z => ¬ScalarPass G D Q z) ≤
      (law (anchors G Q)).prob (fun z =>
        ((¬InternalPass G D Q z) ∨ ¬ExternalPass G D Q z) ∨
        ((¬NormalPass G D Q z) ∨ ¬ExceptionalPass G D Q z)) := by
    apply prob_mono
    intro z hz
    by_contra hn
    simp only [not_or, not_not] at hn
    exact hz ⟨hn.1.1,hn.1.2,hn.2.1,hn.2.2⟩
  apply hi.trans
  have h1 := prob_or_le (law (anchors G Q))
    (fun z => ¬InternalPass G D Q z) (fun z => ¬ExternalPass G D Q z)
  have h2 := prob_or_le (law (anchors G Q))
    (fun z => ¬NormalPass G D Q z) (fun z => ¬ExceptionalPass G D Q z)
  have h3 := prob_or_le (law (anchors G Q))
    (fun z => ¬InternalPass G D Q z ∨ ¬ExternalPass G D Q z)
    (fun z => ¬NormalPass G D Q z ∨ ¬ExceptionalPass G D Q z)
  linarith [internal_failure G D Q T hN hP hclosed, external_failure G D Q T hN hP hclosed,
    normal_failure G D Q T hN hP hclosed, exceptional_failure G D Q T hN hP hclosed]
end StarWindowSample
