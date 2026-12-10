import Submission.StarWindowSampleRows

/-! # Simultaneous actual-core punctures under the SAME original product -/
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

/-- Full mask and true survivor-subtype half-gap and half-degrees. -/
def CorePass (z : V → Bool) : Prop := ∀ i : Host G Q,
  StarWindowPuncture.MaskControl (core G Q i) (coreSelected G Q z i) (5*p/2) (5*p/2) ∧
  StarWindowPuncture.Good (core G Q i) (coreSelected G Q z i) D.lambdaStar (1/2)

lemma core_gap (hN : Ω.card = D.N) (i : Host G Q) :
    StarWindow.HasGap (core G Q i) D.gamma := by
  have hg := Q.gap i.property
  simpa only [core, ScaleData.gamma, hN] using hg

lemma core_failure (T : Gates D) (hN : Ω.card = D.N) (i : Host G Q) :
    (law (anchors G Q)).prob (fun z => ¬(
      StarWindowPuncture.MaskControl (core G Q i) (coreSelected G Q z i) (5*p/2) (5*p/2) ∧
      StarWindowPuncture.Good (core G Q i) (coreSelected G Q z i) D.lambdaStar (1/2))) ≤
        (i.val.card : ℝ) *
          (StarWindowMask.Psi D.N (D.Rsm/2) (p/2) + Real.exp (-D.s)) := by
  let A := anchors G Q
  let mu := fun v : V => bernoulli (probability A v) (probability_nonneg A v) (probability_one A v)
  let E := fun z : CoreVertex G Q i → Bool => ¬(
    StarWindowPuncture.MaskControl (core G Q i) (StarWindowPuncture.selected z) (5*p/2) (5*p/2) ∧
    StarWindowPuncture.Good (core G Q i) (StarWindowPuncture.selected z) D.lambdaStar (1/2))
  change (piLaw mu).prob (fun z => E (fun v => z v.val)) ≤ _
  rw [prob_restrict mu (fun v => v ∈ (↑i.val : Set V)) E]
  have hp := StarWindowPuncture.initial_puncture_failure (core G Q i)
    (Q.core_connected i.val i.property) T.d0_pos T.gamma_pos
    (Q.helper_minimum i.val i.property) (core_gap G D Q hN i)
    (fun v : CoreVertex G Q i => probability A v.val)
    (fun v => probability_nonneg A v.val) (fun v => probability_le A v.val)
    T.s_pos.le (initial_scalar T)
  change (piLaw (fun v : CoreVertex G Q i => mu v.val)).prob E ≤ _ at hp
  have hm : (i.val.card : ℝ) ≤ D.N := by exact_mod_cast (by
    rw [←hN]
    exact Finset.card_le_card (host_subset G Q i) : i.val.card ≤ D.N)
  have hcard : Fintype.card (CoreVertex G Q i) = i.val.card := Fintype.card_coe i.val
  rw [hcard, smoothed_core_jump, ← p_eq_initial] at hp
  have hpsi := StarWindowMask.Psi_mono_A (R := D.Rsm/2) (tau := p/2)
    (Nat.cast_nonneg i.val.card) hm
  have hb : (piLaw (fun v : CoreVertex G Q i => mu v.val)).prob E ≤
      (i.val.card : ℝ) * (StarWindowMask.Psi D.N (D.Rsm/2) (p/2) + Real.exp (-D.s)) := by
    apply hp.trans
    nlinarith [mul_le_mul_of_nonneg_left hpsi (Nat.cast_nonneg (α := ℝ) i.val.card)]
  convert hb using 1 <;> congr!

/-- Summed matrix dimension is ∑ m_i ≤ N. No ambient factor is introduced. -/
theorem puncture_failure (T : Gates D) (hN : Ω.card = D.N) :
    (law (anchors G Q)).prob (fun z => ¬CorePass G D Q z) ≤
      D.P6 + (D.N : ℝ) * Real.exp (-D.s) := by
  have ht := all_tests_failure (law (anchors G Q))
    (fun i z => StarWindowPuncture.MaskControl (core G Q i) (coreSelected G Q z i) (5*p/2) (5*p/2) ∧
      StarWindowPuncture.Good (core G Q i) (coreSelected G Q z i) D.lambdaStar (1/2))
    (fun i => (i.val.card : ℝ) * (StarWindowMask.Psi D.N (D.Rsm/2) (p/2) + Real.exp (-D.s)))
    (core_failure G D Q T hN)
  apply ht.trans
  rw [← Finset.sum_mul]
  have hs : (∑ i : Host G Q, (i.val.card : ℝ)) ≤ D.N := by
    exact_mod_cast (by simpa only [←host_order G Q, hN] using host_sum G Q :
      (∑ i : Host G Q, i.val.card) ≤ D.N)
  have hb : 0 ≤ StarWindowMask.Psi D.N (D.Rsm/2) (p/2) + Real.exp (-D.s) :=
    add_nonneg (StarWindowMask.Psi_nonneg (Nat.cast_nonneg _)) (Real.exp_pos _).le
  calc
    _ ≤ (D.N : ℝ) * (StarWindowMask.Psi D.N (D.Rsm/2) (p/2) + Real.exp (-D.s)) :=
      mul_le_mul_of_nonneg_right hs hb
    _ = _ := by unfold ScaleData.P6 StarWindowMask.Psi StarWindowCutoff.Psi; ring
end StarWindowSample
