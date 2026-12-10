import Submission.StarWindowMaskIndependent
import Submission.StarWindowPunctureGeometry

/-!
# Actual independent puncture law and its survivor-subtype event

One original product sample simultaneously controls the FULL smoothed mask,
every original degree row, and the gap/degree of the actual induced survivor
graph. The failure bound is explicit M6 plus scalar row tails. No cutoff or
concentration-existence oracle is assumed.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open StarWindow StarWindowMask StarWindowBernoulli StarWindowFiniteKernel FiniteLaw
noncomputable section
namespace StarWindowPuncture
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph row is literally a count under the original product assignment. -/
lemma maskDegree_selected (x : V → Bool) (v : V) :
    maskDegree G (selected x) v = count (G.neighborFinset v) x := by
  unfold maskDegree selected count bit
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hx : x w = true <;> by_cases ha : G.Adj v w <;> simp [hx, ha]

/-- A scalar row estimate at its ACTUAL original degree, including selected centers. -/
theorem independent_row_tail {d zeta s : ℝ} (hd : 0 < d) (hs : 0 ≤ s)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ))
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (hzeta : 0 ≤ zeta) (hq : ∀ v, q v ≤ zeta) (v : V) :
    (sample q hq0 hq1).prob (fun x =>
      (2 * zeta + s / d) * (G.degree v : ℝ) < maskDegree G (selected x) v) ≤ Real.exp (-s) := by
  have hb : 2 * (zeta * (G.degree v : ℝ)) + s ≤
      (2 * zeta + s / d) * (G.degree v : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (hdegree v) (div_nonneg hs hd.le)
    have he : (s / d) * d = s := div_mul_cancel₀ s (ne_of_gt hd)
    rw [he] at hm
    nlinarith
  apply (prob_mono (sample q hq0 hq1) (fun x hx => ?_)).trans
    (selected_upper_tail q hq0 hq1 (G.neighborFinset v) hzeta (fun w _ => hq w) s)
  rw [maskDegree_selected] at hx
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using lt_of_le_of_lt hb hx

/-- Simultaneous scalar rows of ONE sample; the rows themselves need not be independent. -/
theorem independent_rows_tail {d zeta s : ℝ} (hd : 0 < d) (hs : 0 ≤ s)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ))
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (hzeta : 0 ≤ zeta) (hq : ∀ v, q v ≤ zeta) :
    (sample q hq0 hq1).prob (fun x => ¬ ∀ v,
      maskDegree G (selected x) v ≤ (2 * zeta + s / d) * (G.degree v : ℝ)) ≤
      (Fintype.card V : ℝ) * Real.exp (-s) := by
  calc
    _ = (sample q hq0 hq1).prob (fun x => ∃ v ∈ (Finset.univ : Finset V),
        (2 * zeta + s / d) * (G.degree v : ℝ) < maskDegree G (selected x) v) := by
      congr 1
      funext x
      simp only [not_forall, not_le, Finset.mem_univ, true_and]
    _ ≤ ∑ v, (sample q hq0 hq1).prob (fun x =>
        (2 * zeta + s / d) * (G.degree v : ℝ) < maskDegree G (selected x) v) :=
      prob_union_le _ Finset.univ _
    _ ≤ ∑ _v : V, Real.exp (-s) :=
      Finset.sum_le_sum (fun v _ => independent_row_tail G hd hs hdegree q hq0 hq1 hzeta hq v)
    _ = _ := by simp

/-- The full original-reference mask certificate is produced by the original law. -/
theorem independent_control_failure
    {d gamma zeta tau s : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (hzeta : 0 ≤ zeta) (hq : ∀ v, q v ≤ zeta) (htau : 0 < tau) (hs : 0 ≤ s) :
    (sample q hq0 hq1).prob (fun x =>
      ¬ MaskControl G (selected x) (2 * zeta + tau) (2 * zeta + s / d)) ≤
      (Fintype.card V : ℝ) * Psi (zeta * Fintype.card V) (2 / gamma + 4 / d) tau +
        (Fintype.card V : ℝ) * Real.exp (-s) := by
  have hi (x : V → Bool) :
      (¬ MaskControl G (selected x) (2 * zeta + tau) (2 * zeta + s / d)) →
      (¬ ∀ f, smoothedMask G (selected x) f ≤ (2 * zeta + tau) * energy G f) ∨
        (¬ ∀ v, maskDegree G (selected x) v ≤ (2 * zeta + s / d) * (G.degree v : ℝ)) := by
    intro h
    by_contra hn
    push Not at hn
    exact h ⟨hn.1, hn.2⟩
  exact (prob_mono _ hi).trans ((prob_or_le _ _ _).trans (add_le_add
    (independent_graph_mask_tail G hd hgamma hdegree hgap q hq0 hq1 hzeta hq htau)
    (independent_rows_tail G hd hs hdegree q hq0 hq1 hzeta hq)))

/-- Complete independent puncture law: full-mask data AND actual original-degree
and absolute-gap retention on the survivor subtype, on the SAME product sample. -/
theorem independent_puncture_failure
    (hconn : G.Connected) {d gamma zeta tau s : ℝ}
    (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (hzeta : 0 ≤ zeta) (hq : ∀ v, q v ≤ zeta) (htau : 0 < tau) (hs : 0 ≤ s)
    (hrho : 2 * zeta + s / d < 1)
    (hloss : 0 ≤ 1 - 2 * (2 * zeta + tau) - 4 * (2 * zeta + s / d)) :
    (sample q hq0 hq1).prob (fun x => ¬ (
      MaskControl G (selected x) (2 * zeta + tau) (2 * zeta + s / d) ∧
      Good G (selected x) ((1 - 2 * (2 * zeta + tau) - 4 * (2 * zeta + s / d)) * gamma)
        (1 - (2 * zeta + s / d)))) ≤
      (Fintype.card V : ℝ) * Psi (zeta * Fintype.card V) (2 / gamma + 4 / d) tau +
        (Fintype.card V : ℝ) * Real.exp (-s) := by
  apply (prob_mono _ (fun x hx => ?_)).trans
    (independent_control_failure G hd hgamma hdegree hgap q hq0 hq1 hzeta hq htau hs)
  intro hc
  apply hx
  refine ⟨hc, good_of_control G hconn (selected x) ?_ hgamma.le hgap (by positivity) hrho hloss hc⟩
  intro v
  have hv : (0 : ℝ) < G.degree v := lt_of_lt_of_le hd (hdegree v)
  exact_mod_cast hv

/-- Same physical theorem with the convenient audited conservative dimension/count gate. -/
theorem independent_puncture_failure_conservative
    (hconn : G.Connected) {d gamma zeta tau s : ℝ}
    (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1)
    (hzeta : 0 ≤ zeta) (hzeta1 : zeta ≤ 1) (hq : ∀ v, q v ≤ zeta)
    (htau : 0 < tau) (hs : 0 ≤ s) (hrho : 2 * zeta + s / d < 1)
    (hloss : 0 ≤ 1 - 2 * (2 * zeta + tau) - 4 * (2 * zeta + s / d)) :
    (sample q hq0 hq1).prob (fun x => ¬ (
      MaskControl G (selected x) (2 * zeta + tau) (2 * zeta + s / d) ∧
      Good G (selected x) ((1 - 2 * (2 * zeta + tau) - 4 * (2 * zeta + s / d)) * gamma)
        (1 - (2 * zeta + s / d)))) ≤
      (Fintype.card V : ℝ) * Psi (Fintype.card V) (2 / gamma + 4 / d) tau +
        (Fintype.card V : ℝ) * Real.exp (-s) := by
  apply (independent_puncture_failure G hconn hd hgamma hdegree hgap q hq0 hq1 hzeta hq htau hs hrho hloss).trans
  apply add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Psi_mono_A (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

end StarWindowPuncture
