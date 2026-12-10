import Submission.SplitComparison
import Submission.TrueOne773

/-! Closing the signed structured test once the *true* four-atom estimate is known.
The true single-side forbidden estimate is proved independently in `TrueOne773`. -/
namespace Erdos773.SplitComparison
open Filter SplitPhase
set_option exponentiation.threshold 2048

/-- The remaining single-side terms are negligible on the actual, not relaxed, rectangle. -/
theorem dropped_one_actual {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ k in atTop, DroppedOne (FlatScale.M k) (FlatScale.P k) a b w := by
  refine ⟨_, TrueOne.save_pos ha hb, ?_⟩
  filter_upwards [FlatScale.tendsto_M.eventually (TrueOne.dropped a b ha hb)] with k hk
  intro p hp c hd
  obtain ⟨hL,hR⟩ := FlatScale.P_bounds k p hp
  exact (hk hL hR c hd).le

/-- Uses only the actual four-term power-saving exclusion, never a sign assumption on a scalar model. -/
theorem finish {a b : ℝ} (ha : 0<a) (hb : 0<b) (room : 1000*(b+6*a) ≤ 1)
    (four : ∃ v : ℝ, 0 < v ∧ ∀ᶠ k in atTop, DroppedFour (FlatScale.M k) (FlatScale.P k) a b v) :
    Terminal.StructuredPositive ActualLaw.Q :=
  actual_of_dropped ha.le hb room four (dropped_one_actual ha hb)

theorem finish_default (four : ∃ v : ℝ, 0 < v ∧ ∀ᶠ k in atTop,
    DroppedFour (FlatScale.M k) (FlatScale.P k) (1/100000) (1/100000) v) :
    Terminal.StructuredPositive ActualLaw.Q :=
  finish (by norm_num) (by norm_num) (by norm_num) four

/-- A useful raw-API adapter with the coefficient failure written on the seven actual
input phases and a strict error bound in the true probability normalization. -/
theorem finish_pool {a b : ℝ} (ha : 0<a) (hb : 0<b) (room : 1000*(b+6*a) ≤ 1)
    (four : ∃ v : ℝ, 0 < v ∧ ∀ᶠ k in atTop, ∀ c d : Coeff,
      ¬ (SplitSelect.Ret (FlatScale.N k) a c ∧ SplitSelect.Ret (FlatScale.N k) a d ∧
         Weyl.Major (FlatScale.N k) 2 b (c.D-d.D)) →
      ‖SplitMask.poolMean (FlatScale.P k) (FlatScale.S k) (FlatScale.V k) (fun _ ↦ 1)
        (SplitMask.actualPhase c.C d.C (c.D-d.D) c.A c.E d.A d.E)‖ < (FlatScale.N k:ℝ)^(-v)) :
    Terminal.StructuredPositive ActualLaw.Q := by
  apply finish ha hb room
  obtain ⟨v,hv,h⟩ := four
  refine ⟨v,hv,?_⟩
  filter_upwards [h] with k hh c d hd
  rw [SplitPSD.poolPair_atoms]; exact (hh c d hd).le

end Erdos773.SplitComparison
