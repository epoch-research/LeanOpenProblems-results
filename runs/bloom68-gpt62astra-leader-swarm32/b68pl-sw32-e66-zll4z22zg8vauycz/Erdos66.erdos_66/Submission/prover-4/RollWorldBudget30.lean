import Submission.RollGridCaps30
import Submission.RollWorld9

/-! # Uniform field and tag costs in a complete rolling world -/
namespace Erdos66.Roll.World9
open Filter Finset Budget30

variable {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin)

theorem budgetEnvelope30 : Envelope w.M w.G.width w.G.round C := by
  refine ⟨w.G.width_mono, fun t => ?_, ?_⟩
  · rw [w.layout.left_eq]; rfl
  · intro t c hl hu
    have hf := (w.G.round_mono hu).trans (w.G.round_succ t)
    have hr := w.G.local_round (t:=t) (s:=c) (by
      change t ≤ c + (6*w.G.width t+10)
      omega)
    rw [w.layout.k_eq, w.layout.b_eq]
    refine ⟨Nat.pow_le_pow_right (by decide : 0<2) hf, ?_, ?_⟩
    · exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : w.G.round c+1 ≤ w.G.round t+2)
    · exact depth_to_factor (palette_pos w.M c) (H':=w.G.hueDepth c)
        (widthDepth_le (by omega : w.G.round t-2 ≤ w.G.round c)) (w.fact c).palette_le

theorem tag_budget_grid30 (h : w.sat (stageGood C)) :
    ∀ᶠ t : ℕ in atTop, Real.log (∏ c ∈ w.M.wall t, w.M.b c^2 * w.M.palette c : ℕ) ≤
      Real.log (w.M.N t)/(200*((w.G.width t:ℝ)+2)^10) :=
  w.budgetEnvelope30.tags h

theorem tag_budget30 (h : w.sat (stageGood C)) :
    ∀ᶠ t : ℕ in atTop, Real.log (∏ c ∈ w.M.wall t, w.M.b c^2 * w.M.palette c : ℕ) ≤
      Real.log (w.M.N t)/(200*((Schedule20.width w.M t:ℝ)+2)^10) := by
  filter_upwards [w.tag_budget_grid30 h, w.layout.eq_width] with t ht he
  simpa only [he] using ht

theorem tag_remote30 (h : w.sat (stageGood C)) :
    ∀ᶠ v : ℕ in atTop, ∀ r : ℕ, v - 2*w.G.width v - 1 ≤ r → r ≤ v →
      Real.log (tagCap w.M (w.M.wall r)) ≤ Real.log (w.M.N v)/depthPenalty (w.G.width v) :=
  w.budgetEnvelope30.tag_remote h

theorem micro_budget30 (h : w.sat (stageGood C)) :
    ∀ᶠ v : ℕ in atTop, ∀ r s : ℕ, v-1 ≤ min r s → max r s ≤ v →
      ∀ D ⊆ w.M.wall r ∪ w.M.wall s,
      Real.log (∏ c ∈ D, profileFactor w.M c (max (w.M.k r) (w.M.k s)) : ℕ) ≤
        Real.log (w.M.N v)/depthPenalty (w.G.width v) :=
  w.budgetEnvelope30.micro h

end Erdos66.Roll.World9
