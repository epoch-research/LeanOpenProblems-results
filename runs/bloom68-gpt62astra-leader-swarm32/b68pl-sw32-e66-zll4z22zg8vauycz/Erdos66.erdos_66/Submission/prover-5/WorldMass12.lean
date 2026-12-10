import Submission.WorldFull10
import Submission.SparseBad26
import Submission.RollRateSchedule25
import Submission.RollSlack25

/-! # World-level nearby-epoch mean control

We realize the three requested precisions on one and the same world: full-raw
mean, sparse collision mass, and the period-to-cut ratio. All other hypotheses
of archimedean interpolation are consequences of the ordinary world layout. -/
namespace Erdos66.Roll
open Filter

/-- One joint scheduling predicate, independent of any chosen realization. -/
def Near12.control (y : ℕ → ℝ) : Test := fun d j x =>
  Norm10.stageGood (Near12.demand ∘ y) d j x ∧
  BadMean26.stageGood (Near12.demand ∘ y) d j x ∧
  Slack25.stageGood (Near12.demand ∘ y) d j x

theorem Near12.control_admissible (y : ℕ → ℝ) (hy : ∀ᶠ d in atTop, 0 < y d) :
    (Near12.control y).admissible := by
  have hy' : ∀ᶠ d in atTop, 0 < (Near12.demand ∘ y) d := hy.mono fun _ h => Near12.demand_pos h
  exact Test.admissible_and (Norm10.stageGood_admissible _ hy')
    (Test.admissible_and (BadMean26.stageGood_admissible hy') (Slack25.stageGood_admissible hy'))

namespace World9
variable {C : ℕ} {pmin : ℕ → ℕ}

theorem near_mass12 (w : World9 C pmin) (y : ℕ → ℝ) (hy : ∀ᶠ d in atTop, 0 < y d)
    (h : w.sat (Near12.control y)) : Near12.Stage w.M w.G.width y := by
  have hF : w.sat (Norm10.stageGood (Near12.demand ∘ y)) := w.sat_mono (fun _ _ _ h => h.1) h
  have hB : w.sat (BadMean26.stageGood (Near12.demand ∘ y)) := w.sat_mono (fun _ _ _ h => h.2.1) h
  have hS : w.sat (Slack25.stageGood (Near12.demand ∘ y)) := w.sat_mono (fun _ _ _ h => h.2.2) h
  have hk : ∀ i, w.M.k i ∣ w.M.U i := fun i =>
    (w.layout.label_dvd_L (u:=i) (t:=i) (by omega)).trans (w.M.L_dvd_U i)
  exact Near12.stage_of_close w.M w.rates.mono (w.G.tendsto_width.eventually hy)
    (.of_forall hk) w.rates.rate_key_eq
    (Slack25.eventual_macro_slack w.rates w.layout.eq_width hS) (Slack25.eventual_log_bound w.rates)
    (w.density_close hF) (w.sparse26 _ hB)

/-- Any requested positive width tolerance simultaneously bounds the unrestricted
weighted bias and expected bad mass, with good mass at most `4 log N_v`.
This is the form shared by the finite-test law and the deterministic cover. -/
theorem enforce_stage12 (y : ℕ → ℝ) (hy : ∀ᶠ d in atTop, 0 < y d) :
    Enforceable (World9.sat (C:=C) (pmin:=pmin)) (fun w => Near12.Stage w.M w.G.width y) :=
  ⟨_, Near12.control_admissible y hy, fun w h => w.near_mass12 y hy h⟩

end World9
end Erdos66.Roll
