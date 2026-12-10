import Submission.GridBounds
import Submission.RunCaps

/-! ## Both concrete residue-table estimates on the scheduled near window -/

namespace Erdos66.RunGrid

open Filter Finset RunBudgets WorldPeriod
open scoped Topology

variable {extra : ℕ → ℕ} (R : Scheduled extra)

/-- The normalized ordinary table error and the **full weight** of marked rows
are simultaneously controlled at all targets and for the entire eligible era pool. -/
theorem dyadic_bounds : ∀ᶠ b : ℕ in atTop, ∀ i k, ScheduleNear.Eligible R.G (2^b) i →
    ScheduleNear.Eligible R.G (2^b) k →
    let G := R.world
    (PortsBelow G i ∧ PortsBelow G k) ∧ ∀ n : ℕ,
    |(∑ u ∈ range (q G i k), full G i k n u) - (q G i k : ℝ)| ≤
      (2 * RunCaps.α R b) * q G i k ∧
    (∑ u ∈ range (q G i k), rare G i k n u) ≤
      (RunCaps.α R b / Real.exp (RunCaps.W R b)) * q G i k := by
  filter_upwards [RunCaps.dyadic_inputs R] with b hb i k hi hk
  obtain ⟨hc, hg, hδ, hγ⟩ := hb i k hi hk
  let et := fun j ↦ eps (R.G.e j)
  have herr : gridError R.world i k et ≤ RunCaps.α R b := hδ
  have hcharge : gridCharge R.world i k et * Real.exp (gridError R.world i k et) ≤
      RunCaps.α R b / Real.exp (RunCaps.W R b) := hγ
  refine ⟨portsBelow_of_span R.world i k hc, ?_⟩
  intro n
  obtain ⟨hl, hr⟩ := grid_bounds R.world i k n hc hg (herr.trans (RunCaps.α_le_one R b))
  exact ⟨hl.trans (by gcongr), hr.trans (by gcongr)⟩

end Erdos66.RunGrid
