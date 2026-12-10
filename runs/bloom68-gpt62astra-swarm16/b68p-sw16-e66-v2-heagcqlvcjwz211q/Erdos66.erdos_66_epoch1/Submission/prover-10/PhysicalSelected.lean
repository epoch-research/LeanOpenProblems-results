import Submission.GraphMultiplicity
import Submission.ScheduledSelected
import Submission.ScheduledLedger

/-! # Selected-sum bounds on the actual slot stream

Both the individual near edge cap and the total post-trimming loss are
consequences of the deterministic slot certificates.  No additional hypotheses
on either the graph or the activation probabilities are needed.
-/
namespace Erdos66.PhysicalSelected
open Erdos66.Stream Erdos66.Sliding Erdos66.ScheduledSlots
open Finset Filter Erdos66.ProductBernoulli AdditiveCombinatorics

variable {D : ℕ → ℝ} (s : Chain SlotCertificate.Good D)

/-- The sharper exponential-moment cap for near graph weights. -/
theorem small_cap : ∀ᶠ J : ℕ in atTop, ∀ n ∈ (C s).cell (J+1),
    ∀ e ∈ (C s).graphKeys s.stage (ScheduledSelected.near s J) n,
    1 + (C s).extra s.stage (ScheduledSelected.near s J) n e ≤
      (RankBudget.nearWeight (s.r J) : ℝ) := by
  filter_upwards [GraphMultiplicity.graph_cap_on_cell s] with J hcap n hn e he
  exact ((C s).one_add_extra s.stage (ScheduledSelected.near s J) n he).trans_le
    (hcap n hn (ScheduledSelected.near s J) e he)

/-- The upper-selection field of the finite witness for the actual scheduled graph. -/
theorem selected_hi : ∀ᶠ J : ℕ in atTop, ∀ (cut N : ℕ) (p : Key → ℝ) (hp : Legal p),
    let U := Ground.ground (C s) (cut+1) N
    ∀ x ⊆ U, x ∉ ScheduledSelected.residual s (mask s) (color s) p hp U cut J N (W (s.r J)) →
    ∀ n ∈ s.targetSlice J N,
    ∃ M ⊆ (C s).graphKeys s.stage (ScheduledSelected.near s J) n, (∀ e ∈ M, e ⊆ x) ∧
      (M : Set (Finset Key)).PairwiseDisjoint id ∧
      (sumRep ((C s).toSet x) n : ℝ) ≤
        2*(∑ e ∈ M, (1+(C s).extra s.stage (ScheduledSelected.near s J) n e)) +
          s.trimTolerance W Chain.loopCharge J * Real.log n := by
  filter_upwards [ScheduledSelected.selected_hi s (mask s) (color s) W (fun i _ ↦ loopable s i),
      GraphMultiplicity.graph_cap_on_cell s, eventually_gt_atTop 0] with J hhi hcap hJ
  intro cut N p hp U x hx hgood n hn
  have hnCell : n ∈ (C s).cell (J+1) := by
    rw [C, s.config_cell_succ, mem_Ico]
    exact s.target_bounds hJ.ne' (mem_filter.mp hn).2
  apply hhi cut N U p hp (fun _ hk ↦ Ground.stages_generated hk) x hx hgood n hn
  intro e he
  exact (((C s).one_add_extra s.stage (ScheduledSelected.near s J) n he).trans_le
    (hcap n hnCell (ScheduledSelected.near s J) e he)).trans
      (Nat.cast_le.mpr (ScheduledLedger.nearWeight_le_W (s.r J)))

end Erdos66.PhysicalSelected
