import Submission.FinalNearBounds
import Submission.Realize

/-! # From control of the actual remote pool to a set with limit one

The deterministic mean counts ordered pairs of integers, including equal-key pairs.
The partition and the separate loop bound allow the seam criterion to use exactly
this endpoint-product weight. No estimate of the remote pool is assumed except
in the form of its `Seam.RemoteControl` certificate. -/

noncomputable section
namespace Erdos66
open Filter Topology AdditiveCombinatorics

/-- Removing the remote pool from the live antidiagonal leaves the ordered near pool,
with its loops still present. This identity also holds before the first occupied shell. -/
theorem Pools.raw_sdiff_remote_eq_nearEdges (A : Geom.Layout) (n : ℕ) :
    Seam.raw A.live n \ Pools.remote A n = NearMean.nearEdges A n := by
  rw [← Pools.near_eq_raw_sdiff_remote]
  ext z
  simp only [Pools.mem_near, NearMean.mem_nearEdges, Pools.Adj, NearMean.Adj]

/-- Membership data needed by the two-orientation far certificate, on the actual pool. -/
theorem Pools.remote_spec (A : Geom.Layout) (n : ℕ) (z : Seam.RepPair) (hz : z ∈ Pools.remote A n) :
    z.1 + z.2 = n ∧ A.live z.1 ∧ A.live z.2 ∧
      (A.stage z.1 + 2 ≤ A.stage z.2 ∨ A.stage z.2 + 2 ≤ A.stage z.1) := by
  classical
  obtain ⟨hraw, hnot⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hn, hx, hy⟩ : z.1 + z.2 = n ∧ A.live z.1 ∧ A.live z.2 := by
    simpa only [Seam.raw, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] using hraw
  have hgap : ¬ Pools.Adj (A.stage z.1) (A.stage z.2) :=
    fun ha => hnot (Pools.mem_near.mpr ⟨hn, ha, hx, hy⟩)
  exact ⟨hn, hx, hy, by unfold Pools.Adj at hgap; omega⟩

namespace Assembly
namespace Design
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

/-- This is endpoint-product weight, not the expected number of selected loops. -/
theorem near_pairWeight_eq_independentNear (n : ℕ) :
    Seam.pairWeight (W.S.keyProb 32 W.lay) W.lay.key (Seam.raw W.lay.live n \ Pools.remote W.lay n) =
      NearMean.independentNear W.S 32 W.lay n := by
  simp only [Pools.raw_sdiff_remote_eq_nearEdges, NearMean.independentNear_eq_edges, Seam.pairWeight]

theorem tendsto_near_pairWeight (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k) :
    Tendsto (fun n : ℕ => Seam.pairWeight (W.S.keyProb 32 W.lay) W.lay.key
      (Seam.raw W.lay.live n \ Pools.remote W.lay n) / Real.log n) atTop (𝓝 1) := by
  simpa only [W.near_pairWeight_eq_independentNear, NearMean.independentNear_eq_edges] using
    W.tendsto_ordered_near (fun k => (pay_rawNeed_le_rareNeed k).trans (hE k))
      (fun k => (pay_rawNeed_le_rareNeed k).trans (hr k))

open Classical in
/-- Once the schedule pays the near costs, only the remote certificate is needed. -/
theorem exists_set_of_remote_control (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k)
    (hLoop : ∀ t K h R m : ℕ, (8 : ℝ)^m ≤ charge t K h R m)
    (hEnt : ∀ t K h R : ℕ, (K : ℝ) ≤ charge t K h R 0)
    (remote : Seam.RemoteControl W.lay.key (W.S.keyProb 32 W.lay) (Pools.remote W.lay)) :
    ∃ A : Set ℕ, Tendsto (fun n : ℕ => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 1) := by
  let C : Seam.Criterion W.lay.live W.lay.key (W.S.keyProb 32 W.lay)
      (Pools.good W.lay) (Pools.bad W.lay) (Pools.remote W.lay) :=
    { partition := .of_forall (Pools.partition W.lay)
      near := W.finalNearControl hE hr hLoop hEnt
      remote := remote
      loops_small := W.loops_small hLoop }
  exact C.exists_set_of_near_weight (W.tendsto_near_pairWeight hE hr)

end Design

/-- One positive precision function serves both `E` and `r`. -/
def exitPrecision (t : ℕ) : ℕ := max (pay rareNeed t) (t + 1)

/-- The table pays for loops at every width, for the hidden alphabet, and for the
far supplier's tier cost. Those three estimates need not use separate schedules. -/
def exitCharge (farCost : ℕ → ℕ) (t K _h _R m : ℕ) : ℝ :=
  max ((8 : ℝ)^m) (max (K : ℝ) (farCost t : ℝ))

open Classical in
/-- Instantiate `farCost` with the remote module's nat-valued budget. The supplier
receives its column-zero budget proof on the very design used by the near estimates. -/
theorem exists_set_of_far_supplier (farCost : ℕ → ℕ)
    (supply : ∀ W : Design exitPrecision exitPrecision (exitCharge farCost),
      (∀ t K h R : ℕ, (farCost t : ℝ) ≤ exitCharge farCost t K h R 0) →
      Seam.RemoteControl W.lay.key (W.S.keyProb 32 W.lay) (Pools.remote W.lay)) :
    ∃ A : Set ℕ, Tendsto (fun n : ℕ => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hrare (t : ℕ) : pay rareNeed t ≤ exitPrecision t := le_max_left ..
  obtain ⟨W⟩ := exists_design exitPrecision exitPrecision (fun t => (pay_pos rareNeed t).trans_le (hrare t))
    (exitCharge farCost)
  exact W.exists_set_of_remote_control hrare hrare (fun _ _ _ _ _ => le_max_left ..)
    (fun _ _ _ _ => (le_max_left ..).trans (le_max_right ..))
    (supply W (fun _ _ _ _ => (le_max_right ..).trans (le_max_right ..)))

end Assembly
end Erdos66
