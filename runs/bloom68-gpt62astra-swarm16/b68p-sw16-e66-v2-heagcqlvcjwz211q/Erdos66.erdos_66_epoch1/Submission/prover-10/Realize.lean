import Submission.ActualSlots
import Submission.PhysicalGraphStats
import Submission.PhysicalNet
import Submission.PhysicalSelected
import Submission.PhysicalRisk
import Submission.StreamPointWitness

/-! # Realization of the physical stream as a set of naturals

For each finite horizon, use the same selector probabilities on a finite
ground of keys. The deterministic calibration, residual matching and net
bounds all hold beyond a common epoch threshold, independent of that
horizon. The finite-prefix realization theorem then supplies one set. -/

namespace Erdos66
open Finset Filter Real AdditiveCombinatorics Erdos66.Sliding Erdos66.Stream Erdos66.ScheduledSlots
open ProductBernoulli Stream.Profiles
open scoped Topology
noncomputable section

set_option maxHeartbeats 3000000 in
/-- The normalized ordered representation count can be made to converge to one. -/
theorem realize_one : ∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ) / log n) atTop (𝓝 1) := by
  classical
  let s := ScheduledSlots.init ActualSlots.goodWindow
  obtain ⟨cut,hp,hmodel⟩ := (PhysicalRisk.eventually_model s).exists
  let p := PhysicalRisk.weight s cut
  let ground := fun N => Ground.ground (C s) (cut+1) N
  let m := fun J => s.L J/4
  let B := ScheduleEntropy.budget s RankBudget.eps
  let ρ := fun J : ℕ => exp (-(J:ℝ))
  let t := s.trimTolerance ScheduledSlots.W Chain.loopCharge
  obtain ⟨δ,_,hδ,hmeans⟩ := NearGraphStats.Achieves.for_slices s (mask s) (color s)
    (PhysicalGraphStats.eventually_stats s cut hp)
  let τ := fun J => max (δ J) (t J)
  have ht : Tendsto t atTop (𝓝 0) := ScheduledLedger.trimTolerance_tendsto s
  have hτ : Tendsto τ atTop (𝓝 0) := by simpa only [max_self] using hδ.max ht
  have hval : (C s).ValidIndex s.stage := fun _ _ hx ↦ ((s.mem_cell (mask s) (color s)).mp hx.1).2
  have hcert : ∀ᶠ J : ℕ in atTop, ∀ N : ℕ, Nonempty (Certificate.Witness.{0,0}
      (ground N) p (C s).toSet (s.targetSlice J N) (τ J) (B J) (m J) (ρ J)) := by
    filter_upwards [hmodel, hmeans, PhysicalNet.eventually_slice s, PhysicalSelected.selected_hi s,
      GraphMultiplicity.graph_cap_on_cell s, eventually_ge_atTop (cut+2049)] with J hM hMe hNet hSel hCap hJ N
    obtain ⟨g,hcard⟩ := hNet N
    let H := PhysicalProfileLaw.law s
    let R := ScheduledNet.Near s J
    let Ts := s.targetSlice J N
    let data := code H (ScheduledNet.TStage s J)
    let E := edgesFor H s.stage R (I:=ScheduledNet.TStage s J) Ts
    let extra := extraFor H s.stage R (I:=ScheduledNet.TStage s J) Ts
    let res := PhysicalRisk.bad s hp (ground N) J N
    have hbds (n : ℕ) (hn : n ∈ Ts) : s.Q J ≤ n ∧ n < s.Q (J+1) :=
      s.target_bounds (by omega : J≠0) (mem_filter.mp hn).2
    have hcell (n : ℕ) (hn : n ∈ Ts) : n ∈ (C s).cell (J+1) := by
      rw [C,s.config_cell_succ,mem_Ico]; exact hbds n hn
    exact PointWitness.of_profiles_le (C s) s.stage R (ground N) p Ts (τ J) (B J) (m J) (ρ J)
      (RankBudget.nearWeight (s.r J)) data E extra res (δ := δ J) (t := t J) (le_max_left ..) (le_max_right ..) hp
      (fun n hn ↦ (hMe N n hn).2.2) (fun n hn ↦ (hMe N n hn).2.1) (hSel cut N p hp)
      (fun _ _ ↦ ScheduledNet.near_swap s) hval hcard (fun n hn ↦ (g.decode n hn).1)
      (fun n hn ↦ (g.decode n hn).2.2)
      (fun _ hn _ he ↦ CutRows.graph_supported s hJ (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hn).1)) he)
      (fun n hn k _ ↦ hM.1 n (mem_filter.mp hn).2 k)
      (fun n hn ↦ hCap n (hcell n hn) R) (fun n hn ↦ (hMe N n hn).1)
      (fun n hn ↦ log_pos (by exact_mod_cast (s.posQ J).trans_le (hbds n hn).1)) (hM.2 N (ground N))
  obtain ⟨J₀,hJ₀⟩ := hcert.exists_forall_of_atTop
  have hs : Summable ρ := by
    simpa only [ρ, ← exp_nat_mul, mul_neg_one] using summable_geometric_of_lt_one
      (exp_nonneg (-1)) (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))
  exact Certificate.realize (V:=Key) s.epoch s.epoch_tendsto τ B m ρ hτ
    (.of_forall fun J ↦ (ScheduleEntropy.budget_pos s _ J).le)
    (.of_forall fun J ↦ div_pos (s.Lpos J) (by norm_num)) (PhysicalNet.entropy_limit s)
    (fun J ↦ exp_nonneg _) hs J₀
    (fun N ↦ ⟨ground N,p,(C s).toSet,hp, fun J hJ ↦ hJ₀ J hJ N⟩)

end
end Erdos66
