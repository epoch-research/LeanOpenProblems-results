import Submission.ProductionRows9
import Submission.ProductionFar6
import Submission.RealizedSupply31
import Submission.LoopSchedule
import Submission.NearCoarse4
import Submission.ChosenCutBudget29
import Submission.FineStageClient12
import Submission.NearTests
import Submission.ChosenScaleLimits11

/-! # Realization of the production chart with its deterministic and probability bounds -/

namespace Erdos66.Endgame
open Erdos66.Roll Erdos66.WindowProduct Filter MeasureTheory Finset AdditiveCombinatorics
open scoped Topology

noncomputable section
variable (a : Production.System)
local notation "c" => (a.chart Production.reserve)
local notation "q" => (Activity.unitProb c Kernel.model)
local notation "Wmax" => (fun k : ℕ => (2 : ℝ) ^ (maxWidth (a.level k)+1))
local notation "Bpal" => (fun j : ℕ => Tile.keyPalette (a.tile j))

private theorem fine : NearStage.Fine c (NearRows.V c) (NearRows.matrix c) := by
  refine NearStage.Fine.of_tests c _ (FineAdapter12.cost_rate a Production.reserve mono_maxWidth Production.width_ok) ?_
  refine .of_forall fun k => ?_
  obtain ⟨s, _, hc, hs⟩ := FineAdapter12.tests_fixed_cost a Production.reserve k
  refine ⟨s, hc, ?_⟩
  intro n hn
  obtain ⟨m, hm, h⟩ := hs n hn
  exact ⟨m, hm, fun u _ v _ => congrFun (congrFun h u) v⟩

private noncomputable def coarse : NearStage.Coarse c q (NearRows.V c) (NearRows.matrix c)
    Wmax (NearGate.Ctx c) := by
  apply NearCoarse.of_counts4096 c q Bpal Wmax a.w ((c).covers_keyPalette a.tile (fun _ => rfl))
    (a.scalarScales Production.reserve (Production.root_paid a.K)).limits.2.1
    (a.coarse_counts4096_29 mono_maxWidth Production.width_ok) _
    (fun A _ => a.sparse_tilt_vanish Production.reserve (Production.root_paid a.K) (ρ:=229)
      (by norm_num) (.of_forall fun _ => ⟨(Real.exp_pos _).le,le_rfl⟩) A)
  filter_upwards [a.eventually_activity_near_cap (C:=Production.reserve) (by decide)] with k hk u hu
  apply (hk u hu).trans_eq
  congr 1; norm_num [Production.reserve]; ring

theorem exists_limit : ∃ A : Set ℕ, Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 (1/4 : ℝ)) := by
  obtain ⟨a⟩ := Production.exists_system hasFixedRawSupply
  exact NearStage.realized (a.chart Production.reserve) (Activity.unitProb _ Kernel.model) _ (a.center16 Production.reserve)
    (coarse a) (fine a) (HeavyKeys.production_rows a) (fun n => HeavyKeys.baseline_eq_fakeMean _ _ n)
    (fun θ hθ => (a.loops_uniform_o_of_common_charge Production.reserve Production.width_ok
      (Production.structural_paid a.K) θ hθ).mono (fun _ hk n _ => hk n))
    (a.deterministic_means (C := Production.reserve) (by decide)).1 (Production.farSummable6 a)

end
end Erdos66.Endgame
