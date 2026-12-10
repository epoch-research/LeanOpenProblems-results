import Submission.NearTests
import Submission.LoopSchedule
import Submission.FineStageClient12
import Submission.ProductionNearCoarse3
import Submission.ChosenMeans16
import Submission.RealizedSupply31
import Submission.NearPhysical13
import Submission.ProductionFar6

/-! # Realization of the logarithmic ordered representation profile

Choose the single funded mixed-radix chart supplied by the finite tiles. Its
periodic weighted baseline tends to `(1/4) log n`; the near and far deviations
have summable stage probabilities for the same independent activation law.
-/
namespace Erdos66.Construction

open Erdos66.Roll Filter MeasureTheory AdditiveCombinatorics
open scoped Topology

/-- The four nearby stage pairs have a subexponential family of test rows. -/
private theorem fine (a : Production.System) :
    NearStage.Fine (a.chart Production.reserve) (NearRows.V (a.chart Production.reserve))
      (NearRows.matrix (a.chart Production.reserve)) := by
  let c := a.chart Production.reserve
  apply NearStage.Fine.of_tests c (fun k => NearRows.cost c k (fun j => (a.tile j).descriptorCost))
    (FineAdapter12.cost_rate a Production.reserve WindowProduct.mono_maxWidth Production.width_ok)
  apply Filter.Eventually.of_forall
  intro k
  obtain ⟨T, _, hT, hs⟩ := FineAdapter12.tests_fixed_cost a Production.reserve k
  refine ⟨T, hT, ?_⟩
  intro n hn
  obtain ⟨m, hm, he⟩ := hs n hn
  exact ⟨m, hm, fun u _ v _ => congrFun (congrFun he u) v⟩

/-- A single subset realizing the positive limiting constant. -/
theorem logarithmic_basis : ∃ A : Set ℕ,
    Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 (1 / 4 : ℝ)) := by
  obtain ⟨a⟩ := Production.exists_system hasFixedRawSupply
  let c := a.chart Production.reserve
  let q := Activity.unitProb c Kernel.model
  let z := a.center16 Production.reserve
  apply NearStage.realized c q (fun k => (2 : ℝ) ^ (WindowProduct.maxWidth (a.level k) + 1)) z
    (Production.nearCoarse3 a) (fine a) (NearMean13.stage_rows a)
  · intro n
    exact HeavyKeys.baseline_eq_fakeMean c (fun u => (q u : ℝ)) n
  · intro θ hθ
    exact (a.loops_uniform_o_of_common_charge Production.reserve Production.width_ok
      (Production.structural_paid a.K) θ hθ).mono (fun _ hk n _ => hk n)
  · exact (a.deterministic_means (C := Production.reserve) (by decide)).1
  · exact Production.farSummable6 a

end Erdos66.Construction
