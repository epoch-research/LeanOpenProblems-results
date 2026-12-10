import Submission.OrdinaryDust21

/-! Dust on the final ordinary lattice realization, including a singular ergodic
component or a further extension: reapply no-flat there rather than restricting a
vanishing-measure estimate between incomparable probability laws. -/
noncomputable section
namespace E101OrdinaryDust21
open Set Function Filter MeasureTheory Erdos101.Ordinary29 E101QuotChart24 E101Minimal24
open E101MaxFlat24 E101Kernel24 E101DustAdapter24
open scoped MatrixGroups E101Minimal24 Topology
variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)
variable {K : Type*} [Field K] [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]
  {r d : ℕ} (q : Ω → ℕ → Fin d → K)

def slabBad (ε R : ℝ) : Set Ω := by
  classical exact {x | ∃ W : Submodule K (Fin d → K), W ≠ ⊤ ∧ ε*R ≤
    (((O.layout.slab x R).filter (fun i => q x i ≠ 0 ∧ q x i ∈ W)).card : ℝ)}

end E101OrdinaryDust21
