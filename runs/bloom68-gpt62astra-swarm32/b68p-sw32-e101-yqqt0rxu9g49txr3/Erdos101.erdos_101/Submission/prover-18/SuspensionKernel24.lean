import Submission.Suspension24
import Submission.QuotientKernel24

/-! The full real suspension of a countable lattice presentation sees the
same stationary obstruction to proper quotient flats as the lattice data. -/
noncomputable section
namespace E101SuspKernel24
open Function Set MeasureTheory E101Kernel24 E101Minimal24 E101QuotChart24 E101Susp24
open scoped E101Minimal24 MatrixGroups
variable {X K ι : Type*} [MeasurableSpace X] [Field K] [Countable K] [Fintype ι] [DecidableEq ι]
    {T : Site → X → X} {M : Site → X → PGL(ι,K)} {μ : Measure X} [IsProbabilityMeasure μ] {d : ℕ}

theorem suspend_noFlat (h : NoFlat T M μ d) (hT : ∀ n, Measurable (T n)) (hM : ∀ n, Measurable (M n)) :
    NoFlat (E101Susp24.step T) (lifted M) (phase.prod μ) d := by
  intro ν hν hm hS
  let Y := (((Phase × X) × Flat K ι d) × Submodule K (Fin d → K))
  let loc (y : Y) := (y.1.1.2,y.1.2)
  let S (n : Site) := testStep (E101Susp24.step T) (lifted M) d (emb n)
  have hloc : Measurable loc := ((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)
  refine extension_flat (S := S) (loc := loc) (F := fun y : Y => y.2) h hT hM (fun n => hS _) hloc ?_ ?_ measurable_snd ?_
  · change ν.map (Prod.snd ∘ (fun y : Y => y.1.1)) = μ
    rw [← Measure.map_map (f := (fun y : Y => y.1.1)) measurable_snd (measurable_fst.comp measurable_fst),hm]
    exact measurePreserving_snd.map_eq
  · intro n; apply Filter.EventuallyEq.of_eq; funext y
    simp [S, loc, testStep, qStep]
  · intro n; apply ae_of_all; intro y
    simp [S, loc, testStep, quotientChange]

#print axioms suspend_noFlat
end E101SuspKernel24
