import Submission.FrontGate26
import Submission.FiniteWindow25

/-! # Finite front input from a failure of AE numerical rigidity -/
noncomputable section
namespace Erdos101.FrontGate26
open MeasureTheory Filter Ordinary29 OrdinaryGate25 E101RigidityTarget1

/-- The `hnon` and `hwit` inputs with `Fail x := ¬ Complete O (raw O F.rows) x`. -/
theorem failure_inputs {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
    {P : ProbabilityMeasure Ω} (O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω))
    {k : ℕ} (F : BoundedFrame3.Frame O.layout (P : Measure Ω) k) (hn : ¬ AENumerical O) :
    (∃ᵐ x ∂(P : Measure Ω), ¬ Complete O (raw O F.rows) x) ∧
    (∀ᵐ x ∂(P : Measure Ω), ¬ Complete O (raw O F.rows) x → ∃ T : Finset ℕ,
      (T : Set ℕ) ⊆ O.layout.line x ∧ ∀ᶠ n : ℕ in atTop, FiniteWindow25.Cert O (raw O F.rows) n x T) :=
  ⟨often_not_complete O F hn, (ae_affineLift O F).mono fun _ hx => FiniteWindow25.witness O _ hx⟩

end Erdos101.FrontGate26
