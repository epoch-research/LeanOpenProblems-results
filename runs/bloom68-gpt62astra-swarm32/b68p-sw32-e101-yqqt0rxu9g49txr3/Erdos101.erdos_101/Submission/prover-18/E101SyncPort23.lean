import Submission.Term32.OrdinaryTerminal

/-! Ordinary full-column data prior to quotient selection. No quotient columns, pack,
stationary flat, tensor relation or synchronized frame are assumed by this record. -/
noncomputable section
namespace Erdos101.SyncTerminal
open MeasureTheory Set Erdos101.Ordinary29 Erdos101.OrdinaryTerminal Erdos101.GainObstruction
open scoped MatrixGroups
variable {K ι X : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- On the original physical observer state, `carries` allows independent units per raw column
but uses one *full-space* lift of the projective move on that sample. No strict GL selection. -/
structure FullData (D : OrdinaryModel lattice μ) (M : Site → X → PGL(ι,K)) (q : X → ℕ → ι → K)
    (capBound : ℕ) : Prop where
  measurable_fiber : ∀ i v, MeasurableSet {x | q x i = v}
  carries : ∀ g : Site, ∀ᵐ x ∂μ, ∃ A : GL ι K, Matrix.ProjGenLinGroup.mk A = M g x ∧
    ∀ i ∈ D.layout.line x, ∃ s : Kˣ, q (g +ᵥ x) (D.lineMove.perm g x i) = (s:K) • (A • q x i)
  participates : ∀ᵐ x ∂μ, ∀ i ∈ D.layout.line x, ∃ e ∈ D.layout.event x, ∃ j, D.layout.edge x e j = i
  rows : ∀ᵐ x ∂μ, Rows (K := K) D (q x) x
  distinct : ∀ᵐ x ∂μ, InjOn (fun i => Submodule.span K {q x i}) (D.layout.line x)
  spans : ∀ᵐ x ∂μ, Submodule.span K (q x '' D.layout.line x) = ⊤
  cap : ∀ᵐ x ∂μ, ∀ I : Finset ℕ, ↑I ⊆ D.layout.line x → ProjectiveCap K capBound I (q x)

end Erdos101.SyncTerminal
