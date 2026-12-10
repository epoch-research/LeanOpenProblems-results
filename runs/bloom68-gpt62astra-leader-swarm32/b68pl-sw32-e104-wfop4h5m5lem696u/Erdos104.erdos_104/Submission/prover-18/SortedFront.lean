import Submission.GaugeDiagram

/-! Fixed-order, full-diagram sparse test for the mixed-place oracle. -/
namespace Erdos104.GaugeLayer.Diagram
universe u v w t

/-- A second, ordinary realization of the same incidence pattern on the same labels. -/
structure Ordinary {L I E : Type*} [Field L] (D : Diagram L I E) where
  p : I → ℂ
  q : E → ℂ
  p_inj : Function.Injective p
  q_inj : Function.Injective q
  hit : ∀ e a, dist (p (D.site e a)) (q e) = 1

/-- Uniform sparsity on full diagrams already sorted, colored and supported on their
own finite label types. Neither curve-model geometry nor TC place machinery is needed. -/
def FiniteSortedQuota (K d T : ℕ) : Prop :=
  ∀ {L : Type u} {Γ : Type v} {I : Type w} {E : Type t} [Field L] [CharZero L] [IsAlgClosed L]
    [LinearOrderedCommGroupWithZero Γ] [Fintype I] [Fintype E]
    (v : Valuation L Γ) (_ : IsLocalRing.ResidueField v.valuationSubring ≃+* ℂ)
    (D : Diagram L I E), D.Ordinary → Function.Injective D.Z → Function.Injective D.W → D.PairCap K →
    (∃ f, ∀ e, D.ProperColor f e) → (∀ e, D.Sorted v e 0 1 2) →
    T ≤ Fintype.card I → d*(Fintype.card E) ≤ (Fintype.card I)^2

end Erdos104.GaugeLayer.Diagram
