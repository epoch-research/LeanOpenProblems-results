import Submission.SortedBridge
import Submission.DiagramRestrict

/-! A fixed-radius oracle need only understand entire proper diagrams on their own site
and mark types. Passing to true subfamilies costs nine in precision. -/

namespace Erdos104.SortedBridge
open GaugeLayer Finset
universe u v w t

/-- The same full-diagram signature as `FiniteSortedQuota`, with a median radius fixed
everywhere in the diagram. -/
def LockedQuota (K s N : ℕ) : Prop :=
  ∀ {L : Type u} {Γ : Type v} {I : Type w} {E : Type t} [Field L] [CharZero L] [IsAlgClosed L]
    [LinearOrderedCommGroupWithZero Γ] [Fintype I] [Fintype E]
    (v : Valuation L Γ) (_ : IsLocalRing.ResidueField v.valuationSubring ≃+* ℂ)
    (D : Diagram L I E), D.Ordinary → Function.Injective D.Z → Function.Injective D.W → D.PairCap K →
    (∃ f, ∀ e, D.ProperColor f e) → (∀ e, D.Sorted v e 0 1 2) → (∃ r, ∀ e, v (D.u e 1)=r) →
    N ≤ Fintype.card I → s*Fintype.card E ≤ (Fintype.card I)^2

/-- Actual used roster × actual marks, retaining all split coordinates and ordinary
physical points. No fixed-radius estimate on partially occupied label types is needed. -/
theorem fixed_of_locked {K s N : ℕ} (h : LockedQuota.{u,v,w,t} K (9*s) N) : FixedQuota.{u,v,w,t} K s N := by
  classical
  intro L Γ I E _ _ _ _ _ _ v res D O Zin Win cap f sort
  apply fixed_of_used D v s N
  intro M hM hR
  let S := used D M
  let supp (e : E) (he : e ∈ M) (a : Fin 3) : D.site e a ∈ S := role_mem D he a
  let D' := D.restrictTo S M supp (Equiv.refl _)
  obtain ⟨f,hf⟩ := f
  obtain ⟨r,hr⟩ := hR
  have hc := h v res D' (Diagram.Ordinary.restrictTo D S M supp _ O)
    (Zin.comp Subtype.val_injective) (Win.comp Subtype.val_injective) (D.restrict_cap S M supp _ cap)
    ⟨_,D.restrict_color S M supp _ f fun e _ => hf e⟩ (fun e => sort e.val) ⟨r,fun e => hr e.val e.prop⟩
    (by simpa only [Fintype.card_coe] using hM)
  simpa only [Fintype.card_coe] using hc

end Erdos104.SortedBridge
