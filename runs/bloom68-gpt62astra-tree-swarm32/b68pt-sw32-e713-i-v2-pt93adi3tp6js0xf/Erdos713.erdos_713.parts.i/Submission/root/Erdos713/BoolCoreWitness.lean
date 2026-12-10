import Submission.Erdos713.CoreData

/-! Carry a jointly injective failed intercalate from a K-core to its ambient graph. -/
namespace Erdos713.BoolNet

variable {X : Type*} {Q : SimpleGraph X}

theorem hasStrongFailure_induce_iff {W : Set X} :
    HasStrongFailure (Q.induce W) ↔
      ∃ p : FPoint → X, ∃ l : FLine → X, Function.Injective (Sum.elim p l) ∧
        (∀ i j, Inc i j → Q.Adj (p i) (l j)) ∧ ∀ z, Sum.elim p l z ∈ W := by
  constructor
  · rintro ⟨p,l,hinj,hadj⟩
    refine ⟨Subtype.val ∘ p, Subtype.val ∘ l, ?_, hadj, ?_⟩
    · intro a b hab
      apply hinj
      apply Subtype.ext
      cases a <;> cases b <;> exact hab
    · intro z; cases z with
      | inl i => exact (p i).property
      | inr j => exact (l j).property
  · rintro ⟨p,l,hinj,hadj,hmem⟩
    refine ⟨fun i => ⟨p i, hmem (.inl i)⟩, fun j => ⟨l j, hmem (.inr j)⟩, ?_, hadj⟩
    intro a b hab
    apply hinj
    cases a <;> cases b <;> exact congrArg Subtype.val hab

theorem hasStrongFailure_mono_induce {W : Set X} (h : HasStrongFailure (Q.induce W)) :
    HasStrongFailure Q := by
  obtain ⟨p,l,hinj,hadj,_⟩ := hasStrongFailure_induce_iff.mp h
  exact ⟨p,l,hinj,hadj⟩

theorem CoreCert.strongWitness [Fintype X] {W : Finset X} {K : ℕ} (h : CoreCert Q K W)
    (hf : HasStrongFailure (Q.induce (W : Set X))) :
    ∃ p : FPoint → X, ∃ l : FLine → X, Function.Injective (Sum.elim p l) ∧
      (∀ i j, Inc i j → Q.Adj (p i) (l j)) ∧
      ∀ z, Sum.elim p l z ∈ W ∧ K ≤ setDg Q W (Sum.elim p l z) := by
  obtain ⟨p,l,hinj,hadj,hmem⟩ := hasStrongFailure_induce_iff.mp hf
  exact ⟨p,l,hinj,hadj,fun z => ⟨hmem z, h.keep _ (hmem z)⟩⟩

end Erdos713.BoolNet
