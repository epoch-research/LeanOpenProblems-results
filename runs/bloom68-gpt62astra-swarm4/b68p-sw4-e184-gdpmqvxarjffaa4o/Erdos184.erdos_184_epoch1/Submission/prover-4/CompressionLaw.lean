import Submission.ReadyDefs

/-! # Interface for compressing a prepared core -/

namespace EG184

universe u

/-- Replace the prepared core by one vertex per color, paying at most `B * k` pieces. -/
def CompressionLaw (B K0 Nmin : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (P : SimpleGraph V) (K : Finset V) (k t q : ℕ) (col : V → Fin q),
    100 ≤ t → Nmin + (100 * t)^K0 ≤ k → Fintype.card V ≤ t * k →
    ReadyCore P K k t q col →
      ∃ J : SimpleGraph (↥(Kᶜ : Finset V) ⊕ Fin q), cost P ≤ cost J + B * k

end EG184
