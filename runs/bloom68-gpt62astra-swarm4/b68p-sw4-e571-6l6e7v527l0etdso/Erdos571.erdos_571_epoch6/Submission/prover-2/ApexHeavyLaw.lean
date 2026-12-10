import Submission.ApexPaths

/-! # Interface to the heavy-path exclusion -/

open SimpleGraph Fintype Finset

namespace Erdos571.ApexPaths

/-- Uniform quantitative assertion of the heavy-path argument. A forbidden graph
rules out many heavy paths for all sufficiently large degree scales `d`. -/
def HeavyLaw {W : Type} (H : SimpleGraph W) (j K : ℕ) : Prop :=
  ∀ h (hh : 2 ≤ h), h ≤ j → ∀ C F : ℕ, ∃ R D₀ : ℕ,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    D₀ ≤ d → (∀ v, G.degree v ≤ K*d) → H.Free G →
    ∀ P : Finset (Seq V h), (∀ p ∈ P, MapPath G h p) →
    (∀ p ∈ P, Rich G h R (p 0) (p (Fin.last h))) →
    (∀ x v y, tripleCount P (by omega) x v y ≤ F) → C*P.card ≤ card V * d ^ h

end Erdos571.ApexPaths
