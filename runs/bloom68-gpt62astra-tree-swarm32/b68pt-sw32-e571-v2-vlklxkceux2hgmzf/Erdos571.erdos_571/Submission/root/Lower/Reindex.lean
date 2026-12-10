import Submission.Lower.Pattern
namespace Erdos571.Lower

def Pattern.reindex {R A E : Type*} [Fintype R] [Fintype A] [Fintype E]
    (s d : E → R ⊕ A) (hs : ∀e, s e ≠ d e)
    (hi : ∀e f, (s e=s f ∧ d e=d f ∨ s e=d f ∧ d e=s f) → e=f)
    (hr : ∀e, ∃u : A, s e=.inr u ∨ d e=.inr u) {r a b : ℕ}
    (eR:R≃Fin r) (eA:A≃Fin a) (eE:E≃Fin b) : Pattern r a b where
  src i := Sum.map eR eA (s (eE.symm i))
  dst i := Sum.map eR eA (d (eE.symm i))
  loopless i := (Sum.map_injective.mpr ⟨eR.injective,eA.injective⟩).ne (hs _)
  simple i j h := by
    have hin : Function.Injective (Sum.map eR eA) := Sum.map_injective.mpr ⟨eR.injective,eA.injective⟩
    apply eE.symm.injective
    apply hi
    rcases h with ⟨h,h'⟩|⟨h,h'⟩
    · exact Or.inl ⟨hin h, hin h'⟩
    · exact Or.inr ⟨hin h, hin h'⟩
  interior i := by
    obtain ⟨u,h|h⟩ := hr (eE.symm i)
    · exact ⟨eA u,Or.inl (by simp [h])⟩
    · exact ⟨eA u,Or.inr (by simp [h])⟩
end Erdos571.Lower
