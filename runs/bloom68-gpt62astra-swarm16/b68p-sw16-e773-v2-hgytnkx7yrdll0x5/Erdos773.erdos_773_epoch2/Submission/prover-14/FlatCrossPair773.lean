import Submission.FlatCross773
import Submission.FrameForm

/-! # Genuine crossed pair caps for the canonical frame law

The raw off-diagonal bounds and original nonnegative weights feed the
`FrameForm` adapter directly. Only genuineness is used on the diagonal.
-/

namespace Erdos773.FlatCross

open FlatLaw

/-- Either crossed marginal of the genuine form has coefficient `capCoeff`,
with no additional factor from the mask or the positive-root indexing. -/
theorem pairCap {P : Finset ℕ} {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) {p q : Fin 4} (hpq : Crossed p q) :
    FrameForm.PairCap (M*L) (support P (2*M*(M*L)) L) (weight P (2*M*(M*L)) L)
      z p q (capCoeff P M L) := by
  have hne : p ≠ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  apply FrameForm.pairCap_of_offDiag (fun u _ => weight_nonneg _ _ _ u) hne
    (by unfold capCoeff; positivity)
  intro x y hxy
  exact raw_le hM hL hP hp hpq x.isLt y.isLt (fun he => hxy (Fin.ext (Nat.add_right_cancel he)))

/-- The two physical caps together, in the same order as the multiplicity bounds.
For `FrameForm.evenPair_marginal`, transpose the second cap using `FrameForm.pairCap_swap`. -/
theorem pairCaps {P : Finset ℕ} {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) :
    FrameForm.PairCap (M*L) (support P (2*M*(M*L)) L) (weight P (2*M*(M*L)) L)
        z 0 3 (capCoeff P M L) ∧
    FrameForm.PairCap (M*L) (support P (2*M*(M*L)) L) (weight P (2*M*(M*L)) L)
        z 2 1 (capCoeff P M L) :=
  ⟨pairCap hM hL hP hp (Or.inl ⟨rfl, rfl⟩), pairCap hM hL hP hp (Or.inr ⟨rfl, rfl⟩)⟩

end Erdos773.FlatCross
