import Submission.Rdx
import Submission.ABBAWhitney
import Submission.ABBAECC
import Submission.ABBAShellCount

namespace Erdos66.ABBA

/-- Fixed-length radix data of a residue, using its least nonnegative lift. -/
noncomputable def word (B L P : ℕ) [NeZero P] (hB : 2 ≤ B) (hp : P ≤ B^L) (z : ZMod P) : Fin L → Fin B :=
  (rdxEquiv B L hB).symm ⟨z.val, lt_of_lt_of_le (ZMod.val_lt z) hp⟩

@[simp] theorem eval_word {B L P : ℕ} [NeZero P] (hB : 2 ≤ B) (hp : P ≤ B ^ L) (z : ZMod P) : evalNat (word B L P hB hp z) = z.val :=
  evalNat_rdxEquiv_symm hB _

theorem word_injective {B L P : ℕ} [NeZero P] (hB : 2 ≤ B) (hp : P ≤ B ^ L) : Function.Injective (word B L P hB hp) := by
  intro x y e
  have h := congrArg evalNat e
  simpa using (ZMod.val_injective P (by simpa only [eval_word] using h))

/-- Squared Euclidean radius of the digit tuple. -/
def radius {B L : ℕ} (X : Fin L → Fin B) : ℝ := ∑ i, ((X i).val : ℝ) ^ 2

end Erdos66.ABBA
