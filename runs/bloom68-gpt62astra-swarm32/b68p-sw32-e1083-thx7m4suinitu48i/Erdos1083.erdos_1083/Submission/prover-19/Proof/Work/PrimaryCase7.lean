import Submission.Proof.PolarScreen24

/-! # Order cases for exceptional split-screen queries

The positive-order assumption excludes `(e, f) = (0, 0)`, where mode reversal
would not swap the two orders. The screen-domain bound `2 ≤ s` is retained
in the API; unpacking `Exceptional` needs no subtraction cancellation.
-/
namespace Erdos1083.PrimaryCase7
open Polar24.SplitScreen

/-- An exceptional blue query of red trace dimension `t`; the secondary case
requires a bare red order and imposes no condition on the marker `bit`. -/
theorem classify {e f s h j bit t : ℕ} (hp : 0 < e + f) (_hs : 2 ≤ s)
    (hx : Exceptional (mode e f) s h j bit t) :
    (0 < f ∧ h = s ∧ bit = 0 ∧ t = s - 1) ∨
    (e = 0 ∧ 0 < f ∧ h = s - 1 ∧ j = s ∧ t = s - 2) := by
  cases e with
  | zero =>
    have hf : 0 < f := by simpa only [Nat.zero_add] using hp
    rcases hx with ⟨hh, ht, hb⟩ | ⟨hj, hh, ht⟩
    · exact Or.inl ⟨hf, hh, hb, ht⟩
    · exact Or.inr ⟨rfl, hf, hh, hj, ht⟩
  | succ e =>
    cases f with
    | zero => exact False.elim hx
    | succ f => exact Or.inl ⟨Nat.succ_pos _, hx.1, hx.2.2, hx.2.1⟩

/-- Row orientation: `h` is now the blue support dimension, `j` the red,
and `bit` the red marker. -/
theorem classify_rev {e f s h j bit t : ℕ} (hp : 0 < e + f) (hs : 2 ≤ s)
    (hx : Exceptional (mode e f).rev s h j bit t) :
    (0 < e ∧ h = s ∧ bit = 0 ∧ t = s - 1) ∨
    (f = 0 ∧ 0 < e ∧ h = s - 1 ∧ j = s ∧ t = s - 2) := by
  have hm : (mode e f).rev = mode f e := by
    cases e <;> cases f <;> first | rfl | exact (Nat.lt_irrefl 0 hp).elim
  exact classify (e := f) (f := e) (Nat.add_comm e f ▸ hp) hs (hm ▸ hx)

end Erdos1083.PrimaryCase7
