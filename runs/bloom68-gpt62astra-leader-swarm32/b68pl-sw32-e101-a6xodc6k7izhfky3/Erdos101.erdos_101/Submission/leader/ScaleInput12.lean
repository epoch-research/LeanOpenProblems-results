import Submission.ExhaustBase21
import Submission.ScaleWindows12

/-! Concrete caller for the ordinal finite-window estimates. -/
namespace Erdos101.Seed.Ordinal.ScaleInputs
open Exhaust12
open scoped Classical

theorem core {E L : Type*} {A : E→Finset L} {O : ℝ→Finset E} {V : ℝ→Finset L} {a b C : ℝ} {m : ℕ}
    (h : ScaleInputs A O V a b C m) :
    ∃ W : DenseWindows A, ∀R,W.sites R⊆V R ∧ W.marks R = induced A (O R) (W.sites R) :=
  scale A O V h.a_pos h.b_pos h.C_pos h.size h.escape h.cap h.pair h.support

end Erdos101.Seed.Ordinal.ScaleInputs
