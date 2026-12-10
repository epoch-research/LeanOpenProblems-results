import Submission.E713.PrismCountDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Erdos713Partial.Prism
open Matrix
noncomputable def SymArcs.mat {X E : Type} (g : SymArcs X E) : Matrix X X ℝ :=
  fun x y ↦ (num fun e ↦ g.src e = x ∧ g.dst e = y : ℕ)

def TraceFail : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    (g : SymArcs X E) {b D : ℕ} (c : Conflicts g b), (∀ x, num (fun e ↦ g.src e = x) ≤ D) →
    (¬∃ f : Cycles g, Clean c f) → (g.mat^64).trace ≤ C * b * D * (g.mat^62).trace
end Erdos713Partial.Prism
