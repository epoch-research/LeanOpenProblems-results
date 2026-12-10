import Submission.CKPath

/-! # Clean long-path families for the anchored-subdivision reduction -/

open Finset SimpleGraph

namespace Erdos571.CK

/-- There are many injective paths of length `l+3`, but the number of their distinct
contiguous windows with given endpoints is uniformly bounded up to length `l+1`. -/
def Ready {V : Type*} [Fintype V] (G : SimpleGraph V) (l d L : ℕ) : Prop :=
  ∃ P : Finset (Word V (l+3)), P ⊆ seqPaths G (l+3) ∧
    Fintype.card V * d^(l+3) ≤ 2^(l+4) * #P ∧
    ∀ j : ℕ, 0 < j → j ≤ l+1 → ∀ x y : V, #(between (windows P j) x y) ≤ L

end Erdos571.CK
