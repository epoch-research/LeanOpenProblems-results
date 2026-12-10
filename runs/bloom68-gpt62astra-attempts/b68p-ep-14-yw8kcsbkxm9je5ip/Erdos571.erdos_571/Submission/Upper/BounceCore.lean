import Submission.Upper.BounceCount
import Submission.Upper.BouncePacking

/-! # The two promises on the same retained family -/

namespace Erdos571.Local.Bounce
open Finset SimpleGraph Batch

variable {V : Type} {G : SimpleGraph V} {m S : ℕ}

/-- Every used prefix has many completions, and every used endpair has a
packing **in this very family**. Thus a prefix taken from a packing still
has the first promise. -/
structure Core (P : Finset (Segment G (m+1))) (S : ℕ) : Prop where
  prefixes : ∀ p ∈ P, S ≤ (binAt P initial (initial p)).card
  pairs : ∀ p ∈ P, Packed (fun q ↦ q ∈ P ∧ ends q = ends p) S

/-- Distinct completions of one ordered prefix have distinct last vertices. -/
theorem Core.completion {P : Finset (Segment G (m+1))} (C : Core P S)
    {p : Segment G (m+1)} (hp : p ∈ P) (T : Finset V) (room : T.card < S) :
    ∃ q ∈ P, initial q = initial p ∧ q.get (m+1) ∉ T := by
  classical
  by_contra! h
  let U := binAt P initial (initial p)
  have cnt : U.card ≤ T.card := by
    apply card_le_card_of_injOn (fun q ↦ q.get (m+1))
    · intro q hq
      exact h q (mem_filter.mp hq).1 (mem_filter.mp hq).2
    · intro q hq r hr eq
      exact eq_of_initial_last ((mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm) eq
  exact room.not_ge ((C.prefixes p hp).trans cnt)

end Erdos571.Local.Bounce
