import Submission.PinPattern

open Finset SimpleGraph Function
namespace Erdos571.TwoPin
variable {V : Type*}

abbrev rLeft (s : ℕ) : Fin (s+4) := ⟨1, by omega⟩
abbrev rRight (s : ℕ) : Fin (s+4) := ⟨s+2, by omega⟩
abbrev rMid {s : ℕ} (i : Fin s) : Fin (s+4) := ⟨i.val+2, by have := i.isLt; omega⟩

/-- A nonempty family of routed paths, with common poles and disjoint internal labels. -/
structure Routes (G : SimpleGraph V) (s : ℕ) where
  P : Finset (Fin (s+4) → V)
  nonempty : P.Nonempty
  poleL : V
  poleR : V
  color : V → Fin (s+4)
  hcolor : ∀ p ∈ P, ∀ i, color (p i) = i
  hstart : ∀ p ∈ P, p 0 = poleL
  hfinish : ∀ p ∈ P, p (Fin.last (s+3)) = poleR
  hadj : ∀ p ∈ P, ∀ i : Fin (s+3), G.Adj (p i.castSucc) (p i.succ)
  hends : ∀ p ∈ P, ∀ q ∈ P, p (rLeft s) = q (rLeft s) → p (rRight s) = q (rRight s) → p = q
  hmid : ∀ p ∈ P, ∀ q ∈ P, ∀ i : Fin s, p (rMid i) = q (rMid i) → p = q

end Erdos571.TwoPin
