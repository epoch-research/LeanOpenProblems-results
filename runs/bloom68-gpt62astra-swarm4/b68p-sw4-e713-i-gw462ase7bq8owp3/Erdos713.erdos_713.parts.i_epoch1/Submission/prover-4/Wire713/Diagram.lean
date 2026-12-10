import Submission.Wire713.Pattern

/-! A folded diagram of the seventeen core roles in a cluster quotient. -/

namespace Wire713
open SimpleGraph
open scoped Classical

abbrev Role := Fin 7 ⊕ Fin 10

structure Layout {I : Type*} (J : SimpleGraph I) where
  loc : Role → I
  inc : ∀ i j, flag i j → J.Adj (loc (.inl i)) (loc (.inr j))
  cap : ∀ z, (Finset.univ.filter (fun a ↦ loc a = z)).card ≤ 3

end Wire713
