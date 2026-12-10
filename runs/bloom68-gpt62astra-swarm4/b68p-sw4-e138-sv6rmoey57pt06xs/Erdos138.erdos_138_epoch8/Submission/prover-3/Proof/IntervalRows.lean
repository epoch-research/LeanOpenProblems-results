import FormalConjecturesUtil

/-! # Nondegenerate arithmetic progressions on the closed interval -/

namespace Erdos138.FiberTransfer

open Finset

/-- A nondegenerate ordinary `k`-term row in the actual closed interval `[1,N]`. -/
def Fits (N k a d : ℕ) : Prop := 0 < d ∧ ∀ j : Fin k, a+j.val*d ∈ Icc 1 N

end Erdos138.FiberTransfer
