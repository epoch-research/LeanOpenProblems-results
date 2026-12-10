import FormalConjecturesUtil

open scoped BigOperators

namespace Erdos126Proof

/-- The projectively invariant difference-to-sum ratio. -/
def ratio (a b : ℕ) : ℚ := ((a : ℚ) - b) / ((a : ℚ) + b)

/-- The cancellation depth of a prime. -/
def depth (p a b : ℕ) : ℕ := padicValNat p (ratio a b).den

noncomputable def cross (p a b : ℕ) : ℝ := (depth p a b : ℝ) * Real.log p

/-- A finite truncation of the signed local difference kernel. -/
noncomputable def kernel (p m a b : ℕ) : ℝ :=
  if a = b then (m : ℝ) * Real.log p
  else ((max (-(m : ℤ)) (min (m : ℤ) (padicValRat p (ratio a b))) : ℤ) : ℝ) *
    Real.log p

end Erdos126Proof
