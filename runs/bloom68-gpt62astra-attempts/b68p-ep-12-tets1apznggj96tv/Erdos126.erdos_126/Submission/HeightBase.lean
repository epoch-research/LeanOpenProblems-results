import FormalConjecturesUtil

/-! Basic quantities for the prime support of pairwise sums. -/

namespace Erdos126Aux

/-- The height of the reduced ratio `x/y` (used for positive integers). -/
def height (x y : ℕ) : ℕ := max x y / Nat.gcd x y

/-- The logarithmic contribution at `p` of the sum relative to the difference.
We assign zero to the diagonal. -/
noncomputable def weight (p x y : ℕ) : ℝ :=
  if x = y then 0 else
    (((x + y).factorization p : ℝ) - ((Nat.dist x y).factorization p : ℝ)) * Real.log (p : ℝ)

@[simp] theorem weight_self (p x : ℕ) : weight p x x = 0 := by simp [weight]

theorem height_comm (x y : ℕ) : height x y = height y x := by
  simp only [height, max_comm x y, Nat.gcd_comm x y]

theorem weight_comm (p x y : ℕ) : weight p x y = weight p y x := by
  by_cases e : x = y
  · simp [e]
  · simp only [weight, if_neg e, if_neg (Ne.symm e), Nat.add_comm x y, Nat.dist_comm x y]

end Erdos126Aux
