import Mathlib

/-! Ingredients for bounding the size of a set in terms of the prime support of its
restricted pair sums. The height is that of a reduced ratio; the residue labels specify
both a valuation and the unit part at the given precision. -/

namespace Erdos126

/-- Height of the ratio of two positive integers. -/
def height (x y : ℕ) : ℕ := max (x / x.gcd y) (y / x.gcd y)

/-- Prime `p`'s contribution to the log difference between the distance and the sum. -/
noncomputable def delta (p x y : ℕ) : ℝ :=
  (((Nat.dist x y).factorization p : ℝ) - ((x + y).factorization p : ℝ)) * Real.log p

def label (p k x : ℕ) : ℕ × ZMod (p ^ k) := (x.factorization p, (ordCompl[p] x : ℕ))

def mirror {m : ℕ} (z : ℕ × ZMod m) : ℕ × ZMod m := (z.1, -z.2)

noncomputable def level (p k x y : ℕ) : ℝ :=
  (if label p k x = label p k y then 1 else 0) -
    (if label p k x = mirror (label p k y) then 1 else 0)

/-- Signed common-residue kernel, truncated at the precision needed for height `H`. -/
noncomputable def block (H p x y : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (Nat.log p (2 * H)), level p (i+1) x y) * Real.log p

end Erdos126
