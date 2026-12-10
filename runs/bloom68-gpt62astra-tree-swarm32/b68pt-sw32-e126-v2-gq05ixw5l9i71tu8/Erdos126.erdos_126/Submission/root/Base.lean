import FormalConjecturesUtil

/-!
# Reduced heights and congruence kernels

For positive `a,b`, reduce the pair to coprime integers by dividing by
`gcd a b`. The reduced difference `rd` and sum `rs` then detect congruence
and anti-congruence between the unit parts at those primes where the
valuations of `a` and `b` agree.
-/

namespace Erdos126

/-- Numerator of the reduced ratio `a / b`. -/
def rn (a b : ℕ) := a / a.gcd b

/-- Multiplicative height of the reduced ratio. -/
def ht (a b : ℕ) := max (rn a b) (rn b a)

def rs (a b : ℕ) := rn a b + rn b a

def rd (a b : ℕ) := Nat.dist (rn a b) (rn b a)

def primes (A : Finset ℕ) : Finset ℕ :=
  (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors

/-- The first level at 2 cannot distinguish a unit from its negative. -/
def skip (p : ℕ) : ℕ := if p = 2 then 1 else 0

/-- Signed kernel at modulus `p^k`, evaluated at two integers. -/
def ker (p k a b : ℕ) : ℝ :=
  (if p ^ k ∣ rd a b then 1 else 0) - (if p ^ k ∣ rs a b then 1 else 0)

lemma rs_le_twice_ht (a b : ℕ) : rs a b ≤ 2 * ht a b := by
  dsimp [rs, ht]
  omega

end Erdos126
