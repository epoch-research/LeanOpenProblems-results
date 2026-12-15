import FormalConjecturesUtil

/-! Shared definitions for prime-support bounds on restricted sums. -/

namespace Erdos126Support

open Finset

/-- Every element is strictly positive. -/
def Positive (A : Finset ℕ) : Prop := ∀ a ∈ A, 0 < a

/-- Every sum of two distinct vertices has all its prime factors in `S`. -/
def SmoothSums (S A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a + b ∈ Nat.factoredNumbers S

/-- The largest vertex (zero for the empty set). -/
def height (A : Finset ℕ) : ℕ := A.sup id

/-- The gcd of the vertices (zero for the empty set). -/
def content (A : Finset ℕ) : ℕ := A.gcd id

/-- Unordered pairs of distinct natural numbers, oriented increasingly. -/
def orderedPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun ab => ab.1 < ab.2)

/-- Vandermonde product of the vertices. -/
def delta (A : Finset ℕ) : ℕ :=
  ∏ ab ∈ orderedPairs A, (ab.2 - ab.1)

/-- Product of distinct pair sums. -/
def sumProd (A : Finset ℕ) : ℕ :=
  ∏ ab ∈ orderedPairs A, (ab.1 + ab.2)

/-- Least common multiple of distinct pair sums. -/
def sumLcm (A : Finset ℕ) : ℕ :=
  (orderedPairs A).lcm (fun ab => ab.1 + ab.2)

/-- Product of all cross-sums from two sets. -/
def crossProd (U V : Finset ℕ) : ℕ :=
  ∏ u ∈ U, ∏ v ∈ V, (u + v)

/-- LCM of all cross-sums from two sets. -/
def crossLcm (U V : Finset ℕ) : ℕ :=
  (U ×ˢ V).lcm (fun uv => uv.1 + uv.2)

/-- The part of a natural number supported on a finite set of primes. -/
def supportPart (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ n.factorization p

end Erdos126Support
