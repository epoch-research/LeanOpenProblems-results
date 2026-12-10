import Mathlib

open scoped BigOperators

namespace Erdos126Proof

/-- The excess of the prime valuation of the sum over that of the difference. -/
def cancelExp (p a b : ℕ) : ℕ :=
  if a = b then 0 else (a + b).factorization p - (Nat.dist a b).factorization p

noncomputable def cancellation (p a b : ℕ) : ℝ :=
  (cancelExp p a b : ℝ) * Real.log p

noncomputable def totalCancellation (S : Finset ℕ) (a b : ℕ) : ℝ :=
  ∑ p ∈ S, cancellation p a b

/-- Logarithmic height of the ratio of two positive integers. -/
noncomputable def heightDist (a b : ℕ) : ℝ :=
  Real.log ((max a b : ℕ) / (Nat.gcd a b : ℝ))

/-- A positive integer supported on the finite set of primes `S`. -/
def Supported (S : Finset ℕ) (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p, p.Prime → p ∣ n → p ∈ S

/-- Positive semidefiniteness of a real kernel restricted to a finite set. -/
def PSDOn {ι : Type*} (A : Finset ι) (G : ι → ι → ℝ) : Prop :=
  ∀ v : ι → ℝ, 0 ≤ ∑ a ∈ A, ∑ b ∈ A, v a * v b * G a b

@[simp] theorem cancelExp_self (p a : ℕ) : cancelExp p a a = 0 := by
  simp [cancelExp]

@[simp] theorem cancellation_self (p a : ℕ) : cancellation p a a = 0 := by
  simp [cancellation]

@[simp] theorem totalCancellation_self (S : Finset ℕ) (a : ℕ) :
    totalCancellation S a a = 0 := by
  simp [totalCancellation]

 theorem cancelExp_comm (p a b : ℕ) : cancelExp p a b = cancelExp p b a := by
  simp [cancelExp, Nat.dist_comm, add_comm, eq_comm]

 theorem cancellation_comm (p a b : ℕ) : cancellation p a b = cancellation p b a := by
  rw [cancellation, cancellation, cancelExp_comm]

 theorem totalCancellation_comm (S : Finset ℕ) (a b : ℕ) :
    totalCancellation S a b = totalCancellation S b a := by
  exact Finset.sum_congr rfl fun p hp => cancellation_comm p a b

end Erdos126Proof
