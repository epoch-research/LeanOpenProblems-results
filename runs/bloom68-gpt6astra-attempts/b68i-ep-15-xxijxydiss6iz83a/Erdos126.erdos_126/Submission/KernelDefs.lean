import FormalConjecturesUtil

/-!
# Signed positive kernels

The definitions used to turn prime-adic residue trees into a cardinality bound.
All positivity and tree properties below are hypotheses carried by the structure;
instances are constructed in the arithmetic part of the proof.
-/

open scoped BigOperators

namespace Erdos126Kernel

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The real quadratic expression associated to a finite kernel. -/
def quad (M : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * x j

/-- A Boolean sign, interpreted as a real number. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

@[simp] theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  simpa only [pow_two] using sign_sq b

/-- Positive kernels whose diagonal is witnessed by an opposite-sign entry.
Pruning pure-sign balls from a laminar residue tree gives exactly this property. -/
structure Family (ι κ : Type*) [Fintype ι] [Fintype κ] where
  K : κ → ι → ι → ℝ
  bit : κ → ι → Bool
  nonneg : ∀ p i j, 0 ≤ K p i j
  symm : ∀ p i j, K p i j = K p j i
  psd : ∀ p x, 0 ≤ quad (K p) x
  diag_control : ∀ p i, K p i i = 0 ∨
    ∃ j, bit p i ≠ bit p j ∧ K p i i = K p i j

namespace Family

variable (D : Family ι κ)

/-- The sum of the unsigned kernels. -/
def H (i j : ι) : ℝ := ∑ p, D.K p i j

/-- The sum of their signed congruences. -/
def G (i j : ι) : ℝ :=
  ∑ p, sign (D.bit p i) * D.K p i j * sign (D.bit p j)

/-- The cancellation kernel. -/
def C (i j : ι) : ℝ := (D.H i j - D.G i j) / 2

end Family
end
end Erdos126Kernel
