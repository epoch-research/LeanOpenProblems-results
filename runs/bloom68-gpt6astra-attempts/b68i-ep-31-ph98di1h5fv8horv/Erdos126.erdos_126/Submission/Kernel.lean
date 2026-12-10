import FormalConjecturesUtil

/-!
# Finite real kernels

Elementary quadratic-form notation used in the proof of the pairwise-sum bound.
-/

namespace SumPrime

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The quadratic form of a finite real kernel. -/
def quad (K : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * K i j

/-- Positive semidefiniteness, expressed without choosing a matrix norm. -/
def PSD (K : ι → ι → ℝ) : Prop := ∀ x : ι → ℝ, 0 ≤ quad K x

/-- Conditional negative semidefiniteness on the subspace of vectors of sum zero. -/
def CND (K : ι → ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∑ i, x i) = 0 → quad K x ≤ 0

/-- A nonnegative ultrametric similarity kernel, with diagonal dominating each row. -/
structure Ultra (K : ι → ι → ℝ) : Prop where
  symm : ∀ i j, K i j = K j i
  nonneg : ∀ i j, 0 ≤ K i j
  diag : ∀ i j, K i j ≤ K i i
  triangle : ∀ i j k, min (K i k) (K k j) ≤ K i j

/-- The kernel obtained by centering both indices. -/
noncomputable def center (K : ι → ι → ℝ) (i j : ι) : ℝ :=
  K i j - (∑ k, K i k) / Fintype.card ι - (∑ k, K k j) / Fintype.card ι
    + (∑ k, ∑ l, K k l) / (Fintype.card ι : ℝ) ^ 2

/-- The kernel on the cut defined by a sign function. -/
noncomputable def cut (e : ι → ℝ) (K : ι → ι → ℝ) (i j : ι) : ℝ :=
  if e i = e j then 0 else K i j

/-- Multiplication of both indices by a sign function. -/
def twist (e : ι → ℝ) (K : ι → ι → ℝ) (i j : ι) : ℝ :=
  e i * e j * K i j

end SumPrime
