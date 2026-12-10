import FormalConjecturesUtil

/-! Finite signed kernels used for the prime-support estimate. -/

noncomputable section

namespace Erdos126Aux

open scoped BigOperators

variable {P V N : Type*} [Fintype P] [Fintype V]

/-- Quadratic form of a real kernel on a finite type. -/
def quadratic (K : V → V → ℝ) (x : V → ℝ) : ℝ :=
  ∑ u, ∑ v, x u * x v * K u v

/-- Positivity is expressed directly as a finite sum. -/
def PositiveKernel (K : V → V → ℝ) : Prop :=
  ∀ x : V → ℝ, 0 ≤ quadratic K x

structure RawKernel (P V : Type*) [Fintype P] [Fintype V] where
  H : P → V → V → ℝ
  sign : P → V → ℝ
  sign_sq : ∀ p v, sign p v * sign p v = 1

namespace RawKernel

def unsigned (K : RawKernel P V) (u v : V) : ℝ := ∑ p, K.H p u v

def signed (K : RawKernel P V) (u v : V) : ℝ :=
  ∑ p, K.sign p u * K.sign p v * K.H p u v

def distance (K : RawKernel P V) (u v : V) : ℝ :=
  (K.unsigned u v - K.signed u v) / 2

end RawKernel

/-- The local properties of a purified family of signed trees. -/
structure GoodKernel (P V : Type*) [Fintype P] [Fintype V]
    extends RawKernel P V where
  nonneg : ∀ p u v, 0 ≤ H p u v
  symm : ∀ p u v, H p u v = H p v u
  positive : ∀ p, PositiveKernel (H p)
  tree : ∀ p u v w, min (H p u w) (H p v w) ≤ H p u v
  diagonal : ∀ p v, ∃ u, H p v v ≤ toRawKernel.distance v u

/-- Repeated clusters are allowed, since nodes, rather than sets, carry the weights. -/
structure SignedFamily (P V N : Type*) [Fintype P] [Fintype V] where
  nodes : P → Finset N
  cluster : P → N → Finset V
  weight : P → N → ℝ
  weight_nonneg : ∀ p t, t ∈ nodes p → 0 ≤ weight p t
  laminar : ∀ p t, t ∈ nodes p → ∀ r, r ∈ nodes p →
    (∃ v, v ∈ cluster p t ∧ v ∈ cluster p r) →
      cluster p t ⊆ cluster p r ∨ cluster p r ⊆ cluster p t
  sign : P → V → ℝ
  sign_sq : ∀ p v, sign p v * sign p v = 1

namespace SignedFamily

variable (F : SignedFamily P V N)

def kernel (p : P) (u v : V) : ℝ := by
  classical
  exact ∑ t ∈ F.nodes p,
    if u ∈ F.cluster p t ∧ v ∈ F.cluster p t then F.weight p t else 0

def toRawKernel : RawKernel P V where
  H := F.kernel
  sign := F.sign
  sign_sq := F.sign_sq

end SignedFamily

end Erdos126Aux
