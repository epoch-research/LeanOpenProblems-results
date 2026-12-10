import Submission.HNMeas.CircleShadow

open MeasureTheory

namespace OptMin

/-- A measurable partition of `Ω` up to null sets. Each of its classes is
self-apart for the unit-circle step. Disjointness and containment are literal. -/
structure Part (n : ℕ) (Ω : Set ℂ) where
  s : Fin n → Set ℂ
  meas : ∀ i, MeasurableSet (s i)
  disj : Pairwise (fun i j => Disjoint (s i) (s j))
  sub : ∀ i, s i ⊆ Ω
  cov : ∀ᵐ x ∂volume, x ∈ Ω → ∃ i, x ∈ s i
  apart : ∀ i, CircleShadow.Apart (s i) (s i)

end OptMin
