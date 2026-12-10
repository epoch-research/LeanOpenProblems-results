import Submission.QuotientBase
/-! Intermediate finite near-equality estimates. -/
namespace E713
open Finset SimpleGraph
open scoped Classical
noncomputable section

def faults {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (τ β : ℝ) (b : Fin n) : ℕ :=
  ∑ x ∈ nb G b, ∑ y ∈ nb G b, if (((nb G x ∩ nb G y) ∩ near G τ b).card : ℝ) < (1-β) * Gate.r k then 1 else 0

structure Prepared {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (τ β : ℝ) : Prop where
  free : (Gate.graph k).Free G
  degree : ∀ x, ((nb G x).card : ℝ) ≤ (1+β) * Quotient.d0 k n
  many : (1-β) * n * Quotient.d0 k n ≤ arcs G
  light : (tail G (Gate.cap k) : ℝ) ≤ β * (n:ℝ)^2
  localMass : ((∑ b, faults G k τ β b : ℕ) : ℝ) ≤ β * n * (Quotient.d0 k n)^2

end
end E713
