import Mathlib

namespace E571
open SimpleGraph Finset Fintype

/-- A finite bipartite host with named parts, not necessarily connected. -/
structure Host (n : ℕ) where
  G : SimpleGraph (Fin n)
  side : Fin n → Bool
  apart : ∀ {x y}, G.Adj x y → side x ≠ side y

open scoped Classical in
def Host.Regular {n} (H : Host n) (d K : ℕ) : Prop :=
  ∀ v, d ≤ H.G.degree v ∧ H.G.degree v ≤ K*d

/-- Forcing on almost regular hosts in a prescribed pair of orientations. -/
def Forces (P B : ℕ) (Q : ∀ {n : ℕ}, Host n → Prop) : Prop :=
  ∀ K : ℕ, ∃ C : ℕ, ∀ n d : ℕ, ∀ H : Host n, 0 < n → H.Regular d K →
    C * n^P < d^B → Q H

end E571
