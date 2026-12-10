import Mathlib

/-! # Roles of a finite two-colour rich-codegree wiring -/

namespace NonFano.ThickUI

abbrev RedRole (t : ℕ) := (Fin t × Fin 3) ⊕ Fin t
abbrev BlueRole (t : ℕ) := Fin t × Fin 2
abbrev Slot (t : ℕ) := (RedRole t ⊕ BlueRole t) ⊕ (Fin t ⊕ Fin t)

abbrev red {t : ℕ} (r : RedRole t) : Slot t := .inl (.inl r)
abbrev blue {t : ℕ} (b : BlueRole t) : Slot t := .inl (.inr b)
abbrev flagCenter {t : ℕ} (i : Fin t) : Slot t := .inr (.inl i)
abbrev aliasCenter {t : ℕ} (i : Fin t) : Slot t := .inr (.inr i)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of common neighbours, in the whole host (not restricted to `X`). -/
def codeg (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card

/-- The ordered, off-diagonal rich pairs in the specified set. -/
def richPairs (X : Finset V) (L : ℕ) : Finset (V × V) :=
  (X ×ˢ X).filter fun p => p.1 ≠ p.2 ∧ L ≤ codeg G p.1 p.2

/-- All roles and both kinds of centers are *jointly* injective. The colored roles
are in `X`, but the centers need not be. No non-incidences are required. -/
structure Wiring (X : Finset V) (L t : ℕ) where
  vertex : Slot t ↪ V
  red_mem : ∀ r, vertex (red r) ∈ X
  blue_mem : ∀ b, vertex (blue b) ∈ X
  rich : ∀ r b, L ≤ codeg G (vertex (red r)) (vertex (blue b))
  flag_adj : ∀ i j, G.Adj (vertex (flagCenter i)) (vertex (red (.inl (i,j))))
  anchor_adj : ∀ i, G.Adj (vertex (aliasCenter i)) (vertex (red (.inr i)))
  leaf_adj : ∀ i j, G.Adj (vertex (aliasCenter i)) (vertex (blue (i,j)))

end NonFano.ThickUI
