import Mathlib

/-! # Counts in a finite graph -/

namespace Erdos571

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

/-- Neighbourhood, as a finset (no decidability assumptions). -/
def ng (G : SimpleGraph V) (x : V) : Finset V := {y | G.Adj x y}

@[simp] theorem mem_ng (G : SimpleGraph V) (x y : V) : y ∈ ng G x ↔ G.Adj x y := by
  simp [ng]

/-- Count both orientations of every edge. -/
def ec (G : SimpleGraph V) : ℕ := ∑ x, #(ng G x)

/-- A hereditary property, under passage to subgraphs, not necessarily induced. -/
def Hered (P : {W : Type} → SimpleGraph W → Prop) : Prop :=
  ∀ {W W' : Type} {G : SimpleGraph W} {H : SimpleGraph W'},
    P G → (∃ f : W' → W, Function.Injective f ∧ ∀ x y, H.Adj x y → G.Adj (f x) (f y)) → P H

end
end Erdos571
