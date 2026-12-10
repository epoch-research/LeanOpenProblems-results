import Mathlib

/-! Definitions for the shortened non-Fano obstruction, and for the finite permutation charts
used in the characteristic obstruction. Independent research workspace: families, not the
universal single-graph assertion, are allowed in these intermediate results. -/
namespace NonFano
open Finset SimpleGraph
/-- Point labels A,B,C,D,X,Y,Z and line labels AB,CD,AC,BD,AD,BC,XY,XZ. -/
def row (l : Fin 8) : Finset (Fin 7) :=
  ![{0,1,4},{2,3,4},{0,2,5},{1,3,5},{0,3,6},{1,2,6},{4,5},{4,6}] l

def inc : (Fin 7 ⊕ Fin 8) → (Fin 7 ⊕ Fin 8) → Prop
  | .inl p, .inr l | .inr l, .inl p => p ∈ row l
  | _, _ => False

/-- `F₂` (shortened non-Fano graph). All copies are ordinary, not induced. -/
def pattern : SimpleGraph (Fin 7 ⊕ Fin 8) where
  Adj := inc
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

instance : DecidableRel pattern.Adj := fun u v => by cases u <;> cases v <;> dsimp [pattern, inc] <;> infer_instance

/-- Number of inputs where the permutations have different values. -/
noncomputable def hdist {V : Type*} [Fintype V] (f g : Equiv.Perm V) : ℕ := by
  classical exact (univ.filter fun x => f x ≠ g x).card

/-- A concrete partial Latin chart. Each row already has a separately chosen completion. -/
structure Chart (N : ℕ) where
  perm : Fin N → Equiv.Perm (Fin N)
  defined : Fin N → Fin N → Prop
  col : ∀ ⦃r s c⦄, defined r c → defined s c → perm r c = perm s c → r = s

/-- Row-pair intercalates in the chart, tested on the completions. -/
def Chart.rect {N : ℕ} (T : Chart N) (r s c : Fin N) : Prop :=
  let p := (T.perm s)⁻¹ * T.perm r
  p (p c) = c

/-- Count finite failures; avoids choosing measures/filters in the extraction step. -/
noncomputable def failures {α : Type*} [Fintype α] (p : α → Prop) : ℕ := by
  classical exact (univ.filter fun x => ¬ p x).card
/-- A large separated set of permutations with locally bijective approximate multiplication.
`1000*d ≤ N` means error at most one thousandth in normalized Hamming distance. -/
structure NearSystem (N : ℕ) where
  rows : Finset (Equiv.Perm (Fin N))
  high : 99*N ≤ 100*rows.card
  low : rows.card ≤ N
  sep : ∀ ⦃f⦄, f ∈ rows → ∀ ⦃g⦄, g ∈ rows → f ≠ g → 9*N ≤ 10*hdist f g
  inv : ∀ ⦃f⦄, f ∈ rows → 1000*hdist (f*f) 1 ≤ N
  mul : ∀ ⦃f⦄, f ∈ rows → ∃ (S : Finset (Equiv.Perm (Fin N))) (j : Equiv.Perm (Fin N) → Equiv.Perm (Fin N)),
    S ⊆ rows ∧ 99*N ≤ 100*S.card ∧ Set.InjOn j (↑S) ∧
      ∀ ⦃g⦄, g ∈ S → j g ∈ rows ∧ 1000*hdist (f*g) (j g) ≤ N

end NonFano
