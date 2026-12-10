import FormalConjecturesUtil

/-! # Elementary path and anchored model data used for the upper bound -/

namespace Erdos571.Heavy
open Function Finset

def Steps {V : Type*} (G : SimpleGraph V) {j : ℕ} (p : Fin (j+1) → V) : Prop :=
  ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

/-- An injective indexed path with specified ends. -/
structure Route {V : Type*} (G : SimpleGraph V) (j : ℕ) (x y : V) where
  p : Fin (j+1) → V
  fst : p 0 = x
  lst : p (Fin.last j) = y
  steps : Steps G p
  inj : Injective p

noncomputable def Route.inside {V : Type*} {G : SimpleGraph V} {j : ℕ} {x y : V}
    (r : Route G j x y) : Finset V := by classical exact
  (univ.filter (fun i : Fin (j+1) => i ≠ 0 ∧ i ≠ Fin.last j)).image r.p

/-- Robust realization by a path avoiding any prescribed bounded set of internal vertices. -/
def Rich {V : Type*} (G : SimpleGraph V) (j B : ℕ) (x y : V) : Prop :=
  ∀ S : Finset V, S.card ≤ B → ∃ r : Route G j x y, Disjoint r.inside S

abbrev Base (s : ℕ) := Bool ⊕ (Fin s ⊕ Fin s)
def row {s : ℕ} (i : Fin s) : Base s := .inr (.inl i)
def col {s : ℕ} (i : Fin s) : Base s := .inr (.inr i)

/-- Model of a `k`-subdivision of a complete bipartite graph with two extra direct stars. -/
structure AnchoredGrid {V : Type*} (G : SimpleGraph V) (k s : ℕ) where
  base : Base s ↪ V
  aleft : ∀ i, G.Adj (base (.inl false)) (base (row i))
  aright : ∀ i, G.Adj (base (.inl true)) (base (col i))
  route : ∀ e : Fin s × Fin s, Route G k (base (row e.1)) (base (col e.2))
  avoid : ∀ e u, base u ∉ (route e).inside
  separate : Pairwise fun e e' => Disjoint (route e).inside (route e').inside

end Erdos571.Heavy
