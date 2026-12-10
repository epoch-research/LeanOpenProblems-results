import FormalConjecturesUtil

namespace EG184.Sep
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def ShortCycles (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ L

noncomputable def border (G : SimpleGraph V) (s A : Finset V) : Finset V :=
  (s \ A).filter (fun z => ∃ y ∈ A, G.Adj z y)

/-- Walk-connectedness inside a finite vertex set, vacuously true for empty set. -/
def ConnIn (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ C

/-- Existence of a medium-weight chunk with a small relative border. -/
def ChunkProp (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (s w : Finset V) (r : ℕ), 0 < r → r ≤ (s ∩ w).card →
    ∃ A ⊆ s, r ≤ (A ∩ w).card ∧ (A ∩ w).card ≤ 2*r ∧ (border G s A).card ≤ L+2

end EG184.Sep
