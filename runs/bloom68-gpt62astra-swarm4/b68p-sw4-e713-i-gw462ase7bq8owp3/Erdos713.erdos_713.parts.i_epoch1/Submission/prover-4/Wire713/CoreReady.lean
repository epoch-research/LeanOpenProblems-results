import Submission.Wire713.WedgeBasics
/-! Finite embedding data for the bare oriented skeleton. -/
open Finset SimpleGraph
open scoped Classical
namespace Wire713.Clean
variable {V : Type*} [Fintype V]

/-- Add a fresh vertex in `A` and `r` common neighbors in `B` next to the root `x`. -/
def Forks (G : SimpleGraph V) (A B : Finset V) (r b : ℕ) : Prop :=
  ∀ x ∈ A, ∀ S : Finset V, S.card ≤ b →
    ∃ x' ∈ A, x' ∉ S ∧ x' ≠ x ∧ ∃ f : Fin r ↪ V,
      ∀ i, f i ∈ B ∧ f i ∉ S ∧ G.Adj x (f i) ∧ G.Adj x' (f i)

/-- Seven disjoint six-stars in the indicated shores; all the leaves are mutually rich. -/
def Stars (G : SimpleGraph V) (A B : Finset V) (r : ℕ) : Prop :=
  ∃ c : Fin 7 ↪ V, ∃ l : (Fin 7 × Fin 6) ↪ V,
    (∀ i, c i ∈ A) ∧ (∀ p, l p ∈ B ∧ G.Adj (c p.1) (l p)) ∧
    (∀ p q, p ≠ q → 100+20*r ≤
      ((A ∩ G.neighborFinset (l p)) ∩ G.neighborFinset (l q)).card)

structure Ready (G : SimpleGraph V) (A B : Finset V) (r b : ℕ) : Prop where
  disj : Disjoint A B
  stars : Stars G A B r
  pt : Forks G A B 2 b
  ln : Forks G B A r b

/-- Number of oriented edges from a specified to a specified shore. -/
noncomputable def cutCount (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, ((G.neighborFinset x) ∩ B).card

end Wire713.Clean
