import FormalConjecturesUtil

/-! Ordered cut counts and density on an ambient finite set. -/
namespace EG
universe u
variable {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def degreeOn (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

def cut (A B : Finset V) : ℕ := (Rel.interedges G.Adj A B).card

def CutDense (S : Finset V) (d : ℝ) : Prop :=
  ∀ A ⊆ S, d * (A.card : ℝ) * ((S \ A).card : ℝ) ≤ cut G A (S \ A)

end EG
