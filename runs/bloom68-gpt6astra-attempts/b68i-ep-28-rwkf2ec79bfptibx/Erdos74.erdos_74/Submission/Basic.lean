import FormalConjecturesUtil

namespace BipartiteProfile

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-- The edges monochromatic in a binary assignment. -/
def badGraph (G : SimpleGraph V) (b : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ b x = b y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

noncomputable def defect (G : SimpleGraph V) (b : V → Bool) : ℕ :=
  (badGraph G b).edgeSet.ncard

/-- Finite-graph edge bipartization, expressed as a minimum over binary assignments. -/
noncomputable def cost (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (defect G))

/-- Connected induced subgraphs below the prescribed order thresholds have small cost. -/
def Avoids (a : ℕ → ℕ) (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → ∀ S : Set V,
    S.Finite → S.ncard ≤ a j → (G.induce S).Connected → cost (G.induce S) < j

end BipartiteProfile
