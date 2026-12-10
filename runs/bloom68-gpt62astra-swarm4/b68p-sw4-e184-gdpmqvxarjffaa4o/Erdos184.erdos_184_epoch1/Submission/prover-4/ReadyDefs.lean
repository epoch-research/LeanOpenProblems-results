import Submission.CoreDefs
import Submission.CostDefs

/-! # Conditions on the frontier of a core prepared for compression. -/

namespace EG184
open SimpleGraph
open scoped Classical

universe u

/-- The black-box bipartite estimate, on the ambient universe of the induction. -/
def BipCostLaw : Prop := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
  (∃ c : V → Bool, ∀ {x y : V}, G.Adj x y → c x ≠ c y) → cost G ≤ 2 * Fintype.card V

/-- A sparse named frontier, with a dense interior on the surviving core. -/
structure ReadyCore {V : Type*} [Fintype V] [DecidableEq V] (P : SimpleGraph V) (K : Finset V)
    (k t q : ℕ) (col : V → Fin q) : Prop where
  half : k ≤ 2*K.card
  le_budget : K.card ≤ k
  palette : q*t^24 ≤ 2*k
  core : CutDense (P.induce (K : Set V)) (2*t)
  low : ∀ x ∈ K, t^20*(Kᶜ.filter (P.Adj x)).card ≤ k
  front : t^80*cross P Kᶜ K ≤ k^2
  inj : ∀ u ∉ K, Set.InjOn col {x : V | x ∈ K ∧ P.Adj u x}

end EG184
