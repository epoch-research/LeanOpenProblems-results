import Submission.CoreDefs

/-! # Dense-core selector: ambient vertex-set formulation. -/
namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut density restricted to a vertex set in an ambient graph. -/
def DenseOn (G : SimpleGraph V) (C : Finset V) (t : ℕ) : Prop :=
  ∀ S ⊆ C, S.card * (C \ S).card ≤ t * cross G S (C \ S)

/-- Outsiders with access to many vertices in a core. -/
noncomputable def heavySet (G : SimpleGraph V) (C : Finset V) (t : ℕ) : Finset V :=
  Cᶜ.filter (fun u => Fintype.card V ≤ t^82 * (C.filter (G.Adj u)).card)

end EG184
