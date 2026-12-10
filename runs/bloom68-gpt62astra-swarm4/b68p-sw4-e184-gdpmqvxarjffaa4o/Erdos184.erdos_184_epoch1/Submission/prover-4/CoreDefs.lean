import FormalConjecturesUtil

namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of ordered adjacencies between two finite vertex sets. -/
noncomputable def cross (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun z => G.Adj z.1 z.2)).card

/-- Uniform lower bound of `1/t` on the density of each vertex cut. -/
def CutDense (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ S : Finset V, S.card * Sᶜ.card ≤ t * cross G S Sᶜ

end EG184