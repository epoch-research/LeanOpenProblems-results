import FormalConjecturesUtil

/-! # Partial two-colorings -/

namespace Erdos74Tools

open SimpleGraph

/-- A two-coloring of the given induced graph, apart from the specified edges. -/
def Good {V : Type*} (G : SimpleGraph V) (X : Finset V) (D : Finset (Sym2 V))
    (b : V → Bool) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → s(x,y) ∉ D → b x ≠ b y

end Erdos74Tools
