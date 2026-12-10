import FormalConjecturesUtil

/-! Basic notation for the generating-series proof of the tree embedding bound. -/
namespace Erdos548.ES

open SimpleGraph
open scoped BigOperators
noncomputable section

/-- Additive preorder used for coefficientwise lower bounds in a positive semiring. -/
def LeAdd {R : Type*} [Add R] (x y : R) : Prop := ∃ z, y = x + z

/-- Sum of the vertex variables of the neighbours of `a`. -/
def N {W R : Type} [Fintype W] [CommSemiring R]
    (G : SimpleGraph W) (X : W → R) (a : W) : R := by
  classical exact ∑ b, if G.Adj a b then X b else 0

/-- Sum of the two-vertex monomials over oriented edges. -/
def edgePoly {W R : Type} [Fintype W] [CommSemiring R]
    (G : SimpleGraph W) (X : W → R) : R := ∑ a, X a * N G X a

/-- The two nonnegative geometric-series identities used in the argument. -/
def Laws {W R : Type} [Fintype W] [CommSemiring R] (G : SimpleGraph W)
    (X C : W → R) (D : R) : Prop :=
  D = 1 + (∑ a, X a) * D ∧ ∀ a, D = C a + (D * C a) * N G X a

/-- Partition function for vertex-weighted tree homomorphisms. -/
def part {V W R : Type} [Fintype V] [Fintype W] [CommSemiring R]
    (T : SimpleGraph V) (G : SimpleGraph W) (w : V → W → R) : R := by
  classical
  letI := Fintype.ofFinite (T →g G)
  exact ∑ f : T →g G, ∏ v, w v (f v)

/-- The symmetric (unrooted) potential. -/
def pot {V W R : Type} [Fintype V] [Fintype W] [CommSemiring R]
    (T : SimpleGraph V) (G : SimpleGraph W) (X C : W → R) (D : R) : R := by
  classical
  exact D ^ 2 * part T G (fun v a => X a * C a ^ (T.degree v - 1))

/-- A squarefree generating-function model and its top-coefficient readout. -/
structure Model {W : Type} [Fintype W] (G : SimpleGraph W) where
  R : Type
  [inst : CommSemiring R]
  X : W → R
  C : W → R
  D : R
  laws : Laws G X C D
  sq_zero : ∀ a, X a * X a = 0
  top : R →+ ℕ
  top_D : top D = (Fintype.card W).factorial
  top_edge : top (D ^ 2 * edgePoly G X) = 2 * G.edgeSet.ncard * (Fintype.card W - 1).factorial

attribute [instance] Model.inst

end
end Erdos548.ES
