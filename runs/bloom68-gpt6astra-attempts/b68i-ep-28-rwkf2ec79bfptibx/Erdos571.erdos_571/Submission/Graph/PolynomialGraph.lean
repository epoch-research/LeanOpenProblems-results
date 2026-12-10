import Submission.Graph.Core
import Submission.Algebra.PolynomialSampling

noncomputable section
namespace Erdos571Proof
namespace PolynomialGraph

open PolynomialSampling

abbrev Vertex (K : Type*) (b : ℕ) := (Fin b → K) ⊕ (Fin b → K)

def coordinates {K : Type*} {b : ℕ} : Vertex K b → (Fin b → K) := Sum.elim id id

def side {K : Type*} {b : ℕ} : Vertex K b → Fin 2 :=
  Sum.elim (fun _ => 0) (fun _ => 1)

variable {K : Type*} [Field K] {a b d : ℕ}

def adjacency (c : Coefficients K a (2 * b) d) : Vertex K b → Vertex K b → Prop
  | .inl x, .inr y => evaluate c (pairPointEquiv K b (x, y)) = 0
  | .inr y, .inl x => evaluate c (pairPointEquiv K b (x, y)) = 0
  | _, _ => False

def graph (c : Coefficients K a (2 * b) d) : SimpleGraph (Vertex K b) where
  Adj := adjacency c
  symm := ⟨by intro u v; cases u <;> cases v <;> simp [adjacency]⟩
  loopless := ⟨by intro u; cases u <;> simp [adjacency]⟩

def coloring (c : Coefficients K a (2 * b) d) : (graph c).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk side (by
    intro u v h
    cases u <;> cases v <;> simp_all [graph, adjacency, side])

@[simp] theorem adj_inl_inr (c : Coefficients K a (2 * b) d) (x y : Fin b → K) :
    (graph c).Adj (.inl x) (.inr y) ↔ evaluate c (pairPointEquiv K b (x, y)) = 0 := Iff.rfl

end PolynomialGraph

/-- A fixed nonzero coefficient hypersurface excludes the forbidden graph over every
extension of the prime field. This is the output of the generic algebraic argument. -/
def HasPolynomialCertificate {V : Type*} (H : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧
    ∃ Δ : MvPolynomial (PolynomialSampling.CoefficientIndex a (2 * b) d) (ZMod 2),
      Δ ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K]
        (c : PolynomialSampling.Coefficients K a (2 * b) d),
        MvPolynomial.eval₂ (algebraMap (ZMod 2) K) c Δ ≠ 0 →
          H.Free (PolynomialGraph.graph c)

end Erdos571Proof
