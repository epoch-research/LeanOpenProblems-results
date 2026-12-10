import Submission.EG184.CoreGap184
import Submission.EG184.Glue184

/-! Interfaces for composition of the degree-core reduction. All bounds in this module
can be tested on small-universe vertex types, since every finite type is equivalent to a `Fin`. -/

open SimpleGraph
open scoped Classical
namespace EG184Work

def PureFinisher : Prop :=
  ∃ A : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    ((Fintype.card V : ℕ) : ℝ) ^ ((999 : ℝ) / 1000) / 4 ≤ G.minDegree →
    cost G ≤ A * Fintype.card V

def CoreCompressor : Prop :=
  ∃ A X₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (H : Finset V) (X : ℕ),
    H.Nonempty → X₀ ≤ X → 0 < X → X ^ 1000 ≤ Fintype.card V →
    (∀ v ∈ H, Fintype.card V ≤ X * (G.neighborFinset v ∩ H).card) →
    X ^ 8 * (G.interedges H Hᶜ).card ≤ (Fintype.card V)^2 →
    ∃ (a : ℕ) (Q : SimpleGraph (Fin (Hᶜ.card + a))),
      a * X^2 ≤ A * Fintype.card V ∧
      Q.edgeFinset.card ≤ (G.induce (Hᶜ : Set V)).edgeFinset.card + a * (Hᶜ.card + a) ∧
      cost G ≤ A * H.card + cost Q

def ActiveSaving : Prop :=
  ∃ A J : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (j : ℕ), J ≤ j →
    Fintype.card V ≤ 16 * 2 ^ j * (j+1)^4 →
    2^j * Fintype.card V < 2 * G.edgeFinset.card →
    ∃ (h q : ℕ) (Q : SimpleGraph (Fin q)),
      2*q + h ≤ 2*Fintype.card V ∧ 2*Q.edgeFinset.card ≤ 2^j*q ∧ cost G ≤ A*h + cost Q

end EG184Work
