import FormalConjecturesUtil

open SimpleGraph
open scoped Classical

namespace EG184
universe u

def Good {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  (G.Connected ∧ G.IsRegularOfDegree 2) ∨ G.edgeFinset.card = 1

def Fits {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H.coe) ∧ IsDecomposition G D ∧ (D.card : ℝ) ≤ b

/-- The edges incident to a vertex set. -/
def touch {V : Type*} (G : SimpleGraph V) (s : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ s ∨ b ∈ s)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Quantitative local deletion statement at an exponent a > 0. -/
def LocalStatement.{v} (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) (s : Finset V),
    s.Nonempty → (Fintype.card V : ℝ) ≤ 6 * s.card →
    (∀ x ∈ s, (Fintype.card V : ℝ) ^ (1 - a) ≤ G.degree x) →
    ∃ t ⊆ s, (s.card : ℝ) ≤ 2 * t.card ∧ Fits (touch G t) (C * t.card)

end EG184
