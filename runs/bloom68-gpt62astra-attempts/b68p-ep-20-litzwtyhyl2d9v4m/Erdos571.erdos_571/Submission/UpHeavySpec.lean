import Submission.UpLight

/-! Quantitative interface at one critical path length, independent of the old exponent. -/
namespace E571.Up
open SimpleGraph Finset
open scoped Classical

def Heavy (P : Pattern) (k j K A B : ℕ) : Prop := ∃ M d₀ : ℕ,
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    0 < Fintype.card V → d₀ ≤ d → (∀ v, G.degree v ≤ K*d) →
    ∀ (s : Finset (Word V j)) (c : V → ℕ), (∀ p ∈ s, Arc G p) → Layer c s → Flat s (j-1) A →
    Fintype.card V * d^j ≤ B * s.card → (∀ p ∈ s, M < (fib s ends (ends p)).card) → P.qgraph k ⊑ G

end E571.Up
