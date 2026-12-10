import Submission.Framework

/-! Ordered clique and rim samples in an enriched graph. -/
namespace Erdos595.Solution
universe u
structure Enriched {U : Type u} (R : SimpleGraph U) (I C : Type u) [LinearOrder I] where
  X : Type u
  lex : LinearOrder X
  G : SimpleGraph X
  comb : let _ := lex
         ∀ c : X → X → C, ∃ (p : I → X) (r : I → U → X) (m : I → C),
           (∀ i j, i < j → p i < p j ∧ G.Adj (p i) (p j) ∧ c (p i) (p j) = m i) ∧
           (∀ i j, i < j → ∀ a, p i < r j a ∧ G.Adj (p i) (r j a) ∧ c (p i) (r j a) = m i) ∧
           (∀ i a b, G.Adj (r i a) (r i b) ↔ R.Adj a b) ∧
           (∀ i a b, R.Adj a b → r i a < r i b → c (r i a) (r i b) = m i)
end Erdos595.Solution
