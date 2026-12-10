import FormalConjecturesUtil

namespace Erdos595.Solution
universe u
open SimpleGraph

structure Layer {U : Type u} (R : SimpleGraph U) (D C : Type u) where
  L : Type u
  ord : LinearOrder L
  wf : let _ := ord; WellFoundedLT L
  G : SimpleGraph L
  rich : let _ := ord
         ∀ (v : L → D) (e : L → L → C), ∃ (k : U → L) (d : D) (m : C),
           (∀ s t, G.Adj (k s) (k t) ↔ R.Adj s t) ∧
           (∀ s, v (k s) = d) ∧
           (∀ s t, R.Adj s t → k s < k t → e (k s) (k t) = m)

def ConeProperty {V : Type u} [LinearOrder V] (G : SimpleGraph V) : Prop :=
  ∀ d : V → V → Set ℕ, ∃ (p : V) (A : Set ℕ) (B : Set V),
    (∀ q ∈ B, p < q ∧ G.Adj p q ∧ d p q = A) ∧
    (∀ q ∈ B, ∀ r ∈ B, q < r → G.Adj q r → d q r = A) ∧
    (G.induce B).CliqueFree 3 ∧
    (∀ f : B → ℕ, ∃ a b : B, G.Adj a.val b.val ∧ f a = f b)

end Erdos595.Solution
