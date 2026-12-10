import FormalConjecturesUtil

/-!
# Parameters for the tagged-graph construction

The tags are the vertices of a shift graph. A layered host allows whole families
of new sites with specified triangle-free earlier neighborhoods. The sites in
each one of these neighborhoods can be made indistinguishable in their colors
towards those earlier vertices.
-/

universe u

namespace Erdos595.Sizes

@[ext] structure Tag (I : Type u) [LT I] where
  src : I
  tgt : I
  lt : src < tgt

end Erdos595.Sizes

namespace Erdos595.Fusion

structure Host (A K B : Type u) [LinearOrder A] where
  V : Type u
  G : SimpleGraph V
  lev : V → A
  inf : Infinite V
  free : G.CliqueFree 4
  indep : ∀ {x y}, lev x = lev y → ¬ G.Adj x y
  cone : ∀ (a : A) (S : K → Set V), (∀ k x, x ∈ S k → lev x < a) →
    (∀ k x y z, x ∈ S k → y ∈ S k → z ∈ S k → G.Adj x y → G.Adj y z → ¬ G.Adj x z) →
    ∀ c : V → V → ℕ, ∃ f : K × B ↪ V, (∀ k b, lev (f (k,b)) = a) ∧
      (∀ k b x, lev x < a → (G.Adj (f (k,b)) x ↔ x ∈ S k)) ∧
      (∀ k b b' x, x ∈ S k → c (f (k,b)) x = c (f (k,b')) x)

end Erdos595.Fusion
