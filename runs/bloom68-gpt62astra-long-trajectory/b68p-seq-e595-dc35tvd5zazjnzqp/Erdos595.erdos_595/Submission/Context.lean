import FormalConjecturesUtil

/-! Abstract block systems and layered cone hosts used in the construction. -/

namespace Erdos595.Construction

universe u

/-- A history projects to two disjoint keys at every level. -/
structure Blocks (I C : Type u) [LinearOrder I] where
  X : Type u
  P : I → Type u
  p : (i : I) → X → P i
  q : (i : I) → X → P i
  ne : ∀ i x, p i x ≠ q i x
  res : ∀ {i j : I}, i < j → ∀ {x y}, p j x = p j y → p i x = p i y ∧ q i x = q i y
  avoid : ∀ b : (i : I) → P i → C, ∃ x, ∀ i, b i (p i x) = b i (q i x)

/-- A layered graph supporting simultaneous cones with repeated color profiles. -/
structure Host (I W T : Type u) [LinearOrder I] where
  V : Type u
  g : SimpleGraph V
  free : g.CliqueFree 4
  lev : V → I
  horiz : ∀ x y, lev x = lev y → ¬ g.Adj x y
  spawn (c : V → V → ℕ) (j : I) (old : I → W → V) (D : T → I → W → Prop)
    (early : ∀ t i w, D t i w → lev (old i w) < j)
    (tri : ∀ t i w k z l v, D t i w → D t k z → D t l v →
      g.Adj (old i w) (old k z) → g.Adj (old i w) (old l v) →
      g.Adj (old k z) (old l v) → False) :
    ∃ a : T → W → V,
      Function.Injective (fun tw : T × W => a tw.1 tw.2) ∧
      (∀ t w, lev (a t w) = j) ∧
      (∀ t w x, lev x < j → (g.Adj x (a t w) ↔ ∃ i z, D t i z ∧ old i z = x)) ∧
      (∀ t w z x, c x (a t w) = c x (a t z) ∨ ¬ (∃ i y, D t i y ∧ old i y = x))

end Erdos595.Construction
