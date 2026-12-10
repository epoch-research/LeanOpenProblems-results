import FormalConjecturesUtil

/-! # Layered extension property and port types for the address construction -/

namespace E595

universe u

/-- The image of a partially filled list of predecessor ports. -/
def InList {D V : Type u} (A : D → Option V) (v : V) : Prop := ∃ d, A d = some v

/-- A layered host. The three-edge trace test is stated with no ordering of its vertices. -/
structure Host (I B D P V : Type u) [LinearOrder I] where
  G : SimpleGraph V
  free : G.CliqueFree 4
  layer : V → I
  same : ∀ {v w}, layer v = layer w → ¬G.Adj v w
  extend : ∀ (c : V → V → ℕ) (k : I) (A : B → D → Option V),
    (∀ b v, InList (A b) v → layer v < k) →
    (∀ b v w x, InList (A b) v → InList (A b) w → InList (A b) x →
      G.Adj v w → G.Adj v x → G.Adj w x → False) →
    ∃ (p : B → P → V) (s : B → V → ℕ),
      Function.Injective (fun q : B × P => p q.1 q.2) ∧
      (∀ b a, layer (p b a) = k) ∧
      (∀ b a v, layer v < k → (G.Adj v (p b a) ↔ InList (A b) v)) ∧
      (∀ b a v, InList (A b) v → c v (p b a) = s b v)

/-- The blocks can be made homogeneous for one full table of unary spectra. -/
abbrev Blocks (I X T : Type u) := Set ((T → I → Set ℕ) × X)
abbrev Words (I X T : Type u) := I → Blocks I X T
abbrev Twins (I X T : Type u) := T × Words I X T
abbrev Ports (I X T : Type u) := I × Twins I X T

end E595
