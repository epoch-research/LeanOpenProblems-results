import FormalConjecturesUtil

/-! # Interfaces for the two ordered graph constructions -/

namespace EZ595

/-- A graph on several copies of the key set, controlled by slots. -/
structure Row (K S C J : Type) [LT J] (base : S → K) (leaf : S → K → Prop) where
  V : Type
  key : V → K
  edge : V → V → Prop
  owner : V → V → S
  source : ∀ {x y}, edge x y → key x = base (owner x y)
  target : ∀ {x y}, edge x y → leaf (owner x y) (key y)
  common : ∀ {x y z}, edge x y → edge y z → edge x z → key x ≠ key y → owner x y = owner x z
  realize : ∀ (color : V → V → C), ∃ f : S → K → C,
    ∀ t : J → S, ∃ v : J → V, (∀ i, key (v i) = base (t i)) ∧
      ∀ i j, i < j → (edge (v i) (v j) ↔ leaf (t i) (base (t j))) ∧
                     color (v i) (v j) = f (t i) (base (t j))

/-- Ordered host for a monochromatic cone over a triangle-free graph of high chromatic number. -/
structure Cone (C : Type) where
  V : Type
  L : Type
  ordL : LinearOrder L
  ht : V → L
  edge : V → V → Prop
  incr : ∀ {x y}, edge x y → ht x < ht y
  get : ∀ c : V → V → C, ∃ (a : V) (Y : Set V) (d : C),
    (∀ y ∈ Y, edge a y ∧ c a y = d) ∧
    (∀ x ∈ Y, ∀ y ∈ Y, edge x y → c x y = d) ∧
    (∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, edge x y → edge y z → ¬edge x z) ∧
    (∀ k : V → ℕ, ∃ x ∈ Y, ∃ y ∈ Y, edge x y ∧ k x = k y)

attribute [instance] Cone.ordL

end EZ595
