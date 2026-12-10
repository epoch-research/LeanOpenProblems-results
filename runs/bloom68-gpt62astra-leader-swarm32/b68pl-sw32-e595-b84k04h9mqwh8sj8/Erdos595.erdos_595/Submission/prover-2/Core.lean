import Mathlib
namespace E595
universe u v
variable {V : Type u} {K : Type v}
def Wild (G : SimpleGraph V) (S : Set V) : Prop :=
  G.CliqueFreeOn S 3 ∧ ∀ h : V → ℕ, ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ h x = h y
def Mono (G : SimpleGraph V) (c : V → V → K) (k : K) (S : Set V) : Prop :=
  Wild G S ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x y = k
def HasCone (G : SimpleGraph V) (c : V → V → K) : Prop :=
  ∃ (k : K) (d : V) (S : Set V), Mono G c k S ∧ ∀ x ∈ S, G.Adj d x ∧ c d x = k
def SymmColor (c : V → V → K) : Prop := ∀ x y, c x y = c y x
def Safe (G : SimpleGraph V) (c : V → V → ℕ) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → c x y = c x z → c x z = c y z → False
structure Alphabet (K H : Type u) where
  T : Type u
  inhabited : Nonempty T
  G : SimpleGraph T
  Big : Set T → Prop
  avoid : ∀ D : H → Set T, (∀ h, ¬ Big (D h)) → ∃ t, ∀ h, t ∉ D h
  ramsey : ∀ D, Big D → ∀ c : T → T → K, SymmColor c → ∃ m S, S ⊆ D ∧ Mono G c m S
end E595
