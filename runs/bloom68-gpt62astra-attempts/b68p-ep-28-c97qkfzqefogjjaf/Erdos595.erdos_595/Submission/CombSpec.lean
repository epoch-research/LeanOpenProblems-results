import FormalConjecturesUtil

/-! # Splitting families and homogeneous ternary stars -/

namespace Erdos595Proof
universe u

/-- A tree of leaves in which a comb with any prescribed sequence of splitting levels
can be chosen end-homogeneous for a table on pairs. -/
structure Comb (L K : Type u) [LinearOrder L] where
  X : Type u
  split : L → X → X → Prop
  sep : ∀ {i x y}, split i x y → x ≠ y
  uniq : ∀ {i j x y}, split i x y → split j x y → i = j
  trans : ∀ {i j x y z}, i < j → split i x y → split j y z → split i x z
  realize : ∀ f : X → X → K, ∃ (x : L → X) (z : X),
    (∀ i, split i (x i) z) ∧
    (∀ ⦃i j⦄, i < j → split i (x i) (x j) ∧ f (x i) (x j) = f (x i) z)

/-- Existence at a fixed universe, uniformly over well-ordered levels and table types. -/
def HasCombs : Prop := ∀ (L K : Type u) [LinearOrder L] [WellFoundedLT L], Nonempty (Comb L K)

/-- An ordered ternary relation with a pair-homogeneous induced star for every
list assignment. Only strictly increasing arguments of the relation are used. -/
def StarProperty {I : Type u} [LinearOrder I] (T : I → I → I → Prop) : Prop :=
  ∀ d : I → I → Set ℕ, ∃ (a : I) (S : Set I) (P : Set ℕ),
    ¬ S.Countable ∧ (∀ b ∈ S, a < b ∧ d a b = P) ∧
    (∀ b ∈ S, ∀ c ∈ S, b < c → T a b c ∧ d b c = P) ∧
    (∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, b < c → c < e → ¬ T b c e)

end Erdos595Proof
