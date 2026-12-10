import Mathlib

/-! Finite rational weight systems for tree copies. -/

open SimpleGraph
open scoped BigOperators
namespace Erdos548.Pack

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]

/-- An injective homomorphism on a set of positions, extended by a fixed default. -/
def Fits (T : SimpleGraph V) (G : SimpleGraph W) (s : Finset V) (z : W) (f : V → W) : Prop :=
  (∀ i, i ∉ s → f i = z) ∧ Set.InjOn f (s : Set V) ∧
    ∀ i ∈ s, ∀ j ∈ s, T.Adj i j → G.Adj (f i) (f j)

def LawOn (T : SimpleGraph V) (G : SimpleGraph W) (s : Finset V) (z : W)
    (m : ℚ) (L : (V → W) → ℚ) : Prop :=
  (∀ f, 0 ≤ L f) ∧ (∀ f, L f ≠ 0 → Fits T G s z f) ∧ (∑ f, L f) = m

/-- In any leaf-extension fiber both the total and one extra atom are paid for. -/
def Cap (z : W) (a : V) (L P : (V → W) → ℚ) : Prop :=
  ∀ f y, (∑ x, L (Function.update f a x)) + L (Function.update f a y) ≤ P (Function.update f a z)

def Coupling (W : Type*) [Fintype W] : Prop := ∀ (h : ℚ) (p q : W → ℚ),
  0 ≤ h → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
  (∀ i, (∑ x, p x) + p i ≤ h) → (∀ j, (∑ y, q y) + q j ≤ h) →
  ∃ J : W → W → ℚ, (∀ i j, 0 ≤ J i j) ∧ (∀ i, J i i = 0) ∧
    (∀ i j, (∑ y, J i y) + J i j ≤ p i) ∧ (∀ i j, (∑ x, J x j) + J i j ≤ q j) ∧
    (∑ x, p x) + (∑ y, q y) - h ≤ ∑ i, ∑ j, J i j

/-- A leaf in the induced tree. -/
def Leaf (T : SimpleGraph V) (s : Finset V) (a : V) : Prop :=
  a ∈ s ∧ ∃! y, y ∈ s ∧ T.Adj a y

/-- Among the two greatest leaves in the fixed order. -/
def Mark [LinearOrder V] (T : SimpleGraph V) (s : Finset V) (a : V) : Prop :=
  Leaf T s a ∧ ∀ b c, Leaf T s b → Leaf T s c → a < b → a < c → b = c

end Erdos548.Pack
