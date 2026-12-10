import FormalConjecturesUtil

/-! Integer point configurations, with convexity tested on ordered quadruples. -/
namespace Erdos107.IntegerPlane

abbrev Pt := ℤ × ℤ

def turn (a b c : Pt) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

def GP (P : Finset Pt) : Prop :=
  Set.InjOn Prod.fst (P : Set Pt) ∧
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a.1 < b.1 → b.1 < c.1 → turn a b c ≠ 0

def Cup (P : Finset Pt) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a.1 < b.1 → b.1 < c.1 → 0 < turn a b c

def Cap (P : Finset Pt) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a.1 < b.1 → b.1 < c.1 → turn a b c < 0

def Gon (P : Finset Pt) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a.1 < b.1 → b.1 < c.1 → c.1 < d.1 →
    0 < turn a b c * turn a b d * turn a c d * turn b c d

def Bounded (P : Finset Pt) (k u d : ℕ) : Prop :=
  ∀ S ⊆ P, (Gon S → S.card ≤ k) ∧ (Cup S → S.card ≤ u) ∧ (Cap S → S.card ≤ d)

end Erdos107.IntegerPlane
