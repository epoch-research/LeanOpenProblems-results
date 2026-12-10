import Submission.Base
namespace E184
/-- Simple paths with constrained interior and a length bound. -/
def ShortLink (e : Edges) (allow : Nodes) (x y d : ℕ) : Prop :=
  ∃ p : List ℕ, p.Nodup ∧ p.head? = some x ∧ p.getLast? = some y ∧
    p.length ≤ d + 1 ∧ p.toFinset ⊆ insert x (insert y allow) ∧ pedges p ⊆ e

def Routes (v : Nodes) (e : Edges) (allow : Nodes) (t d : ℕ) : Prop :=
  ∀ ⦃x⦄, x ∈ v → ∀ ⦃y⦄, y ∈ v → ∀ ban : Nodes, ban.card ≤ t →
    ∀ gone : Edges, (∀ z ∈ v, (nbrs v gone z).card ≤ t) →
      ShortLink (e \ gone) (allow \ ban) x y d

structure RankCert (v : Nodes) (e : Edges) (m D x : ℕ) where
  rk : ℕ → ℕ
  bounded : ∀ y ∈ v, rk y ≤ D
  seed : ∀ y ∈ v, rk y ≤ 1 ↔ s(x,y) ∈ e
  pred : ℕ → Nodes
  inside : ∀ y ∈ v, pred y ⊆ v
  nbr : ∀ y ∈ v, ∀ z ∈ pred y, s(y,z) ∈ e
  neq : ∀ y ∈ v, x ∉ pred y
  enough : ∀ y ∈ v, m ≤ (pred y).card
  lower : ∀ y ∈ v, 1 < rk y → ∀ z ∈ pred y, rk z < rk y

def NoBiclique (v : Nodes) (e : Edges) (t : ℕ) : Prop :=
  ∀ a ⊆ v, ∀ b ⊆ v, a.card = t → b.card = t → Disjoint a b →
    ∃ x ∈ a, ∃ y ∈ b, s(x,y) ∉ e
end E184
