import FormalConjecturesUtil

/-! Types and interfaces for the two sparse-table refinements in the large-radix proof. -/
namespace Erdos138.TagFine
open Finset
universe u v
variable {A : Type u} {T : Type v}

structure Test (A : Type u) where
  s : Finset ℕ
  key : ℕ → A
  flag : ℕ → Bool

noncomputable def Test.matches (h : Test A) (f : A → Bool) : ℕ := by
  classical exact (h.s.filter fun i => f (h.key i) = h.flag i).card
noncomputable def Test.flips (h : Test A) (f : A → Bool) : ℕ := by
  classical exact (h.s.filter fun i => f (h.key i) = true).card

def Test.two (h : Test A) : Prop :=
  open scoped Classical in ∀ a : A, (h.s.filter fun i => h.key i = a).card ≤ 2

def JointTable : Prop := ∀ {A : Type u} {I J : Type*} (R : ℕ) (_hR : 2 ≤ R)
  (localTests : I → Test A) (globals : J → Test A) (ss : Finset I) (tt : Finset J) (u : ℝ),
  (∀ i ∈ ss, (localTests i).two) → (∀ j ∈ tt, (globals j).two) →
  ((∑ i ∈ ss, Real.exp (-((localTests i).s.card : ℝ) / (8*R))) +
   (∑ j ∈ tt, (2:ℝ)^((globals j).s.card) / (R:ℝ)^(u/2))) < 1 →
  ∃ F : A → Bool,
  (∀ i ∈ ss, ((localTests i).s.card : ℝ) / (8*R) ≤ (localTests i).matches F) ∧
  (∀ j ∈ tt, ((globals j).flips F:ℝ) < u)

noncomputable def fiber (k : ℕ) (w : ℕ → T) (t : T) : Finset ℕ := by
  classical exact (range k).filter fun i => w i = t

structure QuadPath (k : ℕ) (w : ℕ → T) (qval : ℕ → ℤ) (X : ℕ) where
  A : ℕ
  Apos : 0 < A
  Abound : A ≤ X
  enum : ∀ t : T, ∃ s g : ℕ, ∃ d e : ℤ,
    |d| ≤ 2*(X:ℤ) ∧ |e| ≤ X ∧ 0 < g ∧
    fiber k w t = (range (fiber k w t).card).image (fun j => s+g*j) ∧
    ∀ j < (fiber k w t).card, qval (s+g*j) = (A:ℤ)*j^2 + d*j + e

noncomputable def bitcount (k : ℕ) (word : ℕ → Bool) (b : Bool) : ℕ := by
  classical exact ((range k).filter fun i => word i = b).card

end Erdos138.TagFine
