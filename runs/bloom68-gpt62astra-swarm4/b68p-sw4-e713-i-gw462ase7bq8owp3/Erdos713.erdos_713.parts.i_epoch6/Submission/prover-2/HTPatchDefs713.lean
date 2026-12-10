import Submission.HTTrain713
open Finset Filter
open scoped Classical
namespace HTTrain713

noncomputable def relset {V : Type*} [Fintype V] (R : V → V → Prop) : Finset (V × V) :=
 univ.filter fun p => R p.1 p.2

noncomputable def hood {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V :=
 univ.filter (G.Adj x)
noncomputable def cd {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) : ℕ :=
 ((hood G x) ∩ (hood G y)).card
noncomputable def tail {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℕ) : ℕ :=
 ∑ p ∈ relset (fun x y => x ≠ y ∧ L ≤ cd G x y), cd G p.1 p.2

def MinPool {V : Type*} (R : V → V → Prop) (X Y : Finset V) (t : ℕ) : Prop :=
 (∀ x ∈ X, t < (Y.filter (R x)).card) ∧ (∀ y ∈ Y, t < (X.filter fun x => R x y).card)

def Link {V : Type*} (R : V → V → Prop) (X Y : Finset V) (t : ℕ) (a b : V) : Prop :=
 a ∈ X ∧ b ∈ Y ∧ ∀ S : Finset V, S.card ≤ t →
 ∃ v ∈ Y, v ∉ S ∧ ∃ w ∈ X, w ∉ S ∧ R a v ∧ R w v ∧ R w b

/-- Conflict relation includes equality and any overlap of the old patches. -/
structure SupportCopy {V : Type*} (b h : ℕ) (R C : V → V → Prop) where
 pt : Place b h → V
 sep : ∀ ⦃x y⦄, x ≠ y → ¬C (pt x) (pt y)
 edge : ∀ (l : Row b h) (r : Col b h), step l.val r.val → R (pt l.val) (pt r.val)

end HTTrain713
