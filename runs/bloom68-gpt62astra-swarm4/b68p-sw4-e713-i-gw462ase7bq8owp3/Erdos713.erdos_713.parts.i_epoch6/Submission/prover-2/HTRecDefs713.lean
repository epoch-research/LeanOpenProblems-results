import Submission.HTPatchDefs713
import Submission.HeavyTagPeak713

open Finset Filter SimpleGraph
open scoped Classical
namespace HTRec713

noncomputable def patch {V : Type*} [Fintype V] (Γ : SimpleGraph V) (x : V) : Finset V :=
 insert x (Γ.neighborFinset x)

noncomputable def p {V : Type*} [Fintype V] (G Γ : SimpleGraph V) (x y : V) : ℕ :=
 ((G.neighborFinset x) ∩ (patch Γ y)).card

/-- Ordered occurrence of the capacity-obstructing entry. `y` has a competitor `z` in its patch. -/
def Bad {V : Type*} [Fintype V] (k : ℕ) (G Γ : SimpleGraph V) (x y : V) : Prop :=
 G.Adj x y ∧ 8 ≤ p G Γ x y ∧ p G Γ x y ≤ p G Γ y x ∧
 2*(k+2) ≤ 2*p G Γ y x + p G Γ x y ∧
 ∃ z, G.Adj x z ∧ Γ.Adj y z ∧ p G Γ y x ≤ p G Γ z x

/-- Local patch conflict, including equality. -/
def Clashes {V : Type*} [Fintype V] (Γ : SimpleGraph V) (x y : V) : Prop :=
 ¬Disjoint (patch Γ x) (patch Γ y)

abbrev Input (k K M L C : ℕ) (n : ℕ) (G Γ : SimpleGraph (Fin n)) : Prop :=
  (HeavyTag713.graph k).Free G ∧
  (∀ x, ((HTTrain713.hood G x).card : ℝ) ≤ (K:ℝ)*Real.sqrt n) ∧
  (HTTrain713.tail G L : ℝ) ≤ (M:ℝ) * n * Real.sqrt n ∧
  (∀ x, Γ.degree x ≤ C)

/-- Quantified high-level generic sparse bad-root conclusion. -/
abbrev Sparse (k K M L C : ℕ) (ζ : ℝ) : Prop :=
 ∀ᶠ n : ℕ in atTop, ∀ G Γ : SimpleGraph (Fin n), Input k K M L C n G Γ →
  ((HTTrain713.relset (Bad k G Γ)).card : ℝ) ≤ ζ*n*Real.sqrt n

end HTRec713
