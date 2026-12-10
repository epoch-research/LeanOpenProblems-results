import Mathlib

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def nb (G : SimpleGraph V) (x : V) : Finset V := G.neighborFinset x
def co (G : SimpleGraph V) (x y : V) : Finset V := nb G x ∩ nb G y
def cd (G : SimpleGraph V) (x y : V) : ℕ := (co G x y).card
def mass (G : SimpleGraph V) : ℕ := ∑ x, (nb G x).card
@[simp] theorem mem_nb (G : SimpleGraph V) (x y : V) : y ∈ nb G x ↔ G.Adj x y := by simp [nb]
@[simp] theorem mem_co (G : SimpleGraph V) (x y z : V) : z ∈ co G x y ↔ G.Adj x z ∧ G.Adj y z := by simp [co]
theorem co_comm (G : SimpleGraph V) (x y : V) : co G x y = co G y x := inter_comm _ _
theorem cd_comm (G : SimpleGraph V) (x y : V) : cd G x y = cd G y x := congrArg Finset.card (co_comm G x y)
theorem mass_eq (G : SimpleGraph V) : mass G = 2 * G.edgeFinset.card := by simpa [mass, nb] using G.sum_degrees_eq_twice_card_edges

def hi (G : SimpleGraph V) (L : ℕ) (x z : V) : Prop := x ≠ z ∧ L ≤ cd G x z
def mates (G : SimpleGraph V) (L : ℕ) (x v : V) : Finset V := (nb G v).filter (hi G L x)
def h (G : SimpleGraph V) (L : ℕ) (x v : V) : ℕ := (mates G L x v).card
def heavySum (G : SimpleGraph V) (L : ℕ) : ℕ := ∑ x, ∑ z, if hi G L x z then cd G x z else 0
/-- Ordered squares, both diagonal pairs distinct and of codegree below L. -/
def lowSquares (G : SimpleGraph V) (L : ℕ) : ℕ := ∑ x, ∑ z, if x ≠ z ∧ cd G x z < L then ∑ v ∈ co G x z, ((co G x z).filter (fun w ↦ w ≠ v ∧ cd G v w < L)).card else 0

def weightOf (f : V → V → ℕ) : ℕ := ∑ a, ∑ b, f a b
/-- Weighted bad pairs on a shore, with the diagonal excluded. -/
def badMass (G : SimpleGraph V) (U : Finset V) (p : V → V → Prop) : ℕ := ∑ v ∈ U, ∑ w ∈ U, if v ≠ w ∧ p v w then cd G v w else 0

def strong (G : SimpleGraph V) (L r : ℕ) (x y : V) : Prop := 2*r-2 ≤ (mates G L x y ∪ mates G L y x).card
def good (G : SimpleGraph V) (L r s : ℕ) : Finset V := univ.filter fun x ↦ s ≤ ((nb G x).filter (strong G L r x)).card

def rich (G : SimpleGraph V) (U : Finset V) (b k : ℕ) (S : Finset V) : Prop :=
 ∀ T ∈ S.powersetCard k, b ≤ (U.filter (fun y ↦ ∀ x ∈ T, G.Adj x y)).card

def raiseWt (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (x v : V) : ℝ :=
  max ((Real.sqrt (1+h G L x v))⁻¹) (if v ∈ U then (Real.sqrt r)⁻¹ else 0)

def restrict (G : SimpleGraph V) (U : Finset V) : SimpleGraph V :=
  {Adj := fun x y ↦ G.Adj x y ∧ x ∈ U ∧ y ∈ U
   symm := ⟨fun _ _ a ↦ ⟨a.1.symm, a.2.2,a.2.1⟩⟩
   loopless := ⟨fun _ a ↦ G.loopless.irrefl _ a.1⟩}

def liftG (D : SimpleGraph V) (r : ℕ) : SimpleGraph (V × Fin r) := D.comap Prod.fst
end
end Inv713
