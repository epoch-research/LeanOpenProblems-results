import FormalConjecturesUtil

/-! # Normalized statistics for the fixed-cap argument -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Cap713.Stats

variable {n : ℕ}

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

/-- Common neighbors, including the literal diagonal intersection. -/
def pool (G : Graph n) (p q : Fin n) := G.neighborFinset p ∩ G.neighborFinset q
/-- Codegrees, set to zero on the diagonal for the ordered-pair statistics. -/
def code (G : Graph n) (p q : Fin n) := if p = q then 0 else (pool G p q).card

def avg1 (f : Fin n → ℝ) : ℝ := (∑ x, f x) / n
def avg2 (f : Fin n → Fin n → ℝ) : ℝ := (∑ x, ∑ y, f x y) / (n : ℝ)^2

def diam (t n : ℕ) : ℝ := Real.sqrt ((t : ℝ) * n)

def wd (G : Graph n) (P : ℕ → Prop) : ℝ := avg2 fun x y ↦ if P (code G x y) then (code G x y : ℝ) else 0

def high (t : ℕ) (G : Graph n) := wd G (t + 2 ≤ ·)
def low (G : Graph n) := wd G (· ≤ 2)
def reg (t : ℕ) (G : Graph n) (x y : Fin n) : Prop := code G x y = t ∨ code G x y = t+1

def deficit (t : ℕ) (G : Graph n) := avg2 fun x y ↦ ((t - code G x y : ℕ) : ℝ)
def surplusOne (t : ℕ) (G : Graph n) := avg2 fun x y ↦ if code G x y = t+1 then 1 else 0
def bad (t : ℕ) (G : Graph n) := avg2 fun x y ↦ if reg t G x y then 0 else 1

def wedge (t : ℕ) (G : Graph n) (f : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  avg2 fun p q ↦ if reg t G p q then (∑ l ∈ pool G p q, f p q l) / t else 0

def IsOpen (G : Graph n) (p q r : Fin n) : Prop := r ≠ p ∧ r ≠ q ∧
  ¬ pool G p r ⊆ pool G p q ∧ ¬ pool G q r ⊆ pool G p q

def openMass (t : ℕ) (G : Graph n) := wedge t G fun p q l ↦
  (((G.neighborFinset l).filter (IsOpen G p q)).card : ℝ) / G.degree l

def sees (G : Graph n) (x y u : Fin n) : Prop := 2 ≤ ((pool G x y) ∩ G.neighborFinset u).card

def GoodHelpers (G : Graph n) (x a b : Fin n) : Prop :=
  a ≠ x ∧ b ≠ x ∧ a ≠ b ∧ Real.sqrt n ≤ (code G x a : ℝ) ∧ Real.sqrt n ≤ (code G x b : ℝ)

def helperMass (t : ℕ) (G : Graph n) (a b : Fin n → Fin n) := avg2 fun x y ↦
  if code G x y = t+1 ∧ GoodHelpers G x (a x) (b x) ∧ sees G x y (a x) ∧ sees G x y (b x) then 1 else 0

def symmCount (G : Graph n) (l m : Fin n) := (G.neighborFinset l \ G.neighborFinset m).card + (G.neighborFinset m \ G.neighborFinset l).card

def dist (t : ℕ) (G : Graph n) (l m : Fin n) := (symmCount G l m : ℝ) / diam t n

def distMass (t : ℕ) (G : Graph n) := wedge t G fun p q l ↦
  (∑ m ∈ pool G p q, min 1 (dist t G l m)) / code G p q

def rowReg (t : ℕ) (G : Graph n) (l : Fin n) : ℝ :=
  (∑ p ∈ G.neighborFinset l, ∑ q ∈ G.neighborFinset l, if reg t G p q then (1:ℝ) else 0) / (diam t n)^2

def varDeg (t : ℕ) (G : Graph n) := (∑ l, ((G.degree l : ℝ) - diam t n)^2) / (n:ℝ)^2

def largeDeg (t : ℕ) (G : Graph n) :=
  (∑ l, if 2 * diam t n < (G.degree l : ℝ) then (G.degree l : ℝ)^2 else 0) / (n:ℝ)^2

def edgeRatio (G : Graph n) := 2 * (G.edgeFinset.card : ℝ) / (n:ℝ)^(3/2:ℝ)

end Cap713.Stats
