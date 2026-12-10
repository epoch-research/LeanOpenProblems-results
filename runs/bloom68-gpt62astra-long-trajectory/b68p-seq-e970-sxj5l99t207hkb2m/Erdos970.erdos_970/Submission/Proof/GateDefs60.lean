import Submission.Proof.ProductRead57

/-! # Joint small-prime tests on a literal product rectangle -/
namespace Erdos970.Research.Gate60
open Finset
noncomputable section
open scoped Classical

/-- How many observations hit every named local obstruction. -/
def joint {α : Type*} (T : Finset α) (H : ℕ → α → Prop) (S : Finset ℕ) : ℕ :=
  (T.filter fun t => ∀ p ∈ S, H p t).card

/-- All three conditions must pass on the same ordered pair. -/
def clean {α : Type*} (T : Finset α) (H : ℕ → α → Prop) (S : Finset ℕ) : Finset α :=
  T.filter fun t => ∀ p ∈ S, ¬ H p t

/-- Product passing fraction for the supplied local densities. -/
def vol (ρ : ℕ → ℝ) (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - ρ p)

/-- The literal three-mask hit at a physical origin `h`. -/
def bad (h : ℤ) (p : ℕ) (z : ℤ × ℤ) : Prop :=
  (p:ℤ) ∣ z.1 ∨ (p:ℤ) ∣ z.2 ∨ (p:ℤ) ∣ h + z.1*z.2

/-- Complement of the passing fraction on a prime field. -/
def rho (h : ℤ) (p : ℕ) : ℝ :=
  if (p:ℤ) ∣ h then 1 - ((p:ℝ)-1)^2/(p:ℝ)^2
  else 1 - ((p:ℝ)-1)*((p:ℝ)-2)/(p:ℝ)^2

/-- Full joint-bad symbols represented canonically by natural pairs. -/
def symbols (h : ℤ) (S : Finset ℕ) (d : ℕ) : Finset (ℕ × ℕ) :=
  (range d ×ˢ range d).filter fun z => ∀ p ∈ S, bad h p (z.1, z.2)

/-- The signed square with axes beginning at one; no zero factors. -/
def box (x : ℕ) : Finset (ℤ × ℤ) := Sheet57.axis x ×ˢ Sheet57.axis x

/-- A physical hit on a specified prime, in ordered-pair coordinates. -/
def graph (x : ℕ) (h : ℤ) (q : ℕ) : Finset (ℤ × ℤ) :=
  (box x).filter fun z => (q:ℤ) ∣ h + z.1*z.2

end
end Erdos970.Research.Gate60
