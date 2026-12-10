import Mathlib
namespace PC
open Finset
variable {k : ℕ} {H : Type*} [DecidableEq H]
def idxs (w : Fin k → H) (h : H) := univ.filter fun j => w j = h

def IsRow {K : ℕ} (w : Fin k → H) (v : Fin k → Fin (K+1)) (M : ℕ) : Prop :=
  ∀ h : H, ∃ b c : ℤ, ∀ r : Fin (idxs w h).card,
    ((v ((idxs w h).orderEmbOfFin rfl r)).val : ℤ) = (M : ℤ)*(r.val : ℤ)^2+b*r.val+c

def digit (B n i : ℕ) := n / B^i % B

def hash (B R t n : ℕ) : ℕ := ∑ i ∈ range t, R^i * digit B n i

def energy (B t n : ℕ) : ℕ := ∑ i ∈ range t, (digit B n i)^2
end PC
