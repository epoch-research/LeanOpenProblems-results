import Mathlib

namespace Flow6
open Finset Real
noncomputable section

/-- Prime logarithm and its ordinary reciprocal (the weight per chosen prime). -/
def ell (p : ℕ) : ℝ := log p
def wt (p : ℕ) : ℝ := (p : ℝ)⁻¹

def upto (x : ℝ) : Finset ℕ := (⌊Real.exp x⌋₊).primesLE

def band (l u : ℝ) : Finset ℕ := (upto u).filter (l < ell ·)

theorem mem_upto {p : ℕ} {x : ℝ} : p ∈ upto x ↔ p.Prime ∧ ell p ≤ x := by
  rw [upto, Nat.mem_primesLE]
  constructor
  · rintro ⟨hh, hp⟩
    exact ⟨hp,(Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).2 ((Nat.le_floor_iff (Real.exp_pos x).le).1 hh)⟩
  · rintro ⟨hp, hh⟩
    exact ⟨(Nat.le_floor_iff (Real.exp_pos x).le).2 ((Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).1 hh), hp⟩

theorem mem_band {l u : ℝ} {p : ℕ} : p ∈ band l u ↔ p.Prime ∧ l < ell p ∧ ell p ≤ u := by
  rw [band, mem_filter, mem_upto]; tauto

def cum (x : ℝ) : ℝ := ∑ p ∈ upto x, ell p * wt p
def MassError (C : ℝ) : Prop := ∀ x ≥ (0:ℝ), |cum x - x| ≤ C

/-- Upper exponent budget/remaining height Y, last log-prime t. -/
def phi (Y t : ℝ) : ℝ := (Y - t)^2 / t

/-- The genuine increasing-prime transition kernel. The equality in the cube constraint
    may be kept since the final product windows use a strict slack. -/
def pair (Y t : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ p ∈ band t Y, wt p * ∑ q ∈ band (ell p) ((Y+ell p)/2),
    wt q * f (Y+ell p+ell q) (ell q)

end
end Flow6
