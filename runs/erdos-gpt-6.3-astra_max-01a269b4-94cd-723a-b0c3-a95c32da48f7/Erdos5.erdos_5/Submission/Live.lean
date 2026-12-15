import Submission.SieveMass

/-!
# Sets of shifts surviving small-prime tests
-/

open Finset Real

namespace Erdos5.Sift

/-- Primes through `z`. -/
def small (z : ℕ) := (range (z+1)).filter Nat.Prime

lemma mem_small {p z : ℕ} : p ∈ small z ↔ p.Prime ∧ p ≤ z := by
  simp [small, and_comm]

/-- The fraction of residues surviving through `z`. -/
noncomputable def den (z : ℕ) : ℝ := ∏ p ∈ small z, (1 - 1 / (p : ℝ))

lemma den_pos (z : ℕ) : 0 < den z := by
  refine prod_pos fun p hp => sub_pos.mpr ?_
  have h := (mem_small.mp hp).1
  exact (div_lt_one (Nat.cast_pos.mpr h.pos)).mpr (by exact_mod_cast h.one_lt)

/-- Surviving shifts for a translate `u`. -/
def live (S : Finset ℕ) (u z : ℕ) :=
  S.filter fun h => ∀ p ∈ small z, ¬ p ∣ u + h

/-- Integers in a real dyadic segment, with the right endpoint included. -/
noncomputable def segment (a b y : ℝ) : Finset ℕ :=
  Ioc (⌊a*y⌋₊) (⌊b*y⌋₊)

lemma mem_segment {a b y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) {n : ℕ} :
    n ∈ segment a b y ↔ a*y < n ∧ (n : ℝ) ≤ b*y := by
  by_cases hb : 0 ≤ b*y
  · rw [segment, mem_Ioc, Nat.floor_lt (mul_nonneg ha hy), Nat.le_floor_iff hb]
  · have hz := Nat.floor_eq_zero.mpr (show b*y < 1 by linarith)
    simp only [segment, mem_Ioc, hz, Nat.le_zero]
    constructor
    · rintro ⟨h, rfl⟩; omega
    · intro h; exact (hb ((Nat.cast_nonneg n).trans h.2)).elim

/-- The `z`-smooth integers in `S`, with prime factors at most `z`. -/
def smooth (S : Finset ℕ) (z : ℕ) := S.filter (· ∈ Nat.smoothNumbers (z+1))

end Erdos5.Sift
