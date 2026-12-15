import Mathlib

/-!
The finite building blocks. Besides almost flat representation counts, we need
labels such that almost all representations of each target have different pairs
of labels, and even the exceptional multiplicities are bounded.
-/

namespace Erdos66
open Finset

section
variable {G : Type} [AddCommGroup G]

open scoped Classical in
/-- A representation is identified by the first summand. -/
noncomputable def reps (S : Finset G) (t : G) : Finset G := S.filter (fun x ↦ t - x ∈ S)

@[simp] lemma mem_reps {S : Finset G} {t x : G} :
    x ∈ reps S t ↔ x ∈ S ∧ t - x ∈ S := by simp [reps]

noncomputable def fiber (S : Finset G) (c : G → ℕ) (t : G) (i j : ℕ) : Finset G :=
  (reps S t).filter fun x ↦ c x = i ∧ c (t - x) = j

@[simp] lemma mem_fiber {S : Finset G} {c : G → ℕ} {t x : G} {i j : ℕ} :
    x ∈ fiber S c t i j ↔ x ∈ reps S t ∧ c x = i ∧ c (t - x) = j := by simp only [fiber, mem_filter]

open scoped Classical in
noncomputable def bad (S : Finset G) (c : G → ℕ) (t : G) : Finset G :=
  (reps S t).filter fun x ↦ ∃ y ∈ reps S t, y ≠ x ∧ c y = c x ∧ c (t - y) = c (t - x)

lemma mem_bad {S : Finset G} {c : G → ℕ} {t x : G} :
    x ∈ bad S c t ↔ x ∈ reps S t ∧ ∃ y ∈ reps S t, y ≠ x ∧ c y = c x ∧ c (t - y) = c (t - x) := by
  simp only [bad, mem_filter]

structure Regular (S : Finset G) (c : G → ℕ) (g e b : ℕ) : Prop where
  lo : ∀ t, g ≤ #(reps S t) + e
  hi : ∀ t, #(reps S t) ≤ g + e
  exc : ∀ t, #(bad S c t) ≤ b
  mult : ∀ t i j, #(fiber S c t i j) ≤ 2

end
end Erdos66
