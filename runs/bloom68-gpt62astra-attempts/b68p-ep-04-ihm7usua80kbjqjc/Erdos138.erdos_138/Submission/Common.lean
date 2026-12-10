import Mathlib

/-! # Finite words and counts used in the construction -/
namespace E138
open Finset

noncomputable def fiber {k : ℕ} {Z : Type*} (w : Fin k → Z) (z : Z) : Finset (Fin k) := by
  classical exact univ.filter (fun t => w t = z)

noncomputable abbrev freq {k : ℕ} {Z : Type*} (w : Fin k → Z) (z : Z) : ℕ := (fiber w z).card

noncomputable def ct {k : ℕ} (P : Fin k → Prop) : ℕ := by
  classical exact (univ.filter P).card

@[simp] theorem mem_fiber {k : ℕ} {Z : Type*} {w : Fin k → Z} {t : Fin k} {z : Z} : t ∈ fiber w z ↔ w t = z := by classical simp [fiber]

theorem ct_mono {k : ℕ} {P Q : Fin k → Prop} (h : ∀ t, P t → Q t) : ct P ≤ ct Q := by
  classical exact Finset.card_le_card (Finset.monotone_filter_right _ fun i _ => h i)

end E138
