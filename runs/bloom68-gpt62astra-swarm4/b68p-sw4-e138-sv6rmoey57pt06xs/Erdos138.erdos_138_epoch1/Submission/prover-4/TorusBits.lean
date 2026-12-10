import FormalConjecturesUtil

/-! # Finite tables of random bits -/

namespace Torus138

open Finset

noncomputable section

variable {I : Type*}

/-- Weight of the table with marked set `r` among the entries in `S`. -/
def bitWeight (p : ℝ) (S r : Finset I) : ℝ := p ^ r.card * (1-p) ^ (S.card - r.card)

/-- Probability of a condition on a finite table of independent Bernoulli bits. -/
def bitProb (p : ℝ) (S : Finset I) (bad : Finset I → Prop) : ℝ := by
  classical exact ∑ r ∈ S.powerset, if bad r then bitWeight p S r else 0

/-- Distinct table keys seen in an ordered word. -/
def wordKeys {k : ℕ} (w : Fin k → I) : Finset I := by classical exact univ.image w

/-- Count of the times satisfying a predicate. -/
def visits {k : ℕ} (P : Fin k → Prop) : ℕ := by classical exact (univ.filter P).card

/-- The condition that the two kinds of visits each number at least a quarter of the word. -/
def Balanced {k : ℕ} (P : Fin k → Prop) : Prop := k ≤ 4 * visits P ∧ k ≤ 4 * visits (fun t => ¬P t)

/-- Flipping the baseline according to the marked keys makes the word constant. -/
def MonoFlip {k : ℕ} (w : Fin k → I) (P : Fin k → Prop) (r : Finset I) : Prop :=
  (∀ t, w t ∈ r ↔ P t) ∨ (∀ t, w t ∈ r ↔ ¬P t)

@[simp] theorem mem_wordKeys {k : ℕ} {w : Fin k → I} {x : I} : x ∈ wordKeys w ↔ ∃ t, w t = x := by
  classical simp [wordKeys]

@[simp] theorem mem_wordKeys_apply {k : ℕ} (w : Fin k → I) (t : Fin k) : w t ∈ wordKeys w :=
  mem_wordKeys.mpr ⟨t, rfl⟩

theorem card_wordKeys {k : ℕ} (w : Fin k → I) : (wordKeys w).card ≤ k := by
  classical exact card_image_le.trans_eq (by simp)

end

end Torus138
