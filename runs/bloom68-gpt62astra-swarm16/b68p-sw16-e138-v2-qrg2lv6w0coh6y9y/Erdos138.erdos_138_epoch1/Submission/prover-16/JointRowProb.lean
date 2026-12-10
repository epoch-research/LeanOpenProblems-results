import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Uniform probability of an event in two finite rows

`prob_prod_eq` counts a joint event by averaging its sections. In particular, bounds on
sections over good first coordinates give bounds on the raw event (`prob_le_of_good_sections`)
or on failure of joint goodness (`prob_not_and_le`). The additive bounds assume `0 ≤ b`:
if there are no good first coordinates, a section bound of `b` holds vacuously even for
negative `b`. The weighted version `prob_le_bad_add_good_mul` needs no sign assumption.
-/

namespace Erdos138.JointRowProb

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Uniform finite probability, with the same counting definition as `RowCondition.prob`. -/
noncomputable def prob (E : α → Prop) : ℝ := by
  classical
  exact ((univ.filter E).card : ℝ) / Fintype.card α

/-- Rewrite using any decidability instance for the event. -/
theorem prob_eq_card (E : α → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / Fintype.card α := by
  unfold prob
  congr

theorem prob_nonneg (E : α → Prop) : 0 ≤ prob E :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prob_le_one (E : α → Prop) : prob E ≤ 1 := by
  classical
  rw [prob_eq_card]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast univ.card_filter_le E

@[simp] theorem prob_false : prob (fun _ : α => False) = 0 := by simp [prob]

@[simp] theorem prob_true [Nonempty α] : prob (fun _ : α => True) = 1 := by simp [prob]

/-- Complement rule on a nonempty finite space. -/
theorem prob_compl [Nonempty α] (E : α → Prop) : prob (fun x => ¬ E x) = 1 - prob E := by
  classical
  apply eq_sub_of_add_eq
  rw [add_comm, prob_eq_card E, prob_eq_card, ← add_div, ← Nat.cast_add,
    card_filter_add_card_filter_not, card_univ]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The average of the indicator of an event. -/
theorem prob_eq_sum_ite (E : α → Prop) [DecidablePred E] :
    prob E = (∑ x, if E x then (1 : ℝ) else 0) / Fintype.card α := by
  rw [prob_eq_card E, natCast_card_filter]

/-- Count a joint event by averaging its section probabilities. No nonemptiness is needed. -/
theorem prob_prod_eq (E : α × β → Prop) :
    prob E = (∑ x : α, prob (fun y : β => E (x, y))) / Fintype.card α := by
  classical
  simp only [prob_eq_sum_ite, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div, div_div, mul_comm (Fintype.card β : ℝ) (Fintype.card α)]

/-- Section-wise upper bounds may be averaged, even if they vary with the first coordinate. -/
theorem prob_prod_le_avg (E : α × β → Prop) (f : α → ℝ)
    (hf : ∀ x, prob (fun y => E (x, y)) ≤ f x) :
    prob E ≤ (∑ x, f x) / Fintype.card α := by
  rw [prob_prod_eq]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => hf x) (Nat.cast_nonneg _)

/-- A constant section bound suffices on a nonempty space of first coordinates. -/
theorem prob_le_of_sections [Nonempty α] (E : α × β → Prop) {b : ℝ}
    (hE : ∀ x, prob (fun y => E (x, y)) ≤ b) : prob E ≤ b := by
  simpa [nsmul_eq_mul, mul_div_cancel_left₀, Nat.cast_ne_zero.mpr Fintype.card_ne_zero] using
    prob_prod_le_avg E (fun _ => b) hE

/-- Separate bounds on good and bad rows are weighted by the masses of the two sets of rows. -/
theorem prob_le_weighted_of_sections (A : α → Prop) (E : α × β → Prop) {b c : ℝ}
    (hgood : ∀ x, A x → prob (fun y => E (x, y)) ≤ b)
    (hbad : ∀ x, ¬ A x → prob (fun y => E (x, y)) ≤ c) :
    prob E ≤ prob A * b + prob (fun x => ¬ A x) * c := by
  classical
  calc
    prob E ≤ (∑ x, if A x then b else c) / Fintype.card α := by
      apply prob_prod_le_avg
      intro x
      by_cases hx : A x
      · simpa [hx] using hgood x hx
      · simpa [hx] using hbad x hx
    _ = _ := by simp [sum_ite, prob_eq_card, nsmul_eq_mul, add_div, mul_div_right_comm]

/-- On bad rows we only use that an event has probability at most one. -/
theorem prob_le_bad_add_good_mul (A : α → Prop) (E : α × β → Prop) {b : ℝ}
    (hE : ∀ x, A x → prob (fun y => E (x, y)) ≤ b) :
    prob E ≤ prob (fun x => ¬ A x) + prob A * b := by
  simpa only [mul_one, add_comm] using
    prob_le_weighted_of_sections A E hE (fun _ _ => prob_le_one _)

/-- Raw joint event bound from a first-row failure bound and conditional section bounds. -/
theorem prob_le_of_good_sections (A : α → Prop) (E : α × β → Prop) {a b : ℝ}
    (hA : prob (fun x => ¬ A x) ≤ a) (hE : ∀ x, A x → prob (fun y => E (x, y)) ≤ b)
    (hb : 0 ≤ b) : prob E ≤ a + b :=
  (prob_le_bad_add_good_mul A E hE).trans (add_le_add hA (mul_le_of_le_one_left hb (prob_le_one A)))

/-- If the joint event itself is restricted to good rows, there is no bad-row cost. -/
theorem prob_and_le_of_good_sections (A : α → Prop) (E : α × β → Prop) {b : ℝ}
    (hE : ∀ x, A x → prob (fun y => E (x, y)) ≤ b) :
    prob (fun z : α × β => A z.1 ∧ E z) ≤ prob A * b := by
  simpa only [mul_zero, add_zero] using
    prob_le_weighted_of_sections A (fun z => A z.1 ∧ E z) (b := b) (c := 0)
      (fun x hx => by simpa [hx] using hE x hx) (fun x hx => by simp [hx])

/-- If the raw event already implies first-row goodness, its probability is at most `b`. -/
theorem prob_le_of_good_sections_of_imp (A : α → Prop) (E : α × β → Prop) {b : ℝ}
    (hEA : ∀ z, E z → A z.1) (hE : ∀ x, A x → prob (fun y => E (x, y)) ≤ b)
    (hb : 0 ≤ b) : prob E ≤ b := by
  have heq : (fun z : α × β => A z.1 ∧ E z) = E :=
    funext fun z => propext ⟨And.right, fun hz => ⟨hEA z hz, hz⟩⟩
  have h := prob_and_le_of_good_sections A E hE
  rw [heq] at h
  exact h.trans (mul_le_of_le_one_left hb (prob_le_one A))

/-- Failure of joint goodness costs at most the sum of the two failure bounds. -/
theorem prob_not_and_le (A : α → Prop) (B : α → β → Prop) {a b : ℝ}
    (hA : prob (fun x => ¬ A x) ≤ a) (hB : ∀ x, A x → prob (fun y => ¬ B x y) ≤ b)
    (hb : 0 ≤ b) : prob (fun z : α × β => ¬ (A z.1 ∧ B z.1 z.2)) ≤ a + b := by
  apply prob_le_of_good_sections A _ hA _ hb
  intro x hx
  simpa [hx] using hB x hx

/-- A single good row already forces the conditional failure bound to be nonnegative. -/
theorem prob_not_and_le_of_exists (A : α → Prop) (B : α → β → Prop) {a b : ℝ}
    (hA : prob (fun x => ¬ A x) ≤ a) (hB : ∀ x, A x → prob (fun y => ¬ B x y) ≤ b)
    (hex : ∃ x, A x) : prob (fun z : α × β => ¬ (A z.1 ∧ B z.1 z.2)) ≤ a + b := by
  obtain ⟨x, hx⟩ := hex
  exact prob_not_and_le A B hA hB ((prob_nonneg _).trans (hB x hx))

/-- A first-row failure bound strictly below one suffices without an explicit `0 ≤ b`. -/
theorem prob_not_and_le_of_lt_one [Nonempty α] (A : α → Prop) (B : α → β → Prop) {a b : ℝ}
    (hA : prob (fun x => ¬ A x) ≤ a) (hB : ∀ x, A x → prob (fun y => ¬ B x y) ≤ b)
    (ha : a < 1) : prob (fun z : α × β => ¬ (A z.1 ∧ B z.1 z.2)) ≤ a + b := by
  apply prob_not_and_le_of_exists A B hA hB
  by_contra hex
  have hall : ∀ x, ¬ A x := fun x hx => hex ⟨x, hx⟩
  simpa [hall] using hA.trans_lt ha

/-- High-probability form, directly usable as a lower bound on the mass of the good row pairs. -/
theorem one_sub_add_le_prob_and [Nonempty α] [Nonempty β] (A : α → Prop) (B : α → β → Prop)
    {a b : ℝ} (hA : prob (fun x => ¬ A x) ≤ a) (hB : ∀ x, A x → prob (fun y => ¬ B x y) ≤ b)
    (hb : 0 ≤ b) : 1 - (a + b) ≤ prob (fun z : α × β => A z.1 ∧ B z.1 z.2) := by
  apply sub_le_comm.mp
  rw [← prob_compl]
  exact prob_not_and_le A B hA hB hb

end Erdos138.JointRowProb
