import Submission.Interfaces

/-! Finite averages for uniform tables. -/

namespace VDW.TableProof

open Finset
open scoped BigOperators Classical

variable {α : Type} [Fintype α] {p : ℕ}

/-- The table bit is true at the distinguished symbol and false at every other symbol. -/
def flip [NeZero p] (j : Fin p) : Bool := decide (j = 0)

/-- Failure indicator of a desired property. -/
noncomputable def loss (P : Prop) : ℝ := if P then 0 else 1

lemma loss_nonneg (P : Prop) : 0 ≤ loss P := by
  by_cases h : P <;> simp [loss, h]

lemma loss_lt_one_iff (P : Prop) : loss P < 1 ↔ P := by
  by_cases h : P <;> simp [loss, h]

/-- Uniform averaging over assignments factors for a product of one-coordinate functions. -/
lemma expect_table_prod (f : α → Fin p → ℝ) :
    (𝔼 a : α → Fin p, ∏ x, f x (a x)) = ∏ x, 𝔼 j, f x j := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [← Fintype.prod_sum f, prod_div_distrib, prod_const, card_univ, Fintype.card_fun,
    Nat.cast_pow]

/-- A single distinguished entry has weight `1/p` in the coordinate average. -/
lemma expect_exception (j₀ : Fin p) (q : ℝ) :
    (𝔼 j : Fin p, if j = j₀ then q else 1) = (q - 1 + p) / p := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  calc
    _ = ∑ j : Fin p, ((if j = j₀ then q - 1 else 0) + 1) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = j₀ <;> simp [h]
    _ = _ := by simp [sum_add_distrib]

/-- The exponential moment of weighted hits is a product of one-coordinate averages. -/
lemma expect_exp_hits (w : α → ℕ) (b : α → Fin p → Bool) (c : Bool) (r : ℝ) :
    (𝔼 a : α → Fin p, Real.exp (r * hits w (fun x ↦ b x (a x)) c)) =
      ∏ x, 𝔼 j, if b x j = c then Real.exp (r * w x) else 1 := by
  calc
    _ = 𝔼 a : α → Fin p, ∏ x, (if b x (a x) = c then Real.exp (r * w x) else 1) := by
      apply expect_congr rfl
      intro a _
      rw [hits, Nat.cast_sum, mul_sum, Real.exp_sum]
      apply prod_congr rfl
      intro x _
      by_cases h : b x (a x) = c <;> simp [h]
    _ = _ := expect_table_prod (fun x j ↦ if b x j = c then Real.exp (r * w x) else 1)

/-- Exponential Markov bound in finite-average form, with a constant shift in the exponent. -/
lemma loss_le_exp_mean {Ω : Type} [Fintype Ω] (P : Ω → Prop) (g : Ω → ℝ) (s : ℝ)
    (h : ∀ a, ¬P a → 0 ≤ s + g a) :
    (𝔼 a, loss (P a)) ≤ Real.exp s * (𝔼 a, Real.exp (g a)) := by
  rw [mul_expect]
  apply expect_le_expect
  intro a _
  rw [← Real.exp_add]
  by_cases ha : P a
  · simpa [loss, ha] using (Real.exp_nonneg (s + g a))
  · simpa [loss, ha] using Real.one_le_exp (h a ha)

end VDW.TableProof
