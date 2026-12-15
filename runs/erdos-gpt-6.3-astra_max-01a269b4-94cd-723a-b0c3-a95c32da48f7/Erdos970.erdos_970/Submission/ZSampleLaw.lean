import Submission.Base

/-!
# Finite independent sampling

All averages are finite sums over the powerset. We need the probability of
including a prescribed subset, and an exponential moment to discard samples
with too many elements. In the latter application the quantity being averaged
can have either sign.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.Sample
open Finset Real

/-- Weight of picking exactly `U` from `P`, independently with chances `p q`. -/
def law (P : Finset ℕ) (p : ℕ → ℝ) (U : Finset ℕ) : ℝ :=
  (∏ q ∈ U, p q) * ∏ q ∈ P \ U, (1 - p q)

variable {P B : Finset ℕ} {p : ℕ → ℝ}

private lemma law_nonneg (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1) (U : Finset ℕ) :
    0 ≤ law P p U :=
  mul_nonneg (prod_nonneg fun q _ ↦ (hp q).1)
    (prod_nonneg fun q _ ↦ sub_nonneg.mpr (hp q).2)

private lemma law_sum (P : Finset ℕ) (p : ℕ → ℝ) :
    ∑ U ∈ P.powerset, law P p U = 1 := by
  unfold law
  rw [← prod_add]
  simp

/-- To insist that `B` is included, give weight zero to omitting any of
its elements in the product expansion. -/
lemma law_supersets (hB : B ⊆ P) (p : ℕ → ℝ) :
    ∑ U ∈ P.powerset with B ⊆ U, law P p U = ∏ q ∈ B, p q := by
  calc
    _ = ∏ q ∈ P, (p q + if q ∈ B then 0 else 1 - p q) := by
      rw [sum_filter, prod_add]
      refine sum_congr rfl fun U _ ↦ ?_
      by_cases h : B ⊆ U
      · rw [if_pos h, law]
        congr 1
        exact prod_congr rfl fun q hq ↦
          (if_neg (show q ∉ B from fun h' ↦ (mem_sdiff.mp hq).2 (h h'))).symm
      · obtain ⟨q, hq, hq'⟩ := Finset.not_subset.mp h
        rw [if_neg h, prod_eq_zero (mem_sdiff.mpr ⟨hB hq, hq'⟩) (by simp [hq]), mul_zero]
    _ = ∏ q ∈ P, (if q ∈ B then p q else 1) := by
      refine prod_congr rfl fun q _ ↦ ?_
      split <;> ring
    _ = _ := by rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hB]

/-- The moment generating function at 1 factors into local factors.
Using `exp` instead of `2` as the base avoids rounding a real cutoff. -/
private lemma law_exp_card (P : Finset ℕ) (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1) :
    ∑ U ∈ P.powerset, law P p U * exp (U.card : ℝ) ≤
      exp ((exp 1 - 1) * ∑ q ∈ P, p q) := by
  calc
    _ = ∏ q ∈ P, (p q * exp 1 + (1 - p q)) := by
      rw [prod_add]
      refine sum_congr rfl fun U _ ↦ ?_
      rw [law, prod_mul_distrib, prod_const, ← exp_nat_mul, mul_one]
      ring
    _ = ∏ q ∈ P, (1 + (exp 1 - 1) * p q) := prod_congr rfl fun q _ ↦ by ring
    _ ≤ _ := by
      rw [mul_sum]
      exact Real.prod_one_add_le_exp_sum P fun q ↦
        mul_nonneg (sub_nonneg.mpr (Real.one_le_exp zero_le_one)) (hp q).1

/-- A response bounded above by `V` loses at most `V * exp (-L)` on
restricting to sets of size at most `D`. We absorb the loss directly in a
pointwise majorant rather than introducing a conditional probability. -/
lemma exists_small {Y : Finset ℕ → ℝ} {A V D L : ℝ}
    (hp : ∀ q, 0 ≤ p q ∧ p q ≤ 1) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hY : ∀ U ∈ P.powerset, Y U ≤ V)
    (hD : (exp 1 - 1) * (∑ q ∈ P, p q) + L ≤ D)
    (havg : A + V * exp (-L) < ∑ U ∈ P.powerset, law P p U * Y U) :
    ∃ U ∈ P.powerset, (U.card : ℝ) ≤ D ∧ A ≤ Y U := by
  by_contra! h
  apply havg.not_ge
  calc
    _ ≤ ∑ U ∈ P.powerset, (law P p U * A +
          (V * exp (-D)) * (law P p U * exp (U.card : ℝ))) := by
      refine sum_le_sum fun U hU ↦ ?_
      calc
        _ ≤ law P p U * (A + V * exp (-D + (U.card : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (law_nonneg hp U)
          by_cases hs : (U.card : ℝ) ≤ D
          · exact (h U hU hs).le.trans (le_add_of_nonneg_right (by positivity))
          · have he := Real.one_le_exp (show 0 ≤ -D + (U.card : ℝ) by linarith)
            exact (hY U hU).trans ((le_mul_of_one_le_right hV he).trans
              (le_add_of_nonneg_left hA))
        _ = _ := by rw [exp_add]; ring
    _ = A + (V * exp (-D)) * (∑ U ∈ P.powerset, law P p U * exp (U.card : ℝ)) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, law_sum, one_mul]
    _ ≤ A + (V * exp (-D)) * exp ((exp 1 - 1) * ∑ q ∈ P, p q) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (law_exp_card P hp) (by positivity))
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith only [hD])) hV)

end E970.Zip.Sample
