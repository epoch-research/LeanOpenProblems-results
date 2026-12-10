import Mathlib

/-! Hard clipping on integer inputs, and a weighted tail bound for four-factor products. -/

namespace E773.Clip10

open Finset
open scoped BigOperators

/-- Keep values of norm at most `B`, and set all larger values to zero. -/
noncomputable def clip (B : ℝ) (v : ℤ → ℂ) (z : ℤ) : ℂ :=
  if ‖v z‖ ≤ B then v z else 0

@[simp] theorem clip_of_norm_le {B : ℝ} {v : ℤ → ℂ} {z : ℤ} (h : ‖v z‖ ≤ B) :
    clip B v z = v z := if_pos h

@[simp] theorem clip_of_lt_norm {B : ℝ} {v : ℤ → ℂ} {z : ℤ} (h : B < ‖v z‖) :
    clip B v z = 0 := if_neg h.not_ge

@[simp] theorem clip_eq_zero_of_eq_zero {B : ℝ} {v : ℤ → ℂ} {z : ℤ} (h : v z = 0) :
    clip B v z = 0 := by simp [clip, h]

theorem support_clip_subset (B : ℝ) (v : ℤ → ℂ) :
    Function.support (clip B v) ⊆ Function.support v :=
  fun _ hz h => hz (clip_eq_zero_of_eq_zero h)

theorem norm_clip_le_self (B : ℝ) (v : ℤ → ℂ) (z : ℤ) : ‖clip B v z‖ ≤ ‖v z‖ := by
  by_cases h : ‖v z‖ ≤ B <;> simp [clip, h]

theorem norm_clip_le {B : ℝ} (hB : 0 ≤ B) (v : ℤ → ℂ) (z : ℤ) : ‖clip B v z‖ ≤ B := by
  by_cases h : ‖v z‖ ≤ B <;> simp [clip, h, hB]

theorem norm_sub_clip_le_sq_div {B : ℝ} (hB : 0 < B) (v : ℤ → ℂ) (z : ℤ) :
    ‖v z - clip B v z‖ ≤ ‖v z‖ ^ 2 / B := by
  by_cases h : ‖v z‖ ≤ B
  · simpa [clip_of_norm_le h] using div_nonneg (sq_nonneg ‖v z‖) hB.le
  · rw [clip_of_lt_norm (lt_of_not_ge h), sub_zero, le_div_iff₀ hB, pow_two]
    exact mul_le_mul_of_nonneg_left (lt_of_not_ge h).le (norm_nonneg _)

-- On one record, only the factor at `j` changes. Among the common factors,
-- only the one at `i` can have norm greater than one.
private theorem product_tail (x : Fin 4 → ℤ) (F : Fin 4 → ℤ → ℂ) (i j : Fin 4)
    (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → ∀ a, ‖F k a‖ ≤ 1) {B : ℝ} (hB : 0 < B) :
    ‖(∏ k, F k (x k)) - (∏ k, (Function.update F j (clip B (F j))) k (x k))‖ ≤
      ‖F i (x i)‖ * (‖F j (x j)‖ ^ 2 / B) := by
  let s : Finset (Fin 4) := univ.erase j
  let g := fun k => F k (x k)
  let g' := fun k => (Function.update F j (clip B (F j))) k (x k)
  have hi : i ∈ s := mem_erase.mpr ⟨hij, mem_univ _⟩
  have hrest : ‖∏ k ∈ s.erase i, g k‖ ≤ 1 := by
    rw [Complex.norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun k hk =>
      hu k (ne_of_mem_erase hk) (ne_of_mem_erase (mem_of_mem_erase hk)) (x k)
  have hfac : ‖∏ k ∈ s, g k‖ ≤ ‖g i‖ := by
    rw [← prod_erase_mul s g hi, norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hrest (norm_nonneg (g i))
  have hsame : (∏ k ∈ s, g' k) = ∏ k ∈ s, g k := by
    refine prod_congr rfl fun k hk => ?_
    simp only [g', Function.update_of_ne (ne_of_mem_erase hk : k ≠ j), g]
  have hj : g' j = clip B (F j) (x j) := by simp [g']
  change ‖(∏ k, g k) - (∏ k, g' k)‖ ≤ _
  rw [← prod_erase_mul univ g (mem_univ j), ← prod_erase_mul univ g' (mem_univ j),
    hsame, hj, ← mul_sub, norm_mul]
  exact mul_le_mul hfac (norm_sub_clip_le_sq_div hB (F j) (x j)) (norm_nonneg _) (norm_nonneg _)

-- Regroup a separable, nonnegative weight by its pair of integer coordinates.
private theorem sum_pair_le {ι : Type*} (P : Finset ι) (x y : ι → ℤ) (A : Finset ℤ)
    (f g : ℤ → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) {M : ℝ}
    (hM : ∀ a ∈ A, ∀ b ∈ A, ((P.filter (fun p => x p = a ∧ y p = b)).card : ℝ) ≤ M)
    (hbox : ∀ p ∈ P, x p ∈ A ∧ y p ∈ A) :
    ∑ p ∈ P, f (x p) * g (y p) ≤ M * (∑ a ∈ A, f a) * (∑ b ∈ A, g b) := by
  have hmap : ∀ p ∈ P, (x p, y p) ∈ A ×ˢ A := fun p hp => mem_product.mpr (hbox p hp)
  calc
    ∑ p ∈ P, f (x p) * g (y p) = ∑ a ∈ A, ∑ b ∈ A,
        ((P.filter (fun p => x p = a ∧ y p = b)).card : ℝ) * (f a * g b) := by
      simpa only [sum_product, Prod.mk.injEq, sum_const, nsmul_eq_mul] using
        (sum_fiberwise_of_maps_to' (g := fun p => (x p, y p)) hmap
          (fun q : ℤ × ℤ => f q.1 * g q.2)).symm
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, M * (f a * g b) :=
      sum_le_sum fun a ha => sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_right (hM a ha b hb) (mul_nonneg (hf a) (hg b))
    _ = _ := by simp only [← mul_assoc, ← mul_sum, ← sum_mul]

/-- Clip the `j`th factor in a sum of four-factor products. The two distinguished
coordinates lie in `A` with pair multiplicity at most `M`; the other factors
have norm at most one. -/
theorem weighted_clip {ι : Type*} (P : Finset ι) (r : ι → Fin 4 → ℤ) (A : Finset ℤ)
    (F : Fin 4 → ℤ → ℂ) (i j : Fin 4) (hij : i ≠ j) {M B : ℝ}
    (hM : ∀ a ∈ A, ∀ b ∈ A,
      ((P.filter (fun p => r p i = a ∧ r p j = b)).card : ℝ) ≤ M)
    (hbox : ∀ p ∈ P, r p i ∈ A ∧ r p j ∈ A)
    (hu : ∀ k, k ≠ i → k ≠ j → ∀ a, ‖F k a‖ ≤ 1) (hB : 0 < B) :
    ‖(∑ p ∈ P, ∏ k : Fin 4, F k (r p k)) -
      (∑ p ∈ P, ∏ k : Fin 4, (Function.update F j (clip B (F j))) k (r p k))‖ ≤
      M * (∑ a ∈ A, ‖F i a‖) * (∑ b ∈ A, ‖F j b‖ ^ 2) / B := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => product_tail (r p) F i j hij hu hB).trans ?_)
  rw [mul_div_assoc, sum_div]
  exact sum_pair_le P (fun p => r p i) (fun p => r p j) A (fun a => ‖F i a‖)
    (fun b => ‖F j b‖ ^ 2 / B) (fun _ => norm_nonneg _) (fun _ => div_nonneg (sq_nonneg _) hB.le)
    hM hbox

end E773.Clip10
