import Mathlib

/-! # From a finite mean to dyadic harmonic mass on an actual natural finset -/

namespace Erdos970.F185

open Finset
open scoped BigOperators

/-- The reciprocal mass of a set of distinct natural parents. -/
noncomputable def mass (D : Finset ℕ) : ℝ := ∑ d ∈ D, 1 / (d : ℝ)

noncomputable def marked (D : Finset ℕ) (N : ℕ → ℝ) (v : ℝ) : Finset ℕ :=
  D.filter (fun d => v ≤ N d)

@[simp] theorem mem_marked {D N v d} : d ∈ marked D N v ↔ d ∈ D ∧ v ≤ N d := mem_filter

theorem marked_sub (D : Finset ℕ) (N : ℕ → ℝ) (v : ℝ) : marked D N v ⊆ D := filter_subset ..

theorem mass_nonneg (D : Finset ℕ) : 0 ≤ mass D := sum_nonneg fun _ _ => by positivity

/-- No normalization or nonemptiness hypotheses. `N` need not be integer-valued. -/
theorem marked_card {D : Finset ℕ} {N : ℕ → ℝ} {t C U : ℝ} (ht : 0 ≤ t) (hC : 0 < C)
    (hU : 0 < U) (hmean : (2*t) * U * D.card ≤ ∑ d ∈ D, N d)
    (hcap : ∀ d ∈ D, N d ≤ C * U) :
    (t / C) * D.card ≤ (marked D N (t * U)).card := by
  let M := marked D N (t * U)
  have hsub : M ⊆ D := marked_sub ..
  have hM : ∑ d ∈ M, N d ≤ (M.card : ℝ) * (C * U) := calc
    _ ≤ ∑ _d ∈ M, C * U := sum_le_sum fun d hd => hcap d (hsub hd)
    _ = _ := by simp
  have hL : ∑ d ∈ D \ M, N d ≤ (D.card : ℝ) * (t * U) := calc
    _ ≤ ∑ _d ∈ D \ M, t * U := sum_le_sum fun d hd => by
      have hs := mem_sdiff.mp hd
      exact le_of_not_ge (fun h => hs.2 (mem_marked.mpr ⟨hs.1, h⟩))
    _ = ((D \ M).card : ℝ) * (t * U) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (sdiff_subset : D \ M ⊆ D))
      (mul_nonneg ht hU.le)
  rw [← sum_sdiff (f := N) hsub] at hmean
  have hc : t * D.card ≤ (M.card : ℝ) * C := le_of_mul_le_mul_right (a := U) (by
    linarith only [hmean, hL, hM]) hU
  calc
    _ = (t * D.card) / C := by ring
    _ ≤ (M.card : ℝ) := (div_le_iff₀ hC).mpr hc

/-- A count share on a dyadic box costs at most a factor two in reciprocal mass. -/
theorem mass_of_card {D M : Finset ℕ} {r X : ℝ} (hr : 0 ≤ r) (hX : 0 < X) (hM : M ⊆ D)
    (hrange : ∀ d ∈ D, X ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * X) (hcard : r * D.card ≤ M.card) :
    (r / 2) * mass D ≤ mass M := calc
  _ ≤ (r / 2) * (∑ _d ∈ D, 1/X) := mul_le_mul_of_nonneg_left
    (sum_le_sum fun d hd => one_div_le_one_div_of_le hX (hrange d hd).1) (by positivity)
  _ = (r * D.card) * (1 / (2 * X)) := by simp; ring
  _ ≤ (M.card : ℝ) * (1 / (2 * X)) := mul_le_mul_of_nonneg_right hcard (by positivity)
  _ = ∑ _d ∈ M, 1 / (2 * X) := by simp
  _ ≤ _ := sum_le_sum fun d hd => one_div_le_one_div_of_le
    (hX.trans_le (hrange d (hM hd)).1) (hrange d (hM hd)).2

/-- Dyadic extraction on `D` itself, with the actual filtered finset in the conclusion. -/
theorem marked_mass {D : Finset ℕ} {N : ℕ → ℝ} {t C U X : ℝ} (ht : 0 ≤ t) (hC : 0 < C)
    (hU : 0 < U) (hX : 0 < X) (hrange : ∀ d ∈ D, X ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * X)
    (hmean : (2*t) * U * D.card ≤ ∑ d ∈ D, N d) (hcap : ∀ d ∈ D, N d ≤ C * U) :
    (t / (2*C)) * mass D ≤ mass (marked D N (t * U)) := by
  have h := mass_of_card (div_nonneg ht hC.le) hX (marked_sub D N _) hrange
    (marked_card ht hC hU hmean hcap)
  convert h using 2; ring

/-- A different consumer when one lacks a real pointwise cap: reciprocal mass
weighted by actual multiplicities, NOT a reciprocal share of many parents. -/
theorem weighted_mass_of_mean {D : Finset ℕ} {N : ℕ → ℝ} {a X : ℝ} (ha : 0 ≤ a)
    (hX : 0 < X) (hrange : ∀ d ∈ D, X ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * X)
    (hmean : a * D.card ≤ ∑ d ∈ D, N d) (hN : ∀ d ∈ D, 0 ≤ N d) :
    (a / 2) * mass D ≤ ∑ d ∈ D, N d / d := calc
  _ ≤ (a / 2) * (∑ _d ∈ D, 1/X) := mul_le_mul_of_nonneg_left
    (sum_le_sum fun d hd => one_div_le_one_div_of_le hX (hrange d hd).1) (by positivity)
  _ = (a * D.card) * (1 / (2*X)) := by simp; ring
  _ ≤ (∑ d ∈ D, N d) * (1 / (2*X)) := mul_le_mul_of_nonneg_right hmean (by positivity)
  _ = ∑ d ∈ D, N d * (1 / (2*X)) := sum_mul ..
  _ ≤ _ := sum_le_sum fun d hd => by
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (hX.trans_le (hrange d hd).1) (hrange d hd).2) (hN d hd)

end Erdos970.F185
