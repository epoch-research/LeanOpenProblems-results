import Submission.Proof.Mertens10
import Submission.Proof.MidRows1

/-!
# Cost-weighted mass of primes in a logarithmic band

On the primes, replacing `log p / p` by `log p / (p - 1)` costs a summable
error. For the remaining mass on `(a, b]` we may include the prime powers:
`Λ` is nonnegative and its partial sums with weight `1/n` have bounded
error from `log n` at both endpoints.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open scoped ArithmeticFunction BigOperators

namespace Erdos970.Rough10

private lemma prime_term_le {p : ℕ} (hp : p.Prime) :
    Real.log p / ((p : ℝ) - 1) ≤ Λ p / (p : ℝ) + 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : (0 : ℝ) < p := by linarith
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have hpow : (p : ℝ) ^ (-3 / 2 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2 := by
    rw [← Real.rpow_sub_natCast h₀.ne' (1 / 2) 2]
    norm_num
  have hlog : Real.log p ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    linarith [Real.log_natCast_le_rpow_div p (by norm_num : 0 < (1 / 2 : ℝ))]
  have hcorr : Real.log p / ((p : ℝ) * (p - 1 : ℝ)) ≤ 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := calc
    _ ≤ (2 * (p : ℝ) ^ (1 / 2 : ℝ)) / ((p : ℝ) * (p - 1 : ℝ)) :=
      div_le_div_of_nonneg_right hlog (mul_nonneg h₀.le h₁.le)
    _ ≤ (2 * (p : ℝ) ^ (1 / 2 : ℝ)) / ((p : ℝ) ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr h₂)])
    _ = 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := by rw [hpow]; ring
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  calc
    _ = Real.log p / p + Real.log p / ((p : ℝ) * (p - 1 : ℝ)) := by
      field_simp [h₀.ne', h₁.ne']; ring
    _ ≤ _ := add_le_add_right hcorr _

/-- Natural band estimate: the leading constant is one, uniformly in the prime subset. -/
private theorem prime_cost_band_nat : ∃ C > (0 : ℝ), ∀ {a b : ℕ}, 2 ≤ a → a ≤ b →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ a < p ∧ p ≤ b) →
      (∑ p ∈ P, Real.log p / ((p : ℝ) - 1)) ≤ Real.log b - Real.log a + C := by
  let e (n : ℕ) := 4 * (n : ℝ) ^ (-3 / 2 : ℝ)
  have hs : Summable e :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left 4
  have he (n : ℕ) : 0 ≤ e n := by dsimp only [e]; positivity
  obtain ⟨K, hK, hM⟩ := Mertens10.mertensEstimate
  refine ⟨2 * K + ∑' n, e n, add_pos_of_pos_of_nonneg (by positivity) (tsum_nonneg he), ?_⟩
  intro a b ha hab P hP
  have hsub : P ⊆ Finset.Icc 1 b \ Finset.Icc 1 a := by
    intro p hp
    obtain ⟨hpr, hlo, hhi⟩ := hP p hp
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hhi⟩,
      fun h ↦ hlo.not_ge (Finset.mem_Icc.mp h).2⟩
  have hband : (∑ p ∈ P, Λ p / (p : ℝ)) ≤
      Mertens10.mertensPartialSum b - Mertens10.mertensPartialSum a := calc
    _ ≤ ∑ n ∈ Finset.Icc 1 b \ Finset.Icc 1 a, Λ n / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg n.cast_nonneg
    _ = _ := Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hab)
  calc
    _ ≤ ∑ p ∈ P, (Λ p / (p : ℝ) + e p) :=
      Finset.sum_le_sum fun p hp ↦ prime_term_le (hP p hp).1
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ (Mertens10.mertensPartialSum b - Mertens10.mertensPartialSum a) + ∑' n, e n :=
      add_le_add hband (hs.sum_le_tsum P fun n _ ↦ he n)
    _ ≤ _ := by linarith [(abs_le.mp (hM ha)).1, (abs_le.mp (hM (ha.trans hab))).2]

/-- Flooring the two endpoints costs at most `log 2`: the upper endpoint
only decreases, and the lower endpoint is at least half its real value. -/
private theorem prime_cost_band_real : ∃ C > (0 : ℝ), ∀ {A B : ℝ}, 4 ≤ A → A ≤ B →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B) →
      (∑ p ∈ P, Real.log p / ((p : ℝ) - 1)) ≤ Real.log B - Real.log A + C := by
  obtain ⟨K, hK, h⟩ := prime_cost_band_nat
  refine ⟨K + Real.log 2, by positivity, ?_⟩
  intro A B hA hAB P hP
  let a := ⌊A⌋₊
  let b := ⌊B⌋₊
  have ha : 2 ≤ a := Nat.le_floor (by norm_num; linarith)
  have hab : a ≤ b := Nat.floor_mono hAB
  have hnat := h ha hab P fun p hp ↦
    ⟨(hP p hp).1, (Nat.floor_lt (by linarith : 0 ≤ A)).2 (hP p hp).2.1,
      Nat.le_floor (hP p hp).2.2⟩
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hlow : Real.log A ≤ Real.log 2 + Real.log a := by
    rw [← Real.log_mul (by norm_num) (by linarith : (a : ℝ) ≠ 0)]
    apply Real.log_le_log (by linarith)
    have hf : A < (a : ℝ) + 1 := Nat.lt_floor_add_one A
    linarith
  have hhigh : Real.log b ≤ Real.log B :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) (Nat.floor_le (by linarith))
  linarith

/-- The `log p / log W`-weighted prime mass of any band `(x, y]` is at most
its length plus a single uniform endpoint error of order `1 / log W`. -/
theorem prime_mark_cost : ∃ C > (0 : ℝ), ∀ W : ℝ, 4 ≤ W → ∀ P : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, W < (p : ℝ)) → ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      (∑ p ∈ P with x < Real.log (p : ℕ) / Real.log W ∧ Real.log p / Real.log W ≤ y,
        (1 / ((p : ℝ) - 1)) * (Real.log p / Real.log W)) ≤ y - x + C / Real.log W := by
  obtain ⟨C, hC, h⟩ := prime_cost_band_real
  refine ⟨C, hC, ?_⟩
  intro W hW P hpr _hrough x y hx hxy
  have hW₀ : 0 < W := by linarith
  have hW₁ : 1 ≤ W := by linarith
  have hL : 0 < Real.log W := Real.log_pos (by linarith)
  let S := P.filter fun p : ℕ ↦ x < Real.log p / Real.log W ∧ Real.log p / Real.log W ≤ y
  have hlo : 4 ≤ W ^ x := calc
    4 ≤ W := hW
    _ = W ^ (1 : ℝ) := (Real.rpow_one W).symm
    _ ≤ W ^ x := Real.rpow_le_rpow_of_exponent_le hW₁ hx
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ W ^ x < (p : ℝ) ∧ (p : ℝ) ≤ W ^ y := by
    obtain ⟨hpP, hl, hu⟩ := Finset.mem_filter.mp hp
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (hpr p hpP).pos
    refine ⟨hpr p hpP, ?_, ?_⟩
    · rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hW₀ _) hp₀, Real.log_rpow hW₀]
      exact (lt_div_iff₀ hL).mp hl
    · rw [← Real.log_le_log_iff hp₀ (Real.rpow_pos_of_pos hW₀ _), Real.log_rpow hW₀]
      exact (div_le_iff₀ hL).mp hu
  have hband := h hlo (Real.rpow_le_rpow_of_exponent_le hW₁ hxy) S hS
  simp only [Real.log_rpow hW₀] at hband
  calc
    _ = (∑ p ∈ S, Real.log p / ((p : ℝ) - 1)) / Real.log W := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ (y * Real.log W - x * Real.log W + C) / Real.log W :=
      div_le_div_of_nonneg_right hband hL.le
    _ = _ := by rw [add_div, sub_div, mul_div_cancel_right₀ _ hL.ne', mul_div_cancel_right₀ _ hL.ne']

end Erdos970.Rough10
