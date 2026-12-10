import Submission.LinearModel
import Submission.DivisorPartition

/-!
# Exact middle-divisor reduction for the polynomial divisor problem

This file contains reductions, not a proof of the conjecture. It has no dependency
on either admitted theorem in `Submission.Spec`.
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace MiddleReduction975

/-- The small divisors at each input, with cutoff equal to that input. -/
noncomputable def smallSum (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, ((DivisorPartition975.smallDivisors ⌊f.eval (n : ℤ)⌋₊ n).card : ℝ)

/-- The divisors for which both complementary factors exceed the input. -/
noncomputable def middleSum (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, ((DivisorPartition975.middleDivisors ⌊f.eval (n : ℤ)⌋₊ n).card : ℝ)

/-- A polynomial of degree greater than two that is eventually positive
ultimately exceeds the square of its input. -/
theorem eventually_square_lt (f : ℤ[X]) (hd : 2 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∀ᶠ n : ℕ in atTop, n ^ 2 < ⌊f.eval (n : ℤ)⌋₊ := by
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hPdeg : P.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)) f
  have hX : (X ^ 2 : ℝ[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  have hdeg : (X ^ 2 : ℝ[X]).degree < P.degree := by
    apply (Polynomial.natDegree_lt_natDegree_iff hX).mp
    simpa [hPdeg] using hd
  have ht := (P.abs_div_tendsto_atTop_atTop_of_degree_gt (X ^ 2) hdeg hX).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp : ∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ) :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hpos
  filter_upwards [ht.eventually_gt_atTop 1, hp, eventually_gt_atTop (0 : ℕ)] with n hn hpn hn0
  have hPn : P.eval (n : ℝ) = (↑(f.eval (n : ℤ)) : ℝ) := by
    simp [P]
  have hpR : (0 : ℝ) ≤ (↑(f.eval (n : ℤ)) : ℝ) := by exact_mod_cast (by omega : 0 ≤ f.eval (n : ℤ))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  change (1 : ℝ) < |P.eval (n : ℝ) / (X ^ 2 : ℝ[X]).eval (n : ℝ)| at hn
  simp only [hPn, eval_pow, eval_X] at hn
  rw [abs_of_nonneg (div_nonneg hpR (sq_nonneg (n : ℝ)))] at hn
  have hlt : (n : ℝ) ^ 2 < (↑(f.eval (n : ℤ)) : ℝ) := by
    simpa only [one_mul] using (lt_div_iff₀ (pow_pos hnR 2)).mp hn
  rw [Nat.floor_int, Int.lt_toNat]
  exact_mod_cast hlt

/-- Eventually equal sequences have a fixed discrepancy in their finite partial sums. -/
lemma partial_sum_difference_constant (a b : ℕ → ℝ) (h : a =ᶠ[atTop] b) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      (∑ n ≤ ⌊x⌋₊, a n) - (∑ n ≤ ⌊x⌋₊, b n) = C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨∑ n ∈ Finset.range N, (a n - b n), ?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop N)] with x hx
  rw [← Finset.sum_sub_distrib, ← Nat.range_succ_eq_Iic]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro n hn hnN
  have hge : N ≤ n := by simpa using hnN
  rw [hN n hge, sub_self]

/-- The small/middle decomposition differs from the full polynomial divisor sum
only by a fixed finite-initial-segment correction. -/
theorem eventually_decomposition (f : ℤ[X])
    (h : ∀ᶠ n : ℕ in atTop, n ^ 2 < ⌊f.eval (n : ℤ)⌋₊) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      Linear975.S f x = 2 * smallSum f x + middleSum f x + C := by
  have hp : (fun n : ℕ => (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => 2 * ((DivisorPartition975.smallDivisors ⌊f.eval (n : ℤ)⌋₊ n).card : ℝ) +
        ((DivisorPartition975.middleDivisors ⌊f.eval (n : ℤ)⌋₊ n).card : ℝ)) := by
    filter_upwards [h] with n hn
    simpa only [ArithmeticFunction.sigma_zero_apply, DivisorPartition975.smallDivisors,
      DivisorPartition975.middleDivisors] using
      DivisorPartition975.card_divisors_decomposition_real hn
  obtain ⟨C, hC⟩ := partial_sum_difference_constant _ _ hp
  refine ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hx
  change Linear975.S f x - (2 * smallSum f x + middleSum f x) = C at hx
  linarith

lemma constant_normalization_zero (C : ℝ) :
    Tendsto (fun x : ℝ => C / (x * log x)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => C / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [div_div] using ht.div_atTop tendsto_log_atTop

/-- An exact normalized version of the decomposition; it isolates an error
whose limit is already proved to be zero. -/
theorem normalized_decomposition_error (f : ℤ[X])
    (h : ∀ᶠ n : ℕ in atTop, n ^ 2 < ⌊f.eval (n : ℤ)⌋₊) :
    Tendsto (fun x : ℝ => (Linear975.S f x -
      (2 * smallSum f x + middleSum f x)) / (x * log x)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := eventually_decomposition f h
  apply (constant_normalization_zero C).congr'
  filter_upwards [hC] with x hx
  rw [hx]
  congr 1
  ring

/-- Once the small-divisor asymptotic is known, the full limit is equivalent
to precisely the remaining middle-divisor limit. Neither limit is assumed proved. -/
theorem limit_iff_middle_limit (f : ℤ[X])
    (h : ∀ᶠ n : ℕ in atTop, n ^ 2 < ⌊f.eval (n : ℤ)⌋₊) (k c : ℝ)
    (hsmall : Tendsto (fun x : ℝ => smallSum f x / (x * log x)) atTop (𝓝 k)) :
    Tendsto (fun x : ℝ => Linear975.S f x / (x * log x)) atTop (𝓝 c) ↔
      Tendsto (fun x : ℝ => middleSum f x / (x * log x)) atTop (𝓝 (c - 2 * k)) := by
  have herr := normalized_decomposition_error f h
  have htwice := hsmall.const_mul 2
  constructor
  · intro hfull
    have ht := (hfull.sub htwice).sub herr
    convert ht using 1
    · funext x
      ring
    · simp
  · intro hmiddle
    have ht := (htwice.add hmiddle).add herr
    convert ht using 1
    · funext x
      ring
    · congr 1
      ring

/-- The reduction applies under exactly the positivity hypothesis of the problem
in every degree greater than two. -/
theorem polynomial_limit_iff_middle_limit (f : ℤ[X]) (hd : 2 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (k c : ℝ)
    (hsmall : Tendsto (fun x : ℝ => smallSum f x / (x * log x)) atTop (𝓝 k)) :
    Tendsto (fun x : ℝ => Linear975.S f x / (x * log x)) atTop (𝓝 c) ↔
      Tendsto (fun x : ℝ => middleSum f x / (x * log x)) atTop (𝓝 (c - 2 * k)) :=
  limit_iff_middle_limit f (eventually_square_lt f hd hpos) k c hsmall

/-- Every finite middle-divisor sum is nonnegative. -/
lemma middleSum_nonneg (f : ℤ[X]) (x : ℝ) : 0 ≤ middleSum f x := by
  apply Finset.sum_nonneg
  intro n _
  exact Nat.cast_nonneg _

/-- Any finite limit of the normalized middle mass is necessarily nonnegative. -/
lemma middle_limit_nonneg (f : ℤ[X]) (m : ℝ)
    (hm : Tendsto (fun x : ℝ => middleSum f x / (x * log x)) atTop (𝓝 m)) :
    0 ≤ m := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hm
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact div_nonneg (middleSum_nonneg f x)
    (mul_nonneg (zero_lt_one.trans hx).le (Real.log_pos hx).le)

/-- Given a positive small-divisor constant, existence of the required positive
limit is exactly existence of a finite middle-mass limit. -/
theorem exists_positive_limit_iff_middle (f : ℤ[X]) (hd : 2 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (k : ℝ) (hk : 0 < k)
    (hsmall : Tendsto (fun x : ℝ => smallSum f x / (x * log x)) atTop (𝓝 k)) :
    (∃ c > (0 : ℝ), Tendsto (fun x : ℝ => Linear975.S f x / (x * log x))
      atTop (𝓝 c)) ↔
    (∃ m : ℝ, Tendsto (fun x : ℝ => middleSum f x / (x * log x)) atTop (𝓝 m)) := by
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨c - 2 * k, (polynomial_limit_iff_middle_limit f hd hpos k c hsmall).mp hc⟩
  · rintro ⟨m, hm⟩
    have hm0 := middle_limit_nonneg f m hm
    refine ⟨2 * k + m, by linarith, ?_⟩
    apply (polynomial_limit_iff_middle_limit f hd hpos k (2 * k + m) hsmall).mpr
    simpa only [add_sub_cancel_left] using hm

end MiddleReduction975
