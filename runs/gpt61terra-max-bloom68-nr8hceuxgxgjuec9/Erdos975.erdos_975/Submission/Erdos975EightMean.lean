import Submission.Erdos975EightArithmetic
import Submission.Erdos975QuadraticConstant

/-!
# Positive root means for both `X² - 2` and `X² + 2`

For each of the characters modulo 8, its divisor sum is a linear combination
of two decreasing alternating sums.  Their means and strict positivity follow
from the alternating-series test, without assuming the value or positivity
of a Dirichlet L-function.  The square-supported Möbius correction transfers
the result to the polynomial root counts.  No admitted specification theorem
or general ideal-counting root-mean theorem is used.
-/

open Polynomial Filter Finset Topology Nat
open scoped ArithmeticFunction.zeta
namespace Erdos975EightMean

open Erdos975SourceAudit Erdos975QuadraticArithmetic Erdos975EightArithmetic

/-- The sign of the character on `3 mod 4`. -/
def sign8 (negative : Bool) : ℝ := if negative then 1 else -1

lemma chi8_false_nat (n : ℕ) :
    chi8 false n = if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  rw [chi8_apply]
  change ((ZMod.χ₈ (n : ZMod 8) : ℤ) : ℝ) = _
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> norm_num

lemma chi8_true_nat (n : ℕ) :
    chi8 true n = if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1 := by
  rw [chi8_apply]
  change ((ZMod.χ₈' (n : ZMod 8) : ℤ) : ℝ) = _
  rw [ZMod.χ₈'_nat_eq_if_mod_eight]
  split_ifs <;> norm_num

lemma chi8_even (negative : Bool) (j : ℕ) : chi8 negative (2 * j) = 0 := by
  have h2 : (2 * j) % 2 = 0 := by omega
  cases negative <;> simp [chi8_false_nat, chi8_true_nat, h2]

lemma chi8_four_one (negative : Bool) (j : ℕ) :
    chi8 negative (4 * j + 1) = (-1 : ℝ) ^ j := by
  have hp : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hp with hp | hp
  · have h8 : (4 * j + 1) % 8 = 1 := by omega
    have h2 : (4 * j + 1) % 2 ≠ 0 := by omega
    cases negative <;> simp [chi8_false_nat, chi8_true_nat,
      neg_one_pow_eq_pow_mod_two, hp, h2, h8]
  · have h8 : (4 * j + 1) % 8 = 5 := by omega
    have h2 : (4 * j + 1) % 2 ≠ 0 := by omega
    cases negative <;> simp [chi8_false_nat, chi8_true_nat,
      neg_one_pow_eq_pow_mod_two, hp, h2, h8]

lemma chi8_four_three (negative : Bool) (j : ℕ) :
    chi8 negative (4 * j + 3) = sign8 negative * (-1 : ℝ) ^ j := by
  have hp : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hp with hp | hp
  · have h8 : (4 * j + 3) % 8 = 3 := by omega
    have h2 : (4 * j + 3) % 2 ≠ 0 := by omega
    cases negative <;> simp [chi8_false_nat, chi8_true_nat, sign8,
      neg_one_pow_eq_pow_mod_two, hp, h2, h8]
  · have h8 : (4 * j + 3) % 8 = 7 := by omega
    have h2 : (4 * j + 3) % 2 ≠ 0 := by omega
    cases negative <;> simp [chi8_false_nat, chi8_true_nat, sign8,
      neg_one_pow_eq_pow_mod_two, hp, h2, h8]

/-- Exact finite regrouping of the character into two alternating sums. -/
lemma chi8_sum_quartets (negative : Bool) (h : ℕ → ℝ) (M : ℕ) :
    (∑ n ∈ Finset.range (4 * M), chi8 negative n * h n) =
      (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * h (4 * j + 1)) +
      sign8 negative * (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * h (4 * j + 3)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 4 * (M + 1) = 4 * M + 1 + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    have h0 : chi8 negative (4 * M) = 0 := by
      simpa [show 4 * M = 2 * (2 * M) by ring] using chi8_even negative (2 * M)
    have h2 : chi8 negative (4 * M + 1 + 1) = 0 := by
      simpa [show 4 * M + 1 + 1 = 2 * (2 * M + 1) by ring] using
        chi8_even negative (2 * M + 1)
    rw [h0, h2, show 4 * M + 1 + 1 + 1 = 4 * M + 3 by omega,
      chi8_four_one, chi8_four_three]
    ring

noncomputable def characterDivisorCoeff8 (negative : Bool) : ArithmeticFunction ℝ :=
  chi8 negative * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

noncomputable def characterDivisorSum8 (negative : Bool) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, characterDivisorCoeff8 negative n

/-- Exact floor-weighted formula for the character divisor sum. -/
theorem characterDivisorSum8_eq_alternating (negative : Bool) (N : ℕ) :
    characterDivisorSum8 negative N =
      (∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * ((N / (4 * j + 1) : ℕ) : ℝ)) +
      sign8 negative * (∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j * ((N / (4 * j + 3) : ℕ) : ℝ)) := by
  unfold characterDivisorSum8 characterDivisorCoeff8
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  have hset : Finset.Ioc 0 N = (Finset.range (N + 1)).erase 0 := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hset, Finset.sum_erase (Finset.range (N + 1)) (by simp)]
  calc
    (∑ n ∈ Finset.range (N + 1), chi8 negative n * ((N / n : ℕ) : ℝ)) =
        ∑ n ∈ Finset.range (4 * (N + 1)), chi8 negative n * ((N / n : ℕ) : ℝ) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro n hn hnnot
      have hNn : N < n := by simp only [Finset.mem_range, not_lt] at hnnot; omega
      simp [Nat.div_eq_of_lt hNn]
    _ = _ := chi8_sum_quartets negative _ _

/-- Denominators `1,5,9,…` when `r=0` and `3,7,11,…` when `r=1`. -/
def denominator (r j : ℕ) : ℕ := 4 * j + (2 * r + 1)

lemma denominator_pos (r j : ℕ) : 0 < denominator r j := by simp [denominator]

/-- The limiting terms of each alternating series. -/
noncomputable def reciprocal (r j : ℕ) : ℝ := 1 / (denominator r j : ℝ)

lemma reciprocal_antitone (r : ℕ) : Antitone (reciprocal r) := by
  intro i j hij
  apply one_div_le_one_div_of_le (by exact_mod_cast denominator_pos r i)
  exact_mod_cast (show denominator r i ≤ denominator r j by dsimp [denominator]; omega)

lemma reciprocal_tendsto_zero (r : ℕ) : Tendsto (reciprocal r) atTop (𝓝 0) := by
  have hd : Tendsto (denominator r) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by dsimp [denominator]; omega) tendsto_id
  exact tendsto_one_div_atTop_nhds_zero_nat.comp hd

/-- The (conditionally convergent) alternating sum, defined as the limit of
its initial partial sums rather than as an unordered `tsum`. -/
noncomputable def alternatingLimit (r : ℕ) : ℝ :=
  Classical.choose ((reciprocal_antitone r).tendsto_alternating_series_of_tendsto_zero
    (reciprocal_tendsto_zero r))

lemma alternatingLimit_tendsto (r : ℕ) :
    Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * reciprocal r j)
      atTop (𝓝 (alternatingLimit r)) :=
  Classical.choose_spec ((reciprocal_antitone r).tendsto_alternating_series_of_tendsto_zero
    (reciprocal_tendsto_zero r))

lemma alternatingLimit_zero_lower : (4 / 5 : ℝ) ≤ alternatingLimit 0 := by
  have h := (reciprocal_antitone 0).alternating_series_le_tendsto (alternatingLimit_tendsto 0) 1
  norm_num [Finset.sum_range_succ, reciprocal, denominator] at h ⊢
  exact h

lemma alternatingLimit_one_lower : (4 / 21 : ℝ) ≤ alternatingLimit 1 := by
  have h := (reciprocal_antitone 1).alternating_series_le_tendsto (alternatingLimit_tendsto 1) 1
  norm_num [Finset.sum_range_succ, reciprocal, denominator] at h ⊢
  exact h

lemma alternatingLimit_one_upper : alternatingLimit 1 ≤ (1 / 3 : ℝ) := by
  have h := (reciprocal_antitone 1).tendsto_le_alternating_series (alternatingLimit_tendsto 1) 0
  norm_num [Finset.sum_range_succ, reciprocal, denominator] at h ⊢
  exact h

/-- The explicit positive character mean, for both choices of the character. -/
noncomputable def characterMean8 (negative : Bool) : ℝ :=
  alternatingLimit 0 + sign8 negative * alternatingLimit 1

lemma characterMean8_pos (negative : Bool) : 0 < characterMean8 negative := by
  have h0 := alternatingLimit_zero_lower
  have h1 := alternatingLimit_one_lower
  have h1u := alternatingLimit_one_upper
  cases negative <;> norm_num [characterMean8, sign8] <;> linarith

/-- Normalized weights of the character-divisor sum. -/
noncomputable def floorWeight8 (N r j : ℕ) : ℝ :=
  ((N / denominator r j : ℕ) : ℝ) / (N : ℝ)

noncomputable def alternatingFloorSum (N r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * floorWeight8 N r j

lemma floorWeight8_antitone (N r : ℕ) : Antitone (floorWeight8 N r) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply Nat.div_le_div_left
  · dsimp [denominator]; omega
  · exact denominator_pos r i

lemma alternatingFloorSum_limit (N r : ℕ) :
    Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * floorWeight8 N r j)
      atTop (𝓝 (alternatingFloorSum N r)) := by
  unfold alternatingFloorSum
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (N + 1)] with M hM
  apply Finset.sum_subset (Finset.range_mono hM)
  intro j hj hjnot
  have hNj : N < denominator r j := by
    simp only [Finset.mem_range, not_lt] at hjnot
    dsimp [denominator]
    omega
  simp [floorWeight8, Nat.div_eq_of_lt hNj]

lemma floorWeight8_tendsto (r j : ℕ) :
    Tendsto (fun N : ℕ ↦ floorWeight8 N r j) atTop (𝓝 (reciprocal r j)) := by
  let d := denominator r j
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (denominator_pos r j)
  have ht := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
    (Filter.Tendsto.atTop_div_const hd tendsto_natCast_atTop_atTop)
  have ht' := ht.mul_const ((d : ℝ)⁻¹)
  have hlim : Tendsto (fun N : ℕ ↦
      (((⌊(N : ℝ) / (d : ℝ)⌋₊ : ℕ) : ℝ) / ((N : ℝ) / d)) * (d : ℝ)⁻¹)
      atTop (𝓝 (1 / (d : ℝ))) := by simpa using ht'
  apply hlim.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hdr : (d : ℝ) ≠ 0 := hd.ne'
  rw [Nat.floor_div_natCast, Nat.floor_natCast]
  dsimp [floorWeight8, reciprocal, d]
  have hdr' : ((denominator r j : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (denominator_pos r j))
  field_simp [hdr']

lemma floorWeight8_finite_tendsto (r M : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * floorWeight8 N r j)
      atTop (𝓝 (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * reciprocal r j)) := by
  exact tendsto_finsetSum (Finset.range M) (fun j _ ↦
    (floorWeight8_tendsto r j).const_mul ((-1 : ℝ) ^ j))

/-- Squeeze by even and odd alternating partial sums. -/
theorem alternatingFloorSum_tendsto (r : ℕ) :
    Tendsto (fun N : ℕ ↦ alternatingFloorSum N r) atTop (𝓝 (alternatingLimit r)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hEven := (alternatingLimit_tendsto r).comp
      (tendsto_atTop_mono (fun k : ℕ ↦ (show k ≤ 2 * k by omega)) tendsto_id)
    have hEven' : Tendsto (fun k : ℕ ↦
        ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * reciprocal r j)
        atTop (𝓝 (alternatingLimit r)) := by simpa [Function.comp_def] using hEven
    obtain ⟨K, hK⟩ := (hEven'.eventually (Ioi_mem_nhds ha)).exists
    have h := (floorWeight8_finite_tendsto r (2 * K)).eventually (Ioi_mem_nhds hK)
    filter_upwards [h] with N hN
    exact lt_of_lt_of_le hN
      ((floorWeight8_antitone N r).alternating_series_le_tendsto
        (alternatingFloorSum_limit N r) K)
  · intro b hb
    have hOdd := (alternatingLimit_tendsto r).comp
      (tendsto_atTop_mono (fun k : ℕ ↦ (show k ≤ 2 * k + 1 by omega)) tendsto_id)
    have hOdd' : Tendsto (fun k : ℕ ↦
        ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * reciprocal r j)
        atTop (𝓝 (alternatingLimit r)) := by simpa [Function.comp_def] using hOdd
    obtain ⟨K, hK⟩ := (hOdd'.eventually (Iio_mem_nhds hb)).exists
    have h := (floorWeight8_finite_tendsto r (2 * K + 1)).eventually (Iio_mem_nhds hK)
    filter_upwards [h] with N hN
    exact lt_of_le_of_lt
      ((floorWeight8_antitone N r).tendsto_le_alternating_series
        (alternatingFloorSum_limit N r) K) hN

lemma alternatingFloorSum_bounds (N r : ℕ) :
    0 ≤ alternatingFloorSum N r ∧ alternatingFloorSum N r ≤ 1 := by
  have hl := (floorWeight8_antitone N r).alternating_series_le_tendsto
    (alternatingFloorSum_limit N r) 0
  have hu := (floorWeight8_antitone N r).tendsto_le_alternating_series
    (alternatingFloorSum_limit N r) 0
  constructor
  · simpa using hl
  · have hu' : alternatingFloorSum N r ≤ (N : ℝ) / (N : ℝ) := by
      calc
        alternatingFloorSum N r ≤ floorWeight8 N r 0 := by simpa using hu
        _ ≤ (N : ℝ) / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
          exact_mod_cast Nat.div_le_self N (denominator r 0)
    exact hu'.trans (div_self_le_one _)

lemma characterDivisorSum8_div_eq (negative : Bool) (N : ℕ) :
    characterDivisorSum8 negative N / (N : ℝ) =
      alternatingFloorSum N 0 + sign8 negative * alternatingFloorSum N 1 := by
  rw [characterDivisorSum8_eq_alternating, add_div, mul_div_assoc,
    Finset.sum_div, Finset.sum_div]
  simp only [alternatingFloorSum, floorWeight8, denominator, mul_zero, zero_add,
    mul_one, Nat.reduceAdd, mul_div_assoc]

/-- The positive mean of the `ζχ` coefficients. -/
theorem characterDivisor8_mean (negative : Bool) :
    Tendsto (fun N : ℕ ↦ characterDivisorSum8 negative N / (N : ℝ)) atTop
      (𝓝 (characterMean8 negative)) := by
  have h := (alternatingFloorSum_tendsto 0).add
    ((alternatingFloorSum_tendsto 1).const_mul (sign8 negative))
  simpa only [characterDivisorSum8_div_eq, characterMean8] using h

lemma characterDivisorSum8_div_bound (negative : Bool) (N : ℕ) :
    ‖characterDivisorSum8 negative N / (N : ℝ)‖ ≤ 2 := by
  rw [characterDivisorSum8_div_eq, Real.norm_eq_abs]
  have h0 := alternatingFloorSum_bounds N 0
  have h1 := alternatingFloorSum_bounds N 1
  cases negative <;> norm_num [sign8, abs_le] <;> constructor <;> linarith

/-- A real-cutoff form to which the convolution transfer applies. -/
noncomputable def characterDivisorRatio8 (negative : Bool) (t : ℝ) : ℝ :=
  characterDivisorSum8 negative ⌊t⌋₊ / t

lemma characterDivisorRatio8_tendsto (negative : Bool) :
    Tendsto (characterDivisorRatio8 negative) atTop (𝓝 (characterMean8 negative)) := by
  have h₁ := (characterDivisor8_mean negative).comp (tendsto_nat_floor_atTop (α := ℝ))
  have h₂ := tendsto_nat_floor_div_atTop (R := ℝ)
  have h : Tendsto (fun t : ℝ ↦
      (characterDivisorSum8 negative ⌊t⌋₊ / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t))
      atTop (𝓝 (characterMean8 negative)) := by simpa using h₁.mul h₂
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hn : (⌊t⌋₊ : ℝ) ≠ 0 := by
    have hfloor : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    exact Nat.cast_ne_zero.mpr (by omega)
  dsimp [characterDivisorRatio8]
  field_simp

lemma characterDivisorRatio8_bounded (negative : Bool) (t : ℝ) (ht : 1 ≤ t) :
    ‖characterDivisorRatio8 negative t‖ ≤ 2 := by
  have hn : (⌊t⌋₊ : ℝ) ≠ 0 := by
    have hfloor : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    exact Nat.cast_ne_zero.mpr (by omega)
  have hf := Nat.floor_le (show 0 ≤ t by linarith)
  have htpos : 0 < t := by linarith
  have hratio : 0 ≤ (⌊t⌋₊ : ℝ) / t ∧ (⌊t⌋₊ : ℝ) / t ≤ 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) htpos.le, (div_le_one htpos).mpr hf⟩
  have heq : characterDivisorRatio8 negative t =
      (characterDivisorSum8 negative ⌊t⌋₊ / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t) := by
    dsimp [characterDivisorRatio8]
    field_simp
  rw [heq, norm_mul]
  have hnorm : ‖(⌊t⌋₊ : ℝ) / t‖ = (⌊t⌋₊ : ℝ) / t := by
    rw [Real.norm_eq_abs, abs_of_nonneg hratio.1]
  rw [hnorm]
  have hbound := characterDivisorSum8_div_bound negative ⌊t⌋₊
  calc
    ‖characterDivisorSum8 negative ⌊t⌋₊ / (⌊t⌋₊ : ℝ)‖ * ((⌊t⌋₊ : ℝ) / t)
        ≤ 2 * ((⌊t⌋₊ : ℝ) / t) := mul_le_mul_of_nonneg_right hbound hratio.1
    _ ≤ 2 := by nlinarith [hratio.2]

/-- The character divisor mean transfers through an arbitrary absolutely
summable convolution weight. -/
theorem characterDivisor8_convolution_mean (negative : Bool) (h : ArithmeticFunction ℝ)
    (habs : Summable (fun n : ℕ ↦ ‖h n / (n : ℝ)‖)) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, (h * characterDivisorCoeff8 negative) n) / (N : ℝ)) atTop
      (𝓝 ((∑' n : ℕ, h n / (n : ℝ)) * characterMean8 negative)) := by
  have htransfer := transferSum_tendsto (fun n : ℕ ↦ h n / (n : ℝ))
    (characterDivisorRatio8 negative) (characterMean8 negative) 2 (by simp) habs
    (characterDivisorRatio8_tendsto negative) (by norm_num)
    (characterDivisorRatio8_bounded negative)
  have ht := htransfer.comp tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply, transferSum, Nat.floor_natCast]
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hn).1.ne'
  unfold characterDivisorRatio8 characterDivisorSum8
  rw [Nat.floor_div_natCast, Nat.floor_natCast]
  field_simp

/-- The (positive) root mean for either sign of 2. -/
noncomputable def quadraticMean8 (negative : Bool) : ℝ :=
  (6 / Real.pi ^ 2) * characterMean8 negative

lemma quadraticMean8_pos (negative : Bool) : 0 < quadraticMean8 negative := by
  exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (characterMean8_pos negative)

/-- Unconditional ordinary root-count mean for `X²−2` and `X²+2`. -/
theorem quadraticRoot8_mean (negative : Bool) :
    Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (quadratic negative) q) / (N : ℝ))
      atTop (𝓝 (quadraticMean8 negative)) := by
  have h := characterDivisor8_convolution_mean negative squareMoebius squareMoebius_weight_summable
  have hset (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  unfold characterDivisorCoeff8 at h
  rw [← rootCoeff_eq_squareMoebius_mul_chi8_zeta] at h
  simpa only [hset, quadraticMean8, squareMoebius_weight_value] using h

/-- Positive-existence form, covering both signs. -/
theorem exists_positive_quadraticRoot8_mean (negative : Bool) :
    ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (quadratic negative) q) / (N : ℝ))
      atTop (𝓝 C) :=
  ⟨quadraticMean8 negative, quadraticMean8_pos negative, quadraticRoot8_mean negative⟩

#print axioms characterDivisor8_mean
#print axioms quadraticRoot8_mean
#print axioms exists_positive_quadraticRoot8_mean
end Erdos975EightMean
