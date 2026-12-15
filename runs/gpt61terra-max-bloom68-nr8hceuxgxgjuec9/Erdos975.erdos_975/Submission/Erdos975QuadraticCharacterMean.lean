import Submission.Erdos975QuadraticArithmetic

/-!
# Mean of the divisor sum of the quadratic character modulo four

This is an elementary alternating-series argument.  At a fixed cutoff the
weights `⌊N/(2j+1)⌋ / N` are nonnegative and antitone in `j`; alternating
partial sums squeeze their complete sum.  The weights converge pointwise to
`1/(2j+1)`, and Leibniz's series supplies the common limit `π/4`.
-/

open Polynomial Filter Finset Topology Nat
open scoped ArithmeticFunction.zeta
namespace Erdos975QuadraticArithmetic

/-- The divisor-sum coefficient `1 * χ₄`. -/
noncomputable def characterDivisorCoeff : ArithmeticFunction ℝ :=
  chi4 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

/-- Its summatory function. -/
noncomputable def characterDivisorSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, characterDivisorCoeff n

lemma chi4_even (j : ℕ) : chi4 (2 * j) = 0 := by
  rw [chi4_apply, ZMod.χ₄_nat_eq_if_mod_four]
  have h : (2 * j) % 2 = 0 := by omega
  simp [h]

lemma chi4_odd (j : ℕ) : chi4 (2 * j + 1) = (-1 : ℝ) ^ j := by
  rw [chi4_apply, ZMod.χ₄_eq_neg_one_pow (by omega : (2 * j + 1) % 2 = 1)]
  have h : (2 * j + 1) / 2 = j := by omega
  simp [h]

/-- Pair even and odd indices, with an arbitrary weight. -/
lemma chi4_sum_pairs (h : ℕ → ℝ) (M : ℕ) :
    (∑ n ∈ Finset.range (2 * M), chi4 n * h n) =
      ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * h (2 * j + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [chi4_even, chi4_odd]
    ring

/-- Exact finite divisor-counting identity, organized as an alternating sum. -/
theorem characterDivisorSum_eq_alternating (N : ℕ) :
    characterDivisorSum N =
      ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * ((N / (2 * j + 1) : ℕ) : ℝ) := by
  unfold characterDivisorSum characterDivisorCoeff
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  have hset : Finset.Ioc 0 N = (Finset.range (N + 1)).erase 0 := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hset, Finset.sum_erase (Finset.range (N + 1)) (by simp)]
  calc
    (∑ n ∈ Finset.range (N + 1), chi4 n * ((N / n : ℕ) : ℝ)) =
        ∑ n ∈ Finset.range (2 * (N + 1)), chi4 n * ((N / n : ℕ) : ℝ) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro n hn hnnot
      have hNn : N < n := by simp only [Finset.mem_range, not_lt] at hnnot; omega
      simp [Nat.div_eq_of_lt hNn]
    _ = ∑ j ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ j * ((N / (2 * j + 1) : ℕ) : ℝ) := chi4_sum_pairs _ _

/-- Normalized floor weights in the alternating sum. -/
noncomputable def floorWeight (N j : ℕ) : ℝ :=
  ((N / (2 * j + 1) : ℕ) : ℝ) / (N : ℝ)

lemma floorWeight_antitone (N : ℕ) : Antitone (floorWeight N) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  exact Nat.div_le_div_left (by omega) (by omega)

lemma characterDivisorSum_div_eq (N : ℕ) :
    characterDivisorSum N / (N : ℝ) =
      ∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * floorWeight N j := by
  rw [characterDivisorSum_eq_alternating, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp [floorWeight, mul_div_assoc]

/-- For fixed `N`, the alternating series has finite support and sums to the
normalized character divisor count. -/
lemma floorWeight_alternating_limit (N : ℕ) :
    Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * floorWeight N j)
      atTop (𝓝 (characterDivisorSum N / (N : ℝ))) := by
  rw [characterDivisorSum_div_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (N + 1)] with M hM
  apply Finset.sum_subset (Finset.range_mono hM)
  intro j hj hjnot
  have hNj : N < 2 * j + 1 := by
    simp only [Finset.mem_range, not_lt] at hjnot
    omega
  simp [floorWeight, Nat.div_eq_of_lt hNj]

/-- Each fixed normalized floor weight approaches its reciprocal. -/
lemma floorWeight_tendsto (j : ℕ) :
    Tendsto (fun N : ℕ ↦ floorWeight N j) atTop
      (𝓝 (1 / ((2 * j + 1 : ℕ) : ℝ))) := by
  let d : ℕ := 2 * j + 1
  have hd : (0 : ℝ) < (d : ℝ) := by dsimp [d]; positivity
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
  dsimp [floorWeight, d]
  field_simp

/-- Each fixed finite alternating sum has its expected limit. -/
lemma floorWeight_finite_tendsto (M : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * floorWeight N j)
      atTop (𝓝 (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ))) := by
  have h := tendsto_finsetSum (Finset.range M) (fun j _ ↦
    (floorWeight_tendsto j).const_mul ((-1 : ℝ) ^ j))
  simpa [div_eq_mul_inv] using h

/-- The character divisor sum has mean `π/4`. -/
theorem characterDivisor_mean :
    Tendsto (fun N : ℕ ↦ characterDivisorSum N / (N : ℝ)) atTop (𝓝 (Real.pi / 4)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hEven := Real.tendsto_sum_pi_div_four.comp
      (tendsto_atTop_mono (fun k : ℕ ↦ (show k ≤ 2 * k by omega)) tendsto_id)
    have hEven' : Tendsto (fun k : ℕ ↦
        ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ))
        atTop (𝓝 (Real.pi / 4)) := by
      simpa [Function.comp_def] using hEven
    obtain ⟨K, hK⟩ := (hEven'.eventually (Ioi_mem_nhds ha)).exists
    have h := (floorWeight_finite_tendsto (2 * K)).eventually (Ioi_mem_nhds hK)
    filter_upwards [h] with N hN
    exact lt_of_lt_of_le hN
      ((floorWeight_antitone N).alternating_series_le_tendsto
        (floorWeight_alternating_limit N) K)
  · intro b hb
    have hOdd := Real.tendsto_sum_pi_div_four.comp
      (tendsto_atTop_mono (fun k : ℕ ↦ (show k ≤ 2 * k + 1 by omega)) tendsto_id)
    have hOdd' : Tendsto (fun k : ℕ ↦
        ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ))
        atTop (𝓝 (Real.pi / 4)) := by
      simpa [Function.comp_def] using hOdd
    obtain ⟨K, hK⟩ := (hOdd'.eventually (Iio_mem_nhds hb)).exists
    have h := (floorWeight_finite_tendsto (2 * K + 1)).eventually (Iio_mem_nhds hK)
    filter_upwards [h] with N hN
    exact lt_of_le_of_lt
      ((floorWeight_antitone N).tendsto_le_alternating_series
        (floorWeight_alternating_limit N) K) hN

#print axioms characterDivisor_mean
end Erdos975QuadraticArithmetic
