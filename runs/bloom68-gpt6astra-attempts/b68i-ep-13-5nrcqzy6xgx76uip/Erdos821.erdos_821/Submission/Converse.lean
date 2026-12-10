import Submission.GoodSum
import Submission.RoughSum
import Submission.SupportWeight

/-!
# The reverse implication for smooth-prime supply

Failure of the finite-set prime supply forces a fixed power saving in all
inverse-totient multiplicities. Together with `Submission.Reduction`, this
identifies the supply condition as equivalent to the original conjecture.
Neither side of that equivalence is asserted here without a hypothesis.
-/

namespace Erdos821Converse

open Erdos821Finite Erdos821Upper Erdos821Reduction Filter
open scoped BigOperators

/-- The rough-prime contribution has an arbitrarily small logarithmic coefficient. -/
theorem rough_sum_affine_log_bound (r : ℕ) (hr : 1 ≤ r) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      (∑ p ∈ roughCandidates n r, weight r p) ≤ C + η * Real.log (n : ℝ) := by
  have hrR : 0 < (2 * (r : ℝ)) := by
    have : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  obtain ⟨C, hC⟩ := support_weight_affine_log_bound (η / (2 * (r : ℝ))) (div_pos hη hrR)
  refine ⟨(2 * (r : ℝ)) * C, ?_⟩
  intro n hn
  calc
    (∑ p ∈ roughCandidates n r, weight r p) ≤
        (2 * (r : ℝ)) * ∑ q ∈ n.primeFactors, (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
      rough_sum_le n r hn hr
    _ ≤ (2 * (r : ℝ)) * (C + (η / (2 * (r : ℝ))) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (hC n hn) hrR.le
    _ = (2 * (r : ℝ)) * C + η * Real.log (n : ℝ) := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hrR.ne']

/-- Convert the finite Euler-product bound into an exponential bound. -/
theorem gLocal_le_exp_sum (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    (gLocal n : ℝ) ≤ (n : ℝ) ^ exponent r *
      Real.exp (∑ p ∈ candidatePrimes n, weight r p) := by
  have hw (p : ℕ) : 0 ≤ weight r p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    (gLocal n : ℝ) ≤ (n : ℝ) ^ exponent r *
        ∏ p ∈ candidatePrimes n, (1 + weight r p) :=
      gLocal_le_rankin hn (exponent_pos hr)
    _ ≤ (n : ℝ) ^ exponent r *
        ∏ p ∈ candidatePrimes n, Real.exp (weight r p) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      apply Finset.prod_le_prod
      · intro p _
        linarith [hw p]
      · intro p _
        simpa only [add_comm] using Real.add_one_le_exp (weight r p)
    _ = (n : ℝ) ^ exponent r *
        Real.exp (∑ p ∈ candidatePrimes n, weight r p) := by rw [Real.exp_sum]

/-- Failure of the prime-supply assertion forces a uniform fixed power saving. -/
theorem power_saving_of_not_supply (h : ¬ SmoothPrimeSupply) :
    ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ n : ℕ, 0 < n → (gLocal n : ℝ) ≤ C * (n : ℝ) ^ a := by
  obtain ⟨r, hr, Cg, hCg⟩ := bounded_good_sum_of_not_supply h
  have hr1 : 1 ≤ r := by omega
  have hs0 := exponent_pos hr1
  have hs1 := exponent_lt_one hr1
  let η := (1 - exponent r) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨Cr, hCr⟩ := rough_sum_affine_log_bound r hr1 η hη
  refine ⟨exponent r + η, Real.exp (Cg + Cr), by linarith, ?_, Real.exp_pos _, ?_⟩
  · dsimp [η]
    linarith
  intro n hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : (∑ p ∈ candidatePrimes n, weight r p) ≤
      Cg + Cr + η * Real.log (n : ℝ) := by
    rw [sum_candidate_weights]
    linarith [hCg n, hCr n hn]
  calc
    (gLocal n : ℝ) ≤ (n : ℝ) ^ exponent r *
        Real.exp (∑ p ∈ candidatePrimes n, weight r p) :=
      gLocal_le_exp_sum n r hn hr1
    _ ≤ (n : ℝ) ^ exponent r * Real.exp (Cg + Cr + η * Real.log (n : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum)
        (Real.rpow_nonneg hnR.le _)
    _ = Real.exp (Cg + Cr) * (n : ℝ) ^ (exponent r + η) := by
      rw [Real.exp_add, Real.rpow_add hnR, Real.rpow_def_of_pos hnR η]
      rw [mul_comm η (Real.log (n : ℝ))]
      ring

/-- A fixed power-saving bound contradicts the quantified infinitude statement. -/
theorem not_conjecture_of_power_saving (a C : ℝ) (ha : a < 1)
    (hbound : ∀ n : ℕ, 0 < n → (gLocal n : ℝ) ≤ C * (n : ℝ) ^ a) :
    ¬ (∀ ε > (0 : ℝ), {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite) := by
  intro h
  let δ := (1 - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := (htend.eventually_ge_atTop C).exists_forall_of_atTop
  obtain ⟨n, hgn, hn⟩ := (h δ hδ).exists_gt N
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hle : (gLocal n : ℝ) ≤ (n : ℝ) ^ (1 - δ) := by
    calc
      (gLocal n : ℝ) ≤ C * (n : ℝ) ^ a := hbound n hn0
      _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right (hN n hn.le) (Real.rpow_nonneg hnR.le _)
      _ = (n : ℝ) ^ (δ + a) := (Real.rpow_add hnR δ a).symm
      _ = (n : ℝ) ^ (1 - δ) := by congr 1; dsimp [δ]; ring
  exact not_lt_of_ge hle hgn

/-- The conjecture implies the finite-set smooth-prime supply condition. -/
theorem smooth_prime_supply_of_conjecture
    (h : ∀ ε > (0 : ℝ), {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite) :
    SmoothPrimeSupply := by
  by_contra hsupply
  obtain ⟨a, C, _, ha, _, hb⟩ := power_saving_of_not_supply hsupply
  exact not_conjecture_of_power_saving a C ha hb h

/-- Exact equivalence, with no assumed prime-distribution result. -/
theorem conjecture_iff_smooth_prime_supply :
    (∀ ε > (0 : ℝ), {n : ℕ | (gLocal n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite) ↔
      SmoothPrimeSupply :=
  ⟨smooth_prime_supply_of_conjecture, conjecture_of_smooth_prime_supply⟩

end Erdos821Converse
