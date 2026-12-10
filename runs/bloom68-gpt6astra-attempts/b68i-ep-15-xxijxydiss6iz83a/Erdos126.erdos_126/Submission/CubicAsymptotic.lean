import FormalConjecturesUtil
import Submission.Extremal

/-!
# Super-logarithmic growth from a cubic cardinality bound

The analytic implication is independent of the prime-counting bound: any
natural-valued function satisfying `n ≤ 32 * (f n)^3 + 2` eventually grows faster
than `log n`. The final wrappers apply this implication to the extremal
pairwise-sum prime count, assuming the corresponding cardinality bound.
-/

namespace Erdos126Aux

open Filter
open scoped BigOperators Topology

/-- An eventual cubic lower bound forces growth faster than the logarithm. -/
theorem tendsto_div_log_of_eventually_cube_bound (f : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop, n ≤ 32 * (f n) ^ 3 + 2) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hlim : Tendsto (fun x : ℝ => (32 * (b * Real.log x) ^ 3 + 2) / x)
      atTop (𝓝 0) := by
    convert
      (((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left (32 * b ^ 3)).add
        (Asymptotics.isLittleO_const_id_atTop (2 : ℝ))).tendsto_div_nhds_zero using 1
    ext x
    simp only [id_eq, mul_pow, mul_assoc]
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (32 * (b * Real.log (n : ℝ)) ^ 3 + 2) / (n : ℝ) < 1 :=
    (hlim.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h, hsmall, eventually_ge_atTop (2 : ℕ)] with n hn hsmall hn2
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsmall' : 32 * (b * Real.log (n : ℝ)) ^ 3 + 2 < (n : ℝ) :=
    (div_lt_one hnpos).mp hsmall
  have hn' : (n : ℝ) ≤ 32 * (f n : ℝ) ^ 3 + 2 := by
    exact_mod_cast hn
  apply (le_div_iff₀ hlog).mpr
  by_contra hlt
  have hcube : (f n : ℝ) ^ 3 ≤ (b * Real.log (n : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_lt (lt_of_not_ge hlt)) 3
  linarith only [hsmall', hn', hcube]

/-- The everywhere-bound version of `tendsto_div_log_of_eventually_cube_bound`. -/
theorem tendsto_div_log_of_cube_bound (f : ℕ → ℕ)
    (h : ∀ n : ℕ, n ≤ 32 * (f n) ^ 3 + 2) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_div_log_of_eventually_cube_bound f (Eventually.of_forall h)

/-- A cardinality bound transfers to the attained canonical minimum. -/
theorem canonicalMin_cube_bound_of_card_cube_bound
    (h : ∀ A : Finset ℕ, A.card ≤ 32 * (sumPrimeCount A) ^ 3 + 2) (n : ℕ) :
    n ≤ 32 * (canonicalMin n) ^ 3 + 2 := by
  obtain ⟨A, hA, hmin⟩ := exists_minimizer n
  simpa only [hA, hmin] using h A

/-- Conditional analytic conclusion for the canonical extremal function. -/
theorem tendsto_canonicalMin_div_log_of_card_cube_bound
    (h : ∀ A : Finset ℕ, A.card ≤ 32 * (sumPrimeCount A) ^ 3 + 2) :
    Tendsto (fun n : ℕ => (canonicalMin n : ℝ) / Real.log (n : ℝ)) atTop atTop :=
  tendsto_div_log_of_cube_bound canonicalMin (canonicalMin_cube_bound_of_card_cube_bound h)

/-- One-call reduction for any extremal function with the inline universal-bound
property. The cubic bound remains an explicit hypothesis. -/
theorem tendsto_div_log_of_isGreatest_of_card_cube_bound (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest
      {m : ℕ | ∀ A : Finset ℕ, A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n))
    (h : ∀ A : Finset ℕ, A.card ≤ 32 * (sumPrimeCount A) ^ 3 + 2) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [eq_canonicalMin_of_isGreatest f hf]
  exact tendsto_canonicalMin_div_log_of_card_cube_bound h

end Erdos126Aux
