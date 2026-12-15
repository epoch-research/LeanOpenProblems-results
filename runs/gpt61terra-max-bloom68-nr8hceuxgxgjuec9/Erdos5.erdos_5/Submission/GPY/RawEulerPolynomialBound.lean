import Submission.GPY.UniformRawEuler
import Submission.GPY.PrimeReciprocal

/-!
# Polynomial global bounds for raw GPY Euler products

On the vertical line `Re s = 1/L`, both raw local Euler products are bounded
by a fixed power of `L`, uniformly in all imaginary frequencies and all
fixed-size tuples.  Unlike the earlier fixed-line bound, this uses only the
prime terms in the Euler product and the elementary pole bound for zeta, and
is polynomial rather than exponential in `L`.  It is a prerequisite for
controlling Fourier tails of sufficiently smooth sieve weights.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.RawEulerPolynomialBound
open GPY.EulerAbsolute GPY.EulerLimit GPY.PrimeReciprocal GPY.RootDensity

/-- A raw Euler product whose prime density is bounded by `D/p` has a
polynomial-in-`L` bound, uniformly in both vertical frequencies. -/
theorem raw_product_polynomial_bound :
    ∃ C : ℝ, 1 < C ∧ ∀ (D : ℕ) (ν : ArithmeticFunction ℝ),
      (∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ (D : ℝ) / (p : ℝ)) →
      ∀ (L : ℝ), 1 ≤ L → ∀ t u : ℝ,
        ‖rawProduct ν (1 / L) t u‖ ≤ (C * L) ^ (3 * D) := by
  obtain ⟨C, hC, hζ⟩ := zeta_real_pole_upper
  refine ⟨C, hC, ?_⟩
  intro D ν hν L hL t u
  let c : ℝ := 1 / L
  let Z : ℝ := (riemannZeta (((1 + c : ℝ) : ℂ))).re
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; exact (div_le_one hL0).2 hL
  have hZ0 : 0 < Z := riemannZeta_re_pos_of_one_lt (by linarith)
  have hZbound : Z ≤ C * L := by
    calc
      _ ≤ C / c := hζ c hc0 hc1
      _ = C * L := by dsimp [c]; field_simp
  have hCL : 0 < C * L := by positivity
  have hlogZ : Real.log Z ≤ Real.log (C * L) := Real.log_le_log hZ0 hZbound
  let f : ℕ → ℂ := fun p => rawFactor ν p (line c t) (line c u)
  have hfm : Multipliable f := multipliable_rawFactor ν D c (Nat.cast_nonneg D) hc0 hν t u
  have hfin (P : Finset ℕ) : ‖∏ p ∈ P, f p‖ ≤ (C * L) ^ (3 * D) := by
    classical
    let Q := P.filter Nat.Prime
    have hprod : (∏ p ∈ P, f p) = ∏ p ∈ Q, f p := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p hp
      by_cases hprime : p.Prime
      · simp [hprime]
      · simp [f, rawFactor, hprime]
    have hsum : (∑ p ∈ Q, majorant D c p) ≤
        (3 * (D : ℝ)) * Real.log Z := by
      have hprime : (∑ p ∈ Q, 1 / (p : ℝ) ^ (1 + c)) ≤ Real.log Z := by
        apply sum_prime_rpow_le_log_zeta (by linarith) Q
        intro p hp
        exact (Finset.mem_filter.mp hp).2
      have heq : (∑ p ∈ Q, majorant D c p) =
          (3 * (D : ℝ)) * ∑ p ∈ Q, 1 / (p : ℝ) ^ (1 + c) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        unfold majorant
        rw [Real.rpow_neg hp0.le]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hprime (by positivity)
    have hmajor : ‖∏ p ∈ Q, f p‖ ≤ Real.exp (∑ p ∈ Q, majorant D c p) := by
      rw [norm_prod]
      calc
        _ ≤ ∏ p ∈ Q, (1 + majorant D c p) := by
          apply Finset.prod_le_prod (fun p hp => norm_nonneg _)
          intro p hp
          have htri := norm_add_le (1 : ℂ) (f p - 1)
          have hb := norm_rawFactor_sub_one_le ν D c (Nat.cast_nonneg D) hc0 hν p t u
          simp only [add_sub_cancel, norm_one] at htri
          dsimp [f] at htri
          linarith
        _ ≤ Real.exp (∑ p ∈ Q, majorant D c p) :=
          Real.prod_one_add_le_exp_sum Q (majorant_nonneg (Nat.cast_nonneg D) c)
    have hexp : Real.exp ((3 * (D : ℝ)) * Real.log (C * L)) = (C * L) ^ (3 * D) := by
      rw [show (3 * (D : ℝ)) = ((3 * D : ℕ) : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hCL]
    rw [hprod]
    calc
      _ ≤ Real.exp (∑ p ∈ Q, majorant D c p) := hmajor
      _ ≤ Real.exp ((3 * (D : ℝ)) * Real.log Z) := Real.exp_le_exp.mpr hsum
      _ ≤ Real.exp ((3 * (D : ℝ)) * Real.log (C * L)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hlogZ (by positivity)
      _ = _ := hexp
  have hlim := hfm.tendsto_prod_tprod_nat
  have htarget : ‖rawProduct ν (1 / L) t u‖ = ‖∏' p : ℕ, f p‖ := rfl
  rw [htarget]
  apply le_of_tendsto hlim.norm
  filter_upwards [] with N
  exact hfin (Finset.range N)

/-- The mass raw product is `O_k(L^(3k))`, uniformly over all tuples and
frequencies. -/
theorem mass_raw_polynomial_bound :
    ∃ C : ℝ, 1 < C ∧ ∀ (k : ℕ) (S : Finset ℕ), S.card = k →
      ∀ (L : ℝ), 1 ≤ L → ∀ t u : ℝ,
        ‖rawProduct (massDensity S) (1 / L) t u‖ ≤ (C * L) ^ (3 * k) := by
  obtain ⟨C, hC, hbound⟩ := raw_product_polynomial_bound
  refine ⟨C, hC, ?_⟩
  intro k S hk L hL t u
  apply hbound k (massDensity S) _ L hL t u
  intro p hp
  simpa only [hk] using massDensity_prime_norm_le S hp

/-- The prime-conditioned raw product is `O_k(L^(6k))`, uniformly over all
shifts, tuples, and frequencies. -/
theorem prime_raw_polynomial_bound :
    ∃ C : ℝ, 1 < C ∧ ∀ (k : ℕ) (S : Finset ℕ), S.card = k → ∀ h : ℕ,
      ∀ (L : ℝ), 1 ≤ L → ∀ t u : ℝ,
        ‖rawProduct (primeDensity S h) (1 / L) t u‖ ≤ (C * L) ^ (6 * k) := by
  obtain ⟨C, hC, hbound⟩ := raw_product_polynomial_bound
  refine ⟨C, hC, ?_⟩
  intro k S hk h L hL t u
  have hh := hbound (2 * k) (primeDensity S h) (by
    intro p hp
    simpa only [hk, Nat.cast_mul, Nat.cast_ofNat] using primeDensity_prime_norm_le S h hp) L hL t u
  simpa only [show 3 * (2 * k) = 6 * k by omega] using hh

#print axioms raw_product_polynomial_bound
#print axioms mass_raw_polynomial_bound
#print axioms prime_raw_polynomial_bound
end GPY.RawEulerPolynomialBound
