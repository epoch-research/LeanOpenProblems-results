import Submission.GPY.ExtendEulerCutoff
import Submission.GPY.MassEulerFactorization
import Submission.GPY.PrimeEulerFactorization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Absolute convergence of the unnormalized GPY Euler product

On any fixed positive vertical line, the unnormalized mass and
prime-conditioned two-variable Euler products converge absolutely.  Their
finite products have a common bound independent of the imaginary parts and
the prime cutoff.  This fixed-line result does not assert a bound uniform as
the real part tends to zero or as the tuple varies.
-/

open Complex Filter Set MeasureTheory Real Finset
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 4000000
namespace GPY.EulerAbsolute
open GPY.RootDensity GPY.SingularSubsets GPY.DivisorExpansion GPY.RootPrime
open GPY.SelbergBridge GPY.LocalIntegral

/-- The vertical line through the positive real number `c`. -/
noncomputable def line (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem line_re (c t : ℝ) : (line c t).re = c := by simp [line]

theorem line_continuous (c : ℝ) : Continuous (line c) := by
  unfold line
  fun_prop

/-- The actual unnormalized lcm Euler factor; nonprimes contribute one. -/
noncomputable def rawFactor (ν : ArithmeticFunction ℝ) (p : ℕ) (s t : ℂ) : ℂ :=
  if p.Prime then
    1 - (ν p : ℂ) * (p : ℂ) ^ (-s) -
      (ν p : ℂ) * (p : ℂ) ^ (-t) + (ν p : ℂ) * (p : ℂ) ^ (-(s + t))
  else 1

/-- A summable majorant for the deviations from one. -/
noncomputable def majorant (C c : ℝ) (p : ℕ) : ℝ :=
  3 * C * (p : ℝ) ^ (-(1 + c))

theorem majorant_nonneg {C : ℝ} (hC : 0 ≤ C) (c : ℝ) (p : ℕ) :
    0 ≤ majorant C c p := by
  unfold majorant
  positivity

theorem summable_majorant (C c : ℝ) (hc : 0 < c) : Summable (majorant C c) := by
  unfold majorant
  exact (Real.summable_nat_rpow.mpr (by linarith : -(1 + c) < -1)).mul_left _

/-- A complex prime power on or to the right of a positive line has the
expected absolute bound. -/
theorem norm_prime_cpow_neg_le {p : ℕ} (hp : p.Prime) (c : ℝ) {s : ℂ}
    (hs : c ≤ s.re) : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-c) := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hp.one_le
  · simp only [Complex.neg_re]
    linarith

/-- The product of the density bound and a prime-power bound equals the
summable comparison power. -/
theorem density_power_identity {p : ℕ} (hp : p.Prime) (c C : ℝ) :
    (C / (p : ℝ)) * (p : ℝ) ^ (-c) = C * (p : ℝ) ^ (-(1 + c)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have he : -(1 + c) = (-1 : ℝ) + (-c) := by ring
  rw [he, Real.rpow_add hp0, Real.rpow_neg_one]
  ring

/-- Each raw Euler factor is `1 + O(C p^(-1-c))`, uniformly in imaginary
parts on the positive line. -/
theorem norm_rawFactor_sub_one_le (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ))
    (p : ℕ) (t u : ℝ) :
    ‖rawFactor ν p (line c t) (line c u) - 1‖ ≤ majorant C c p := by
  by_cases hp : p.Prime
  · have hs := norm_prime_cpow_neg_le hp c (s := line c t) (by simp)
    have ht := norm_prime_cpow_neg_le hp c (s := line c u) (by simp)
    have hst := norm_prime_cpow_neg_le hp c (s := line c t + line c u) (by simp; linarith)
    have hpow0 : 0 ≤ (p : ℝ) ^ (-c) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have ha : ‖(ν p : ℂ) * (p : ℂ) ^ (-line c t)‖ ≤
        C * (p : ℝ) ^ (-(1 + c)) := by
      rw [norm_mul, ← density_power_identity hp c C]
      exact mul_le_mul (hν p hp) hs (norm_nonneg _) (div_nonneg hC (Nat.cast_nonneg p))
    have hb : ‖(ν p : ℂ) * (p : ℂ) ^ (-line c u)‖ ≤
        C * (p : ℝ) ^ (-(1 + c)) := by
      rw [norm_mul, ← density_power_identity hp c C]
      exact mul_le_mul (hν p hp) ht (norm_nonneg _) (div_nonneg hC (Nat.cast_nonneg p))
    have hd : ‖(ν p : ℂ) * (p : ℂ) ^ (-(line c t + line c u))‖ ≤
        C * (p : ℝ) ^ (-(1 + c)) := by
      rw [norm_mul, ← density_power_identity hp c C]
      exact mul_le_mul (hν p hp) hst (norm_nonneg _) (div_nonneg hC (Nat.cast_nonneg p))
    let A := (ν p : ℂ) * (p : ℂ) ^ (-line c t)
    let B := (ν p : ℂ) * (p : ℂ) ^ (-line c u)
    let D := (ν p : ℂ) * (p : ℂ) ^ (-(line c t + line c u))
    have heq : rawFactor ν p (line c t) (line c u) - 1 = -A - B + D := by
      simp only [rawFactor, if_pos hp]
      dsimp [A, B, D]
      ring
    rw [heq]
    have htri := norm_add_le (-A - B) D
    have htri' := norm_sub_le (-A) B
    simp only [norm_neg] at htri'
    dsimp [A, B, D] at *
    unfold majorant
    linarith
  · simp only [rawFactor, if_neg hp, sub_self, norm_zero]
    exact majorant_nonneg hC c p

/-- For any fixed positive line, the raw Euler product converges absolutely. -/
theorem summable_rawFactor_sub_one (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (t u : ℝ) :
    Summable (fun p : ℕ => ‖rawFactor ν p (line c t) (line c u) - 1‖) := by
  exact Summable.of_nonneg_of_le (fun p => norm_nonneg _)
    (fun p => norm_rawFactor_sub_one_le ν C c hC hc hν p t u) (summable_majorant C c hc)

theorem multipliable_rawFactor (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ)) (t u : ℝ) :
    Multipliable (fun p => rawFactor ν p (line c t) (line c u)) := by
  have h := multipliable_one_add_of_summable (summable_rawFactor_sub_one ν C c hC hc hν t u)
  simpa only [add_sub_cancel] using h

/-- A uniform finite-product bound depending only on the line and the
local-density constant. -/
noncomputable def productBound (C c : ℝ) : ℝ := Real.exp (∑' p : ℕ, majorant C c p)

theorem productBound_pos (C c : ℝ) : 0 < productBound C c := Real.exp_pos _

theorem norm_rawFactor_prod_le (ν : ArithmeticFunction ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hν : ∀ p, p.Prime → ‖(ν p : ℂ)‖ ≤ C / (p : ℝ))
    (P : Finset ℕ) (t u : ℝ) :
    ‖∏ p ∈ P, rawFactor ν p (line c t) (line c u)‖ ≤ productBound C c := by
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ P, (1 + majorant C c p) := by
      apply Finset.prod_le_prod (fun p hp => norm_nonneg _)
      intro p hp
      have h := norm_add_le (1 : ℂ) (rawFactor ν p (line c t) (line c u) - 1)
      have hb := norm_rawFactor_sub_one_le ν C c hC hc hν p t u
      simp only [add_sub_cancel, norm_one] at h
      linarith
    _ ≤ Real.exp (∑ p ∈ P, majorant C c p) :=
      Real.prod_one_add_le_exp_sum P (majorant_nonneg hC c)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      exact (summable_majorant C c hc).sum_le_tsum P (fun p hp => majorant_nonneg hC c p)

/-- The occupied residue count never exceeds the number of shifts. -/
theorem card_setResidues_le (p : ℕ) (S : Finset ℕ) : (setResidues p S).card ≤ S.card := by
  exact Finset.card_image_le

/-- The unweighted density has the prime bound `|S|/p`. -/
theorem massDensity_prime_norm_le (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ‖(massDensity S p : ℂ)‖ ≤ (S.card : ℝ) / (p : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (massDensity_nonneg S p),
    massDensity_prime p hp S]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  exact_mod_cast card_setResidues_le p S

/-- The reduced-root count is bounded by the ordinary root count. -/
theorem card_reducedRoots_le_roots (p h : ℕ) (S : Finset ℕ) :
    (reducedRoots p S h).card ≤ (roots p S).card := by
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The prime-conditioned density has the prime bound `2|S|/p`. -/
theorem primeDensity_prime_norm_le (S : Finset ℕ) (h : ℕ) {p : ℕ} (hp : p.Prime) :
    ‖(primeDensity S h p : ℂ)‖ ≤ (2 * (S.card : ℝ)) / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hcard : ((reducedRoots p S h).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (card_reducedRoots_le_roots p h S).trans
      ((card_roots_prime_eq_card_setResidues p hp S).le.trans (card_setResidues_le p S))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeDensity_nonneg S h p),
    primeDensity_apply, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  have h1 : ((reducedRoots p S h).card : ℝ) / ((p : ℝ) - 1) ≤
      (S.card : ℝ) / ((p : ℝ) - 1) := div_le_div_of_nonneg_right hcard hpm1.le
  have h2 : (S.card : ℝ) / ((p : ℝ) - 1) ≤ (2 * (S.card : ℝ)) / (p : ℝ) := by
    apply (div_le_div_iff₀ hpm1 hp0).2
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  norm_num1
  exact h1.trans h2

#print axioms norm_rawFactor_sub_one_le
#print axioms summable_rawFactor_sub_one
#print axioms multipliable_rawFactor
#print axioms norm_rawFactor_prod_le
#print axioms massDensity_prime_norm_le
#print axioms primeDensity_prime_norm_le
end GPY.EulerAbsolute
