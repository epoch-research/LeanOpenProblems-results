import Submission.GPY.FiniteEuler

/-!
# The two-variable finite GPY Euler product

We specialize the abstract finite lcm product to complex Dirichlet kernels
and the actual mass and prime-conditioned root densities.  This rigorously
identifies the Euler factors appearing in the analytic GPY local-sum
calculation, including inadmissible and degenerate tuples.  It does not
assert an infinite Dirichlet-series identity, a contour integral, or an
asymptotic evaluation of the truncated logarithmic weights.
-/

open Finset Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

set_option maxHeartbeats 2000000

namespace GPY.LocalEuler

open GPY.FiniteEuler GPY.RootDensity

/-- Extend a real arithmetic function to complex values. -/
noncomputable def complexify (ν : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (ν n : ℂ), by simp⟩

@[simp] theorem complexify_apply (ν : ArithmeticFunction ℝ) (n : ℕ) :
    complexify ν n = (ν n : ℂ) := rfl

/-- Complexification preserves multiplicativity. -/
theorem complexify_multiplicative (ν : ArithmeticFunction ℝ) (hν : ν.IsMultiplicative) :
    (complexify ν).IsMultiplicative := by
  constructor
  · simp [hν.map_one]
  · intro m n hcop
    simp only [complexify_apply, hν.map_mul_of_coprime hcop, Complex.ofReal_mul]

/-- Complex powers of a finite product of natural numbers separate into
individual complex powers. -/
theorem nat_prod_cpow (P : Finset ℕ) (z : ℂ) :
    (((∏ p ∈ P, p : ℕ) : ℕ) : ℂ) ^ z = ∏ p ∈ P, ((p : ℂ) ^ z) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have h := Complex.natCast_mul_natCast_cpow p (∏ q ∈ P, q) z
    simpa only [Function.id_def, Nat.cast_mul, ih] using h

/-- For a squarefree divisor, the prime-factor Dirichlet kernel is the
usual complex power. -/
theorem pf_cpow (z : ℂ) {d : ℕ} (hd : Squarefree d) :
    pf (fun p => (p : ℂ) ^ z) d = (d : ℂ) ^ z := by
  rw [pf_of_ne_zero _ hd.ne_zero, ← nat_prod_cpow, Nat.prod_primeFactors_of_squarefree hd]

/-- Finite two-variable Euler product for an arbitrary real multiplicative
lcm density.  Unlike an infinite Dirichlet series, this identity has no
convergence restrictions on the two complex parameters. -/
theorem finite_dirichlet_euler (W : ℕ) (hW : Squarefree W)
    (ν : ArithmeticFunction ℝ) (hν : ν.IsMultiplicative) (s t : ℂ) :
    (∑ d ∈ W.divisors, ∑ e ∈ W.divisors,
      ((μ d : ℤ) : ℂ) * (d : ℂ) ^ (-s) *
        (((μ e : ℤ) : ℂ) * (e : ℂ) ^ (-t)) * (ν (Nat.lcm d e) : ℂ)) =
      ∏ p ∈ W.primeFactors,
        (1 - (ν p : ℂ) * (p : ℂ) ^ (-s) - (ν p : ℂ) * (p : ℂ) ^ (-t) +
          (ν p : ℂ) * (p : ℂ) ^ (-(s + t))) := by
  classical
  have h := finite_mobius_density_euler W hW
    (fun p => (p : ℂ) ^ (-s)) (fun p => (p : ℂ) ^ (-t))
    (complexify ν) (complexify_multiplicative ν hν)
  have hleft :
      (∑ d ∈ W.divisors, ∑ e ∈ W.divisors,
        (((μ d : ℤ) : ℂ) * pf (fun p => (p : ℂ) ^ (-s)) d) *
          (((μ e : ℤ) : ℂ) * pf (fun p => (p : ℂ) ^ (-t)) e) *
            complexify ν (Nat.lcm d e)) =
      ∑ d ∈ W.divisors, ∑ e ∈ W.divisors,
        ((μ d : ℤ) : ℂ) * (d : ℂ) ^ (-s) *
          (((μ e : ℤ) : ℂ) * (e : ℂ) ^ (-t)) * (ν (Nat.lcm d e) : ℂ) := by
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    have hds : Squarefree d := hW.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    have hes : Squarefree e := hW.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
    rw [pf_cpow _ hds, pf_cpow _ hes, complexify_apply]
  rw [hleft] at h
  rw [h]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  simp only [complexify_apply]
  rw [show -(s + t) = -s + -t by ring, Complex.cpow_add _ _ hp0]
  ring

/-- The finite Euler product for the mass-density lcm sum. -/
theorem finite_mass_euler (R : ℕ) (S : Finset ℕ) (s t : ℂ) :
    (∑ d ∈ (primorial R).divisors, ∑ e ∈ (primorial R).divisors,
      ((μ d : ℤ) : ℂ) * (d : ℂ) ^ (-s) *
        (((μ e : ℤ) : ℂ) * (e : ℂ) ^ (-t)) *
          (massDensity S (Nat.lcm d e) : ℂ)) =
      ∏ p ∈ (primorial R).primeFactors,
        (1 - (massDensity S p : ℂ) * (p : ℂ) ^ (-s) -
          (massDensity S p : ℂ) * (p : ℂ) ^ (-t) +
          (massDensity S p : ℂ) * (p : ℂ) ^ (-(s + t))) :=
  finite_dirichlet_euler (primorial R) (squarefree_primorial R)
    (massDensity S) (massDensity_multiplicative S) s t

/-- The finite Euler product for the prime-conditioned lcm sum, valid for
both inside and outside shifts. -/
theorem finite_prime_euler (R h : ℕ) (S : Finset ℕ) (s t : ℂ) :
    (∑ d ∈ (primorial R).divisors, ∑ e ∈ (primorial R).divisors,
      ((μ d : ℤ) : ℂ) * (d : ℂ) ^ (-s) *
        (((μ e : ℤ) : ℂ) * (e : ℂ) ^ (-t)) *
          (primeDensity S h (Nat.lcm d e) : ℂ)) =
      ∏ p ∈ (primorial R).primeFactors,
        (1 - (primeDensity S h p : ℂ) * (p : ℂ) ^ (-s) -
          (primeDensity S h p : ℂ) * (p : ℂ) ^ (-t) +
          (primeDensity S h p : ℂ) * (p : ℂ) ^ (-(s + t))) :=
  finite_dirichlet_euler (primorial R) (squarefree_primorial R)
    (primeDensity S h) (primeDensity_multiplicative S h) s t

#print axioms complexify_multiplicative
#print axioms nat_prod_cpow
#print axioms pf_cpow
#print axioms finite_dirichlet_euler
#print axioms finite_mass_euler
#print axioms finite_prime_euler

end GPY.LocalEuler
