import Submission.GPY.SelbergBridge

/-!
# Selberg diagonalization without nondegeneracy assumptions

This file proves a division-free finite diagonalization for an arbitrary
multiplicative density on a squarefree modulus.  Unlike `BoundingSieve`, the
final identity permits local densities equal to zero or one.  The proof
approximates the local factors by strict densities, invokes Mathlib's finite
Selberg identity, and passes to the limit in finite sums and products.  This
is an algebraic identity, not a GPY asymptotic estimate.
-/

open Finset Filter
open scoped BigOperators Topology

set_option maxHeartbeats 2000000

namespace GPY.GenericDiagonal

/-- The lcm quadratic form over the divisors of a finite sieve modulus. -/
noncomputable def localQuadratic (W : ℕ) (ν : ArithmeticFunction ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ W.divisors, ∑ e ∈ W.divisors, w d * w e * ν (Nat.lcm d e)

/-- Division-free version of the Selberg diagonal form. -/
noncomputable def localDiagonal (W : ℕ) (ν : ArithmeticFunction ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ r ∈ W.divisors,
    (ν r * ∏ p ∈ r.primeFactors, (1 - ν p)) *
      (∑ d ∈ W.divisors, if r ∣ d then w d * ν (d / r) else 0) ^ 2

/-- A bounding-sieve package for a strictly nondegenerate multiplicative
local density, with irrelevant support and weights set to zero. -/
noncomputable def strictSieve (W : ℕ) (hW : Squarefree W) (ν : ArithmeticFunction ℝ)
    (hmult : ν.IsMultiplicative)
    (hpos : ∀ p, p.Prime → p ∣ W → 0 < ν p)
    (hlt : ∀ p, p.Prime → p ∣ W → ν p < 1) : BoundingSieve where
  support := ∅
  prodPrimes := W
  prodPrimes_squarefree := hW
  weights := fun _ => 0
  weights_nonneg := by intro n; simp
  totalMass := 0
  nu := ν
  nu_mult := hmult
  nu_pos_of_prime := hpos
  nu_lt_one_of_prime := hlt

/-- The sieve's main sum is exactly the lcm quadratic form. -/
theorem strictSieve_main_eq_quadratic (s : BoundingSieve) (w : ℕ → ℝ) :
    s.mainSum (BoundingSieve.lambdaSquared w) = localQuadratic s.prodPrimes s.nu w := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_sum_mul]
  unfold localQuadratic
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  have hddiv : d ∣ s.prodPrimes := (Nat.mem_divisors.mp hd).1
  have hgcd : Nat.gcd d e ∣ s.prodPrimes := (Nat.gcd_dvd_left d e).trans hddiv
  have hν : s.nu (Nat.gcd d e) ≠ 0 := (BoundingSieve.nu_pos_of_dvd_prodPrimes hgcd).ne'
  have hlcm := s.nu_mult.map_lcm hν
  rw [hlcm]
  ring

/-- The usual Selberg inner sum contains a factor `ν(r)` which can be
removed without any division by the individual `ν(d)`. -/
theorem strictSieve_inner_factor (s : BoundingSieve) (w : ℕ → ℝ) (r : ℕ)
    (hr : r ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if r ∣ d then s.nu d * w d else 0) =
      s.nu r * ∑ d ∈ s.prodPrimes.divisors, if r ∣ d then w d * s.nu (d / r) else 0 := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hrd : r ∣ d
  · have hdsf : Squarefree d := BoundingSieve.squarefree_of_mem_divisors_prodPrimes hd
    have hcop : Nat.Coprime (d / r) r := by
      apply Nat.coprime_of_squarefree_mul
      simpa only [Nat.div_mul_cancel hrd] using hdsf
    have hmap : s.nu d = s.nu (d / r) * s.nu r := by
      simpa only [Nat.div_mul_cancel hrd] using s.nu_mult.map_mul_of_coprime hcop
    simp only [if_pos hrd]
    rw [hmap]
    ring
  · simp [hrd]

/-- The strict Selberg identity in a division-free form. -/
theorem strictSieve_quadratic_eq_diagonal (s : BoundingSieve) (w : ℕ → ℝ) :
    localQuadratic s.prodPrimes s.nu w = localDiagonal s.prodPrimes s.nu w := by
  classical
  rw [← strictSieve_main_eq_quadratic s w,
    BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  unfold localDiagonal
  apply Finset.sum_congr rfl
  intro r hr
  have hrdiv : r ∣ s.prodPrimes := (Nat.mem_divisors.mp hr).1
  have hν : s.nu r ≠ 0 := (BoundingSieve.nu_pos_of_dvd_prodPrimes hrdiv).ne'
  rw [strictSieve_inner_factor s w r hr, BoundingSieve.selbergTerms_apply,
    mul_inv, Finset.prod_inv_distrib, inv_inv]
  field_simp
  <;> ring

/-- Move every local prime density linearly toward `1/2`.  At zero this
recovers a multiplicative density on all squarefree arguments. -/
noncomputable def perturb (ν : ArithmeticFunction ℝ) (t : ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => (1 - t) * ν p + t / 2)

theorem perturb_multiplicative (ν : ArithmeticFunction ℝ) (t : ℝ) :
    (perturb ν t).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem perturb_prime (ν : ArithmeticFunction ℝ) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    perturb ν t p = (1 - t) * ν p + t / 2 := by
  simp [perturb, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

/-- The perturbation at zero agrees with the original density on every
squarefree argument. -/
theorem perturb_zero (ν : ArithmeticFunction ℝ) (hmult : ν.IsMultiplicative)
    {d : ℕ} (hd : Squarefree d) : perturb ν 0 d = ν d := by
  rw [perturb, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero]
  simp only [sub_zero, one_mul, zero_div, add_zero]
  exact hmult.prod_primeFactors hd

/-- For a fixed argument the perturbed density is a continuous polynomial in
the perturbation parameter. -/
theorem continuous_perturb (ν : ArithmeticFunction ℝ) (d : ℕ) :
    Continuous (fun t : ℝ => perturb ν t d) := by
  by_cases hd : d = 0
  · subst d
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · simp only [perturb, ArithmeticFunction.prodPrimeFactors_apply hd]
    apply continuous_finsetProd
    intro p hp
    fun_prop

/-- The perturbed lcm quadratic form is continuous in the perturbation. -/
theorem continuous_localQuadratic (W : ℕ) (ν : ArithmeticFunction ℝ) (w : ℕ → ℝ) :
    Continuous (fun t : ℝ => localQuadratic W (perturb ν t) w) := by
  unfold localQuadratic
  apply continuous_finsetSum
  intro d hd
  apply continuous_finsetSum
  intro e he
  exact continuous_const.mul (continuous_perturb ν (Nat.lcm d e))

/-- The division-free diagonal form is also continuous in the perturbation. -/
theorem continuous_localDiagonal (W : ℕ) (ν : ArithmeticFunction ℝ) (w : ℕ → ℝ) :
    Continuous (fun t : ℝ => localDiagonal W (perturb ν t) w) := by
  classical
  unfold localDiagonal
  apply continuous_finsetSum
  intro r hr
  apply Continuous.mul
  · apply Continuous.mul (continuous_perturb ν r)
    apply continuous_finsetProd
    intro p hp
    exact continuous_const.sub (continuous_perturb ν p)
  · apply Continuous.pow
    apply continuous_finsetSum
    intro d hd
    by_cases hrd : r ∣ d
    · simp only [if_pos hrd]
      exact continuous_const.mul (continuous_perturb ν (d / r))
    · simp only [if_neg hrd]
      exact continuous_const

/-- For strictly positive perturbation below one, densities in `[0,1]`
become strictly positive and strictly below one. -/
theorem perturb_prime_bounds (ν : ArithmeticFunction ℝ) (t : ℝ)
    (ht : 0 < t) (ht1 : t < 1) {p : ℕ} (hp : p.Prime)
    (hν0 : 0 ≤ ν p) (hν1 : ν p ≤ 1) :
    0 < perturb ν t p ∧ perturb ν t p < 1 := by
  rw [perturb_prime ν t hp]
  have hprod : 0 ≤ (1 - t) * ν p := mul_nonneg (by linarith) hν0
  have hupper : (1 - t) * ν p ≤ 1 - t := by
    have h := mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ 1 - ν p by linarith)
    nlinarith
  constructor <;> linarith

/-- At a strict perturbation the ordinary Selberg sieve proves the
quadratic/diagonal identity. -/
theorem perturb_quadratic_eq_diagonal (W : ℕ) (hW : Squarefree W)
    (ν : ArithmeticFunction ℝ) (w : ℕ → ℝ)
    (hν : ∀ p, p.Prime → p ∣ W → 0 ≤ ν p ∧ ν p ≤ 1)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    localQuadratic W (perturb ν t) w = localDiagonal W (perturb ν t) w := by
  let s := strictSieve W hW (perturb ν t) (perturb_multiplicative ν t)
    (fun p hp hd => (perturb_prime_bounds ν t ht ht1 hp (hν p hp hd).1 (hν p hp hd).2).1)
    (fun p hp hd => (perturb_prime_bounds ν t ht ht1 hp (hν p hp hd).1 (hν p hp hd).2).2)
  exact strictSieve_quadratic_eq_diagonal s w

/-- The perturbation tends to zero through values in `(0,1)`. -/
theorem tendsto_perturbation :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp htop

/-- Division-free Selberg diagonalization, including local densities equal
to zero or one. -/
theorem quadratic_eq_diagonal (W : ℕ) (hW : Squarefree W)
    (ν : ArithmeticFunction ℝ) (hmult : ν.IsMultiplicative) (w : ℕ → ℝ)
    (hν : ∀ p, p.Prime → p ∣ W → 0 ≤ ν p ∧ ν p ≤ 1) :
    localQuadratic W ν w = localDiagonal W ν w := by
  have hquad0 : localQuadratic W (perturb ν 0) w = localQuadratic W ν w := by
    unfold localQuadratic
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    have hddiv : d ∣ W := (Nat.mem_divisors.mp hd).1
    have hediv : e ∣ W := (Nat.mem_divisors.mp he).1
    have hsf : Squarefree (Nat.lcm d e) := Squarefree.squarefree_of_dvd
      (Nat.lcm_dvd hddiv hediv) hW
    rw [perturb_zero ν hmult hsf]
  have hdiag0 : localDiagonal W (perturb ν 0) w = localDiagonal W ν w := by
    unfold localDiagonal
    apply Finset.sum_congr rfl
    intro r hr
    have hrdiv : r ∣ W := (Nat.mem_divisors.mp hr).1
    have hrsf : Squarefree r := Squarefree.squarefree_of_dvd hrdiv hW
    have hp : (∏ p ∈ r.primeFactors, (1 - (perturb ν 0) p)) =
        ∏ p ∈ r.primeFactors, (1 - ν p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpsf : Squarefree p := (Nat.prime_of_mem_primeFactors hp).squarefree
      rw [perturb_zero ν hmult hpsf]
    have hs : (∑ d ∈ W.divisors, if r ∣ d then w d * (perturb ν 0) (d / r) else 0) =
        ∑ d ∈ W.divisors, if r ∣ d then w d * ν (d / r) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hrd : r ∣ d
      · simp only [if_pos hrd]
        have hddiv : d ∣ W := (Nat.mem_divisors.mp hd).1
        have hdsf : Squarefree d := Squarefree.squarefree_of_dvd hddiv hW
        have hquot : Squarefree (d / r) := Squarefree.squarefree_of_dvd
          (Nat.div_dvd_of_dvd hrd) hdsf
        rw [perturb_zero ν hmult hquot]
      · simp [hrd]
    rw [perturb_zero ν hmult hrsf, hp, hs]
  have hl := ((continuous_localQuadratic W ν w).tendsto 0).comp tendsto_perturbation
  have hr := ((continuous_localDiagonal W ν w).tendsto 0).comp tendsto_perturbation
  rw [hquad0] at hl
  rw [hdiag0] at hr
  have heq : (fun n : ℕ => localQuadratic W (perturb ν (1 / ((n : ℝ) + 2))) w) =
      fun n : ℕ => localDiagonal W (perturb ν (1 / ((n : ℝ) + 2))) w := by
    funext n
    have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hsmall : 1 / ((n : ℝ) + 2) < 1 := by
      apply (div_lt_one (by positivity)).2
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact perturb_quadratic_eq_diagonal W hW ν w hν _ hp hsmall
  change Tendsto (fun n : ℕ => localQuadratic W (perturb ν (1 / ((n : ℝ) + 2))) w)
    atTop (𝓝 (localQuadratic W ν w)) at hl
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

#print axioms strictSieve_quadratic_eq_diagonal
#print axioms perturb_quadratic_eq_diagonal
#print axioms quadratic_eq_diagonal

end GPY.GenericDiagonal
