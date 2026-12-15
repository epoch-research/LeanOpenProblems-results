import Submission.GPY.MassEulerFactorization
import Submission.GPY.LocalPerturbation

/-!
# Prime-conditioned GPY Euler product near the origin

For each fixed tuple and distinguished shift, we prove locally uniform
convergence of the normalized prime-conditioned lcm Euler product on the
same open region as the mass product.  The generic local occupancy differs
from an integer by `O(1/p)` because of the denominator `p-1`; this is
handled by the quadratic perturbation bound.  These estimates depend on the
fixed tuple and do not evaluate the truncated GPY divisor sums uniformly in
a growing window.
-/

open Complex Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius

set_option maxHeartbeats 4000000

namespace GPY.PrimeEulerAnalytic

open GPY.LocalAnalytic GPY.MassEulerAnalytic GPY.SingularConvergence GPY.SingularSubsets
open GPY.RootDensity GPY.EulerAtZero GPY.LocalEuler

/-- Effective number of occupied reduced classes at a large prime. -/
def degree (S : Finset ℕ) (h : ℕ) : ℕ := (insert h S).card - 1

theorem degree_add_one (S : Finset ℕ) (h : ℕ) : degree S h + 1 = (insert h S).card := by
  have hcard : 0 < (insert h S).card := Finset.card_pos.mpr ⟨h, Finset.mem_insert_self _ _⟩
  unfold degree
  omega

/-- Outside the finite set of small or colliding primes, the reduced density
is `degree/(p-1)` for both inside and outside shifts. -/
theorem primeDensity_eq_generic (S : Finset ℕ) (h : ℕ) {p : ℕ} (hp : p.Prime)
    (hsup : (insert h S).sup id < p) :
    primeDensity S h p = (degree S h : ℝ) / ((p : ℝ) - 1) := by
  rw [primeDensity_prime p hp S h, setResidues_eq_of_sup_lt (insert h S) p hsup]
  have hdeg : (degree S h : ℝ) + 1 = ((insert h S).card : ℝ) := by
    exact_mod_cast degree_add_one S h
  congr 1
  linarith

/-- The prime reciprocal is at most the comparison function `p^(-3/4)`. -/
theorem inv_le_rho {p : ℕ} (hp : 1 ≤ p) : 1 / (p : ℝ) ≤ rho p := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h := Real.rpow_le_rpow_of_exponent_le hpR
    (show (-1 : ℝ) ≤ -(3 / 4 : ℝ) by norm_num)
  simpa only [rho, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_one, one_div] using h

/-- For large noncolliding primes, the occupancy `p * ν(p)` differs from the
generic integer degree by at most `2*degree*p^(-3/4)`. -/
theorem occupancy_perturbation_le (S : Finset ℕ) (h : ℕ) {p : ℕ}
    (hp : p.Prime) (hsup : (insert h S).sup id < p) :
    ‖(p : ℂ) * (primeDensity S h p : ℂ) - (degree S h : ℂ)‖ ≤
      (2 * (degree S h : ℝ)) * rho p := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hreal : (p : ℝ) * primeDensity S h p - (degree S h : ℝ) =
      (degree S h : ℝ) / ((p : ℝ) - 1) := by
    rw [primeDensity_eq_generic S h hp hsup]
    field_simp
    ring
  have hcomplex : (p : ℂ) * (primeDensity S h p : ℂ) - (degree S h : ℂ) =
      (((degree S h : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [hcomplex, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpm1.le)]
  have hrecip : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
    apply (div_le_div_iff₀ hpm1 hp0).2
    linarith
  calc
    (degree S h : ℝ) / ((p : ℝ) - 1) =
        (degree S h : ℝ) * (1 / ((p : ℝ) - 1)) := by ring
    _ ≤ (degree S h : ℝ) * (2 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hrecip (Nat.cast_nonneg _)
    _ = (2 * (degree S h : ℝ)) * (1 / (p : ℝ)) := by ring
    _ ≤ (2 * (degree S h : ℝ)) * rho p :=
      mul_le_mul_of_nonneg_left (inv_le_rho hp.one_le) (by positivity)

/-- The actual prime-conditioned factor, with nonprimes replaced by one. -/
noncomputable def factor (S : Finset ℕ) (h p : ℕ) (z : ℂ × ℂ) : ℂ :=
  if p.Prime then
    perturbedNumerator (degree S h) ((p : ℂ) * (primeDensity S h p : ℂ))
      (kernel p z.1) (kernel p z.2) (kernel p (z.1 + z.2)) /
        denominator (degree S h) (kernel p z.1) (kernel p z.2)
  else 1

/-- Summable-tail constant for a fixed effective degree. -/
noncomputable def primeBound (k : ℕ) : ℝ :=
  normalizedBound k + perturbBound k * (2 * (k : ℝ))

theorem primeBound_nonneg (k : ℕ) : 0 ≤ primeBound k := by
  unfold primeBound
  exact add_nonneg (normalizedBound_nonneg k)
    (mul_nonneg (perturbBound_nonneg k) (by positivity))

/-- Uniform quadratic decay for the prime-conditioned factors, once the
prime is larger than all shifts of this fixed augmented tuple. -/
theorem eventually_factor_bound (S : Finset ℕ) (h : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ z ∈ region,
      ‖factor S h p z - 1‖ ≤ primeBound (degree S h) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (max 4 ((insert h S).sup id + 1))] with p hp z hz
  have hp4 : 4 ≤ p := (le_max_left _ _).trans hp
  have hsup : (insert h S).sup id < p := by
    have := (le_max_right 4 ((insert h S).sup id + 1)).trans hp
    omega
  have hp2 : 2 ≤ p := by omega
  rcases hz with ⟨hs, ht, hst⟩
  by_cases hprime : p.Prime
  · simp only [factor, if_pos hprime]
    let k := degree S h
    let v : ℂ := (p : ℂ) * (primeDensity S h p : ℂ)
    let a := kernel p z.1
    let b := kernel p z.2
    let c := kernel p (z.1 + z.2)
    have ha : ‖a‖ ≤ rho p := norm_kernel_le_rho hp2 hs.le
    have hb : ‖b‖ ≤ rho p := norm_kernel_le_rho hp2 ht.le
    have hc : ‖c‖ ≤ rho p := norm_kernel_le_rho hp2 hst.le
    have hv : ‖v - (k : ℂ)‖ ≤ (2 * (k : ℝ)) * rho p :=
      occupancy_perturbation_le S h hprime hsup
    have hpert := perturbed_factor_difference_le k v a b c (rho p) (2 * (k : ℝ))
      (rho_nonneg p) (rho_le_half hp4) (by positivity) ha hb hc hv
    have hgen := normalized_factor_sub_one_le k a b c (rho p)
      (rho_nonneg p) (rho_le_half hp4) ha hb hc
    have htri : ‖perturbedNumerator k v a b c / denominator k a b - 1‖ ≤
        ‖perturbedNumerator k v a b c / denominator k a b - numerator k a b c / denominator k a b‖ +
          ‖numerator k a b c / denominator k a b - 1‖ := by
      have hnorm := norm_add_le
        (perturbedNumerator k v a b c / denominator k a b - numerator k a b c / denominator k a b)
        (numerator k a b c / denominator k a b - 1)
      simpa only [sub_add_sub_cancel] using hnorm
    calc
      _ ≤ ‖perturbedNumerator k v a b c / denominator k a b - numerator k a b c / denominator k a b‖ +
          ‖numerator k a b c / denominator k a b - 1‖ := htri
      _ ≤ perturbBound k * (2 * (k : ℝ)) * (rho p) ^ 2 +
          normalizedBound k * (rho p) ^ 2 := add_le_add hpert hgen
      _ = primeBound (degree S h) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← rho_sq]
        dsimp [primeBound, k]
        ring
  · rw [factor, if_neg hprime, sub_self, norm_zero]
    exact mul_nonneg (primeBound_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Every fixed prime-conditioned factor is continuous in the region. -/
theorem factor_continuousOn (S : Finset ℕ) (h p : ℕ) : ContinuousOn (factor S h p) region := by
  classical
  unfold factor
  by_cases hp : p.Prime
  · have hk := kernel_continuous hp.ne_zero
    have ha : Continuous (fun z : ℂ × ℂ => kernel p z.1) := hk.comp continuous_fst
    have hb : Continuous (fun z : ℂ × ℂ => kernel p z.2) := hk.comp continuous_snd
    have hc : Continuous (fun z : ℂ × ℂ => kernel p (z.1 + z.2)) :=
      hk.comp (continuous_fst.add continuous_snd)
    have hnum : Continuous (fun z : ℂ × ℂ =>
        perturbedNumerator (degree S h) ((p : ℂ) * (primeDensity S h p : ℂ))
          (kernel p z.1) (kernel p z.2) (kernel p (z.1 + z.2))) := by
      unfold perturbedNumerator
      fun_prop
    have hden : Continuous (fun z : ℂ × ℂ =>
        denominator (degree S h) (kernel p z.1) (kernel p z.2)) := by
      unfold denominator
      fun_prop
    have hden0 : ∀ z ∈ region, denominator (degree S h) (kernel p z.1) (kernel p z.2) ≠ 0 := by
      intro z hz
      exact mul_ne_zero (pow_ne_zero _ (one_sub_kernel_ne_zero hp.two_le hz.1))
        (pow_ne_zero _ (one_sub_kernel_ne_zero hp.two_le hz.2.1))
    simpa only [if_pos hp, Pi.div_def] using hnum.continuousOn.div hden.continuousOn hden0
  · simpa only [if_neg hp] using
      (continuousOn_const : ContinuousOn (fun _ : ℂ × ℂ => (1 : ℂ)) region)

/-- The prime-conditioned normalized Euler product converges locally
uniformly near `(0,0)` for every fixed tuple and distinguished shift. -/
theorem hasProdLocallyUniformlyOn_factor (S : Finset ℕ) (h : ℕ) :
    HasProdLocallyUniformlyOn (factor S h) (fun z => ∏' p : ℕ, factor S h p z) region := by
  have hs : Summable (fun p : ℕ =>
      primeBound (degree S h) * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    exact (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left _
  have hb : ∀ᶠ p : ℕ in atTop, ∀ z ∈ region,
      ‖factor S h p z - 1‖ ≤ primeBound (degree S h) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
    eventually_factor_bound S h
  have hprod := hs.hasProdLocallyUniformlyOn_nat_one_add region_open hb
    (fun p => (factor_continuousOn S h p).sub continuousOn_const)
  simpa using hprod

#print axioms primeDensity_eq_generic
#print axioms occupancy_perturbation_le
#print axioms eventually_factor_bound
#print axioms factor_continuousOn
#print axioms hasProdLocallyUniformlyOn_factor

end GPY.PrimeEulerAnalytic
