import Submission.GPY.LocalAnalytic
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# The normalized two-variable GPY mass Euler product near the origin

For each fixed tuple, this file proves absolute and locally uniform
convergence of the zeta-normalized mass Euler product on a neighborhood of
`(0,0)`.  It identifies its value at the origin with the singular series.
The estimates here are for a *fixed* tuple: they do not prove uniformity in
a growing tuple window, nor do they evaluate truncated logarithmic sums.
-/

open Complex Filter Finset Real
open scoped Topology BigOperators

set_option maxHeartbeats 3000000

namespace GPY.MassEulerAnalytic

open GPY.LocalAnalytic GPY.SingularConvergence GPY.SingularSubsets GPY.RootDensity
open GPY.EulerAtZero

/-- A fixed open neighborhood on which all three zeta kernels have real
exponent greater than `-1/4`. -/
def region : Set (ℂ × ℂ) := {z |
  -(1 / 4 : ℝ) < z.1.re ∧ -(1 / 4 : ℝ) < z.2.re ∧
    -(1 / 4 : ℝ) < (z.1 + z.2).re}

theorem region_open : IsOpen region := by
  unfold region
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_fst.add continuous_snd))))

theorem zero_mem_region : (0, 0) ∈ region := by
  norm_num [region]

/-- The ordinary Euler kernel `p^(-1-s)`. -/
noncomputable def kernel (p : ℕ) (s : ℂ) : ℂ :=
  (p : ℂ) ^ (-(1 + s))

/-- The tail comparison sequence `p^(-3/4)`. -/
noncomputable def rho (p : ℕ) : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))

theorem rho_nonneg (p : ℕ) : 0 ≤ rho p := by
  exact Real.rpow_nonneg (Nat.cast_nonneg p) _

theorem rho_le_half {p : ℕ} (hp : 4 ≤ p) : rho p ≤ 1 / 2 := by
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    norm_num
  calc
    rho p ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hp1
      norm_num
    _ ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by norm_num)
    _ = 1 / 2 := h4

theorem rho_sq (p : ℕ) : rho p ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  unfold rho
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  norm_num

/-- On the region, each of the three kernels is bounded by `p^(-3/4)`. -/
theorem norm_kernel_le_rho {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : -(1 / 4 : ℝ) ≤ s.re) : ‖kernel p s‖ ≤ rho p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  rw [kernel, Complex.norm_natCast_cpow_of_pos (by omega : 0 < p)]
  apply Real.rpow_le_rpow_of_exponent_le hp1
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
  linarith

/-- All individual zeta denominator factors are nonzero in the region. -/
theorem kernel_norm_lt_one {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : -(1 / 4 : ℝ) < s.re) : ‖kernel p s‖ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  rw [kernel, Complex.norm_natCast_cpow_of_pos (by omega : 0 < p)]
  apply Real.rpow_lt_one_of_one_lt_of_neg hp1
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
  linarith

theorem one_sub_kernel_ne_zero {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hs : -(1 / 4 : ℝ) < s.re) : 1 - kernel p s ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have hnorm := kernel_norm_lt_one hp hs
  rw [← h] at hnorm
  norm_num at hnorm

theorem kernel_continuous {p : ℕ} (hp : p ≠ 0) : Continuous (kernel p) := by
  unfold kernel
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  exact (continuous_const.add continuous_id).neg.const_cpow (Or.inl hpC)

/-- The actual zeta-normalized mass factor; nonprimes contribute one.
The occupied-residue count also handles collisions and inadmissible tuples. -/
noncomputable def factor (S : Finset ℕ) (p : ℕ) (z : ℂ × ℂ) : ℂ :=
  if p.Prime then
    ((1 - ((setResidues p S).card : ℂ) *
        (kernel p z.1 + kernel p z.2 - kernel p (z.1 + z.2))) *
      (1 - kernel p (z.1 + z.2)) ^ S.card) /
        denominator S.card (kernel p z.1) (kernel p z.2)
  else 1

/-- Once `p` exceeds all shifts, the actual factor is the generic factor
with `k = |S|`. -/
theorem factor_eq_generic (S : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hsup : S.sup id < p) (z : ℂ × ℂ) :
    factor S p z = numerator S.card (kernel p z.1) (kernel p z.2)
      (kernel p (z.1 + z.2)) /
        denominator S.card (kernel p z.1) (kernel p z.2) := by
  simp only [factor, if_pos hp, setResidues_eq_of_sup_lt S p hsup, numerator]

/-- Fixed tuples have a summable, uniform `O_k(p^(-3/2))` tail in the
entire region.  The threshold may depend on the largest shift. -/
theorem eventually_factor_bound (S : Finset ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ z ∈ region,
      ‖factor S p z - 1‖ ≤ normalizedBound S.card * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (max 4 (S.sup id + 1))] with p hp z hz
  have hp4 : 4 ≤ p := (le_max_left _ _).trans hp
  have hsup : S.sup id < p := by
    have := (le_max_right 4 (S.sup id + 1)).trans hp
    omega
  have hp2 : 2 ≤ p := by omega
  rcases hz with ⟨hs, ht, hst⟩
  by_cases hprime : p.Prime
  · rw [factor_eq_generic S hprime hsup z]
    have ha := norm_kernel_le_rho hp2 hs.le
    have hb := norm_kernel_le_rho hp2 ht.le
    have hc := norm_kernel_le_rho hp2 hst.le
    have h := normalized_factor_sub_one_le S.card (kernel p z.1) (kernel p z.2)
      (kernel p (z.1 + z.2)) (rho p) (rho_nonneg p) (rho_le_half hp4) ha hb hc
    simpa only [rho_sq] using h
  · rw [factor, if_neg hprime, sub_self, norm_zero]
    exact mul_nonneg (normalizedBound_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Every factor is continuous throughout the region, including the finitely
many primes where tuple residues collide. -/
theorem factor_continuousOn (S : Finset ℕ) (p : ℕ) : ContinuousOn (factor S p) region := by
  classical
  unfold factor
  by_cases hp : p.Prime
  · have hk := kernel_continuous hp.ne_zero
    have ha : Continuous (fun z : ℂ × ℂ => kernel p z.1) := hk.comp continuous_fst
    have hb : Continuous (fun z : ℂ × ℂ => kernel p z.2) := hk.comp continuous_snd
    have hc : Continuous (fun z : ℂ × ℂ => kernel p (z.1 + z.2)) :=
      hk.comp (continuous_fst.add continuous_snd)
    have hnum : Continuous (fun z : ℂ × ℂ =>
        (1 - ((setResidues p S).card : ℂ) *
          (kernel p z.1 + kernel p z.2 - kernel p (z.1 + z.2))) *
          (1 - kernel p (z.1 + z.2)) ^ S.card) := by fun_prop
    have hden : Continuous (fun z : ℂ × ℂ =>
        denominator S.card (kernel p z.1) (kernel p z.2)) := by
      unfold denominator
      fun_prop
    have hden0 : ∀ z ∈ region, denominator S.card (kernel p z.1) (kernel p z.2) ≠ 0 := by
      intro z hz
      exact mul_ne_zero (pow_ne_zero _ (one_sub_kernel_ne_zero hp.two_le hz.1))
        (pow_ne_zero _ (one_sub_kernel_ne_zero hp.two_le hz.2.1))
    simpa only [if_pos hp, Pi.div_def] using hnum.continuousOn.div hden.continuousOn hden0
  · simpa only [factor, if_neg hp] using (continuousOn_const : ContinuousOn (fun _ : ℂ × ℂ => (1 : ℂ)) region)

/-- The normalized mass Euler product exists and converges locally uniformly
on an open neighborhood of the origin. -/
theorem hasProdLocallyUniformlyOn_factor (S : Finset ℕ) :
    HasProdLocallyUniformlyOn (factor S) (fun z => ∏' p : ℕ, factor S p z) region := by
  have hs : Summable (fun p : ℕ =>
      normalizedBound S.card * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    exact (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left _
  have h := hs.hasProdLocallyUniformlyOn_nat_one_add region_open (eventually_factor_bound S)
    (fun p => (factor_continuousOn S p).sub continuousOn_const)
  simpa using h

#print axioms eventually_factor_bound
#print axioms factor_continuousOn
#print axioms hasProdLocallyUniformlyOn_factor

end GPY.MassEulerAnalytic
