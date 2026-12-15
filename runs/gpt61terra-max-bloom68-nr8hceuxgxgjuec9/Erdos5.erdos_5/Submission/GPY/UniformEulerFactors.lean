import Submission.GPY.FactorExp
import Submission.GPY.EulerAbsolute
import Submission.GPY.PrimeEulerAnalytic

/-!
# Uniform bounds for the actual GPY Euler factors

On the nonnegative half-plane, every mass or prime-conditioned local factor
is bounded by `exp(O_k(1/p))`, uniformly over the shifts and imaginary parts.
Once `p` exceeds the tuple window, the factors satisfy the sharper
`1 + O_k(1/p²)` bound.  These are unconditional factor estimates; the product
and truncated-divisor asymptotics require additional arguments.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.UniformEulerFactors
open GPY.FactorExp GPY.LocalAnalytic GPY.MassEulerAnalytic GPY.RootDensity
open GPY.SingularConvergence GPY.SingularSubsets GPY.EulerAbsolute

/-- On the closed nonnegative half-plane the zeta kernel has modulus at
most `1/p`. -/
theorem norm_kernel_le_reciprocal {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖GPY.MassEulerAnalytic.kernel p s‖ ≤ 1 / (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  rw [GPY.MassEulerAnalytic.kernel, Complex.norm_natCast_cpow_of_pos hp.pos]
  calc
    _ ≤ (p : ℝ) ^ (-1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hp1
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith
    _ = 1 / (p : ℝ) := by rw [Real.rpow_neg_one]; ring

theorem reciprocal_prime_le_half {p : ℕ} (hp : p.Prime) : 1 / (p : ℝ) ≤ 1 / 2 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  apply (div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).2
  linarith

/-- The effective prime degree is at most the original tuple size. -/
theorem prime_degree_le_card (S : Finset ℕ) (h : ℕ) :
    GPY.PrimeEulerAnalytic.degree S h ≤ S.card := by
  have hc : (insert h S).card ≤ S.card + 1 := Finset.card_insert_le _ _
  unfold GPY.PrimeEulerAnalytic.degree
  omega

/-- The complex occupied-residue count is bounded by the tuple size. -/
theorem norm_mass_occupancy_le (S : Finset ℕ) (p : ℕ) :
    ‖((setResidues p S).card : ℂ)‖ ≤ (S.card : ℝ) := by
  simp only [Complex.norm_natCast]
  exact_mod_cast card_setResidues_le p S

/-- The prime-conditioned occupancy is bounded by twice the tuple size. -/
theorem norm_prime_occupancy_le (S : Finset ℕ) (h : ℕ) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) * (primeDensity S h p : ℂ)‖ ≤ 2 * (S.card : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h := primeDensity_prime_norm_le S h hp
  rw [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (p : ℝ) * ((2 * (S.card : ℝ)) / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left h hp0.le
    _ = _ := by field_simp

/-- Every mass factor is at most `exp(8|S|/p)` on the closed nonnegative
half-plane, uniformly in `S` and the imaginary parts. -/
theorem norm_mass_factor_le_exp (S : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) :
    ‖GPY.MassEulerAnalytic.factor S p (s, t)‖ ≤
      Real.exp (8 * (S.card : ℝ) / (p : ℝ)) := by
  let ρ : ℝ := 1 / (p : ℝ)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 2 := reciprocal_prime_le_half hp
  have ha := norm_kernel_le_reciprocal hp hs
  have hb := norm_kernel_le_reciprocal hp ht
  have hc := norm_kernel_le_reciprocal hp (s := s + t) (by simp; linarith)
  have hfactor := norm_perturbed_factor_le_exp S.card ((setResidues p S).card : ℂ)
    (GPY.MassEulerAnalytic.kernel p s) (GPY.MassEulerAnalytic.kernel p t)
    (GPY.MassEulerAnalytic.kernel p (s + t)) (S.card : ℝ) ρ
    (Nat.cast_nonneg _) hρ0 hρ1 (norm_mass_occupancy_le S p) ha hb hc
  have heq : GPY.MassEulerAnalytic.factor S p (s, t) =
      perturbedNumerator S.card ((setResidues p S).card : ℂ)
        (GPY.MassEulerAnalytic.kernel p s) (GPY.MassEulerAnalytic.kernel p t)
        (GPY.MassEulerAnalytic.kernel p (s + t)) /
        denominator S.card (GPY.MassEulerAnalytic.kernel p s)
          (GPY.MassEulerAnalytic.kernel p t) := by
    simp [GPY.MassEulerAnalytic.factor, hp, perturbedNumerator]
  rw [heq]
  have harg : (3 * (S.card : ℝ) + 5 * (S.card : ℝ)) * ρ =
      8 * (S.card : ℝ) / (p : ℝ) := by dsimp [ρ]; ring
  rw [← harg]
  exact hfactor

/-- Every prime-conditioned factor is at most `exp(11|S|/p)` on the closed
nonnegative half-plane, including inside and outside shifts. -/
theorem norm_prime_factor_le_exp (S : Finset ℕ) (h : ℕ) {p : ℕ} (hp : p.Prime)
    (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) :
    ‖GPY.PrimeEulerAnalytic.factor S h p (s, t)‖ ≤
      Real.exp (11 * (S.card : ℝ) / (p : ℝ)) := by
  let d := GPY.PrimeEulerAnalytic.degree S h
  let ρ : ℝ := 1 / (p : ℝ)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 2 := reciprocal_prime_le_half hp
  have hd : (d : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast prime_degree_le_card S h
  have ha := norm_kernel_le_reciprocal hp hs
  have hb := norm_kernel_le_reciprocal hp ht
  have hc := norm_kernel_le_reciprocal hp (s := s + t) (by simp; linarith)
  have hfactor := norm_perturbed_factor_le_exp d ((p : ℂ) * (primeDensity S h p : ℂ))
    (GPY.MassEulerAnalytic.kernel p s) (GPY.MassEulerAnalytic.kernel p t)
    (GPY.MassEulerAnalytic.kernel p (s + t)) (2 * (S.card : ℝ)) ρ
    (by positivity) hρ0 hρ1 (norm_prime_occupancy_le S h hp) ha hb hc
  have hexp : Real.exp ((3 * (2 * (S.card : ℝ)) + 5 * (d : ℝ)) * ρ) ≤
      Real.exp (11 * (S.card : ℝ) / (p : ℝ)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (11 * (S.card : ℝ)) * ρ :=
        mul_le_mul_of_nonneg_right (by linarith) hρ0
      _ = _ := by dsimp [ρ]; ring
  simpa only [GPY.PrimeEulerAnalytic.factor, if_pos hp] using hfactor.trans hexp

/-- Beyond every shift, the mass factor differs from one by `O_k(1/p²)`
uniformly on the nonnegative half-plane. -/
theorem norm_mass_factor_sub_one_le (S : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hsup : S.sup id < p) (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) :
    ‖GPY.MassEulerAnalytic.factor S p (s, t) - 1‖ ≤
      normalizedBound S.card * (1 / (p : ℝ)) ^ 2 := by
  let ρ : ℝ := 1 / (p : ℝ)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 2 := reciprocal_prime_le_half hp
  have ha := norm_kernel_le_reciprocal hp hs
  have hb := norm_kernel_le_reciprocal hp ht
  have hc := norm_kernel_le_reciprocal hp (s := s + t) (by simp; linarith)
  rw [GPY.MassEulerAnalytic.factor_eq_generic S hp hsup]
  exact normalized_factor_sub_one_le S.card _ _ _ ρ hρ0 hρ1 ha hb hc

/-- For a noncolliding prime, the conditioned occupancy differs from its
integer degree by at most `2 degree/p`. -/
theorem norm_prime_occupancy_sub_degree_le (S : Finset ℕ) (h : ℕ) {p : ℕ}
    (hp : p.Prime) (hsup : (insert h S).sup id < p) :
    ‖(p : ℂ) * (primeDensity S h p : ℂ) - (GPY.PrimeEulerAnalytic.degree S h : ℂ)‖ ≤
      (2 * (GPY.PrimeEulerAnalytic.degree S h : ℝ)) * (1 / (p : ℝ)) := by
  let d := GPY.PrimeEulerAnalytic.degree S h
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hreal : (p : ℝ) * primeDensity S h p - (d : ℝ) = (d : ℝ) / ((p : ℝ) - 1) := by
    rw [GPY.PrimeEulerAnalytic.primeDensity_eq_generic S h hp hsup]
    field_simp
    ring
  have hcomplex : (p : ℂ) * (primeDensity S h p : ℂ) - (d : ℂ) =
      (((d : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) := by exact_mod_cast hreal
  rw [hcomplex, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpm1.le)]
  have hrecip : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
    apply (div_le_div_iff₀ hpm1 hp0).2
    linarith
  calc
    (d : ℝ) / ((p : ℝ) - 1) = (d : ℝ) * (1 / ((p : ℝ) - 1)) := by ring
    _ ≤ (d : ℝ) * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left hrecip (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Beyond all augmented shifts, the conditioned factor also differs from
one by `O_degree(1/p²)`, uniformly on the nonnegative half-plane. -/
theorem norm_prime_factor_sub_one_le (S : Finset ℕ) (h : ℕ) {p : ℕ}
    (hp : p.Prime) (hsup : (insert h S).sup id < p)
    (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) :
    ‖GPY.PrimeEulerAnalytic.factor S h p (s, t) - 1‖ ≤
      GPY.PrimeEulerAnalytic.primeBound (GPY.PrimeEulerAnalytic.degree S h) *
        (1 / (p : ℝ)) ^ 2 := by
  let d := GPY.PrimeEulerAnalytic.degree S h
  let ρ : ℝ := 1 / (p : ℝ)
  let v : ℂ := (p : ℂ) * (primeDensity S h p : ℂ)
  let a := GPY.MassEulerAnalytic.kernel p s
  let b := GPY.MassEulerAnalytic.kernel p t
  let c := GPY.MassEulerAnalytic.kernel p (s + t)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 2 := reciprocal_prime_le_half hp
  have ha : ‖a‖ ≤ ρ := norm_kernel_le_reciprocal hp hs
  have hb : ‖b‖ ≤ ρ := norm_kernel_le_reciprocal hp ht
  have hc : ‖c‖ ≤ ρ := norm_kernel_le_reciprocal hp (s := s + t) (by simp; linarith)
  have hv : ‖v - (d : ℂ)‖ ≤ (2 * (d : ℝ)) * ρ :=
    norm_prime_occupancy_sub_degree_le S h hp hsup
  have hpert := perturbed_factor_difference_le d v a b c ρ (2 * (d : ℝ))
    hρ0 hρ1 (by positivity) ha hb hc hv
  have hgen := normalized_factor_sub_one_le d a b c ρ hρ0 hρ1 ha hb hc
  have htri : ‖perturbedNumerator d v a b c / denominator d a b - 1‖ ≤
      ‖perturbedNumerator d v a b c / denominator d a b - numerator d a b c / denominator d a b‖ +
        ‖numerator d a b c / denominator d a b - 1‖ := by
    have hnorm := norm_add_le
      (perturbedNumerator d v a b c / denominator d a b - numerator d a b c / denominator d a b)
      (numerator d a b c / denominator d a b - 1)
    simpa only [sub_add_sub_cancel] using hnorm
  have hbound : ‖perturbedNumerator d v a b c / denominator d a b - 1‖ ≤
      GPY.PrimeEulerAnalytic.primeBound d * ρ ^ 2 := by
    calc
      _ ≤ _ := htri
      _ ≤ perturbBound d * (2 * (d : ℝ)) * ρ ^ 2 + normalizedBound d * ρ ^ 2 :=
        add_le_add hpert hgen
      _ = _ := by unfold GPY.PrimeEulerAnalytic.primeBound; ring
  simpa only [GPY.PrimeEulerAnalytic.factor, if_pos hp] using hbound

#print axioms norm_kernel_le_reciprocal
#print axioms prime_degree_le_card
#print axioms norm_mass_factor_le_exp
#print axioms norm_prime_factor_le_exp
#print axioms norm_mass_factor_sub_one_le
#print axioms norm_prime_occupancy_sub_degree_le
#print axioms norm_prime_factor_sub_one_le
end GPY.UniformEulerFactors
