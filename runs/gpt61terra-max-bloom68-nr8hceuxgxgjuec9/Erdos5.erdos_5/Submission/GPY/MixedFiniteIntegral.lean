import Submission.GPY.EulerLimit

/-!
# Mixed-degree GPY local forms: finite Mellin identities

This file extends the exact finite Euler integral to two distinct GPY
logarithmic degrees.  The mixed form is an algebraic building block for
finite polynomial combinations of weights; no asymptotic claim is made.
-/

open Complex Filter Set MeasureTheory Asymptotics Real Finset
open scoped Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
set_option maxHeartbeats 5000000
namespace GPY.MixedFiniteIntegral
open GPY.MellinLog GPY.GpyMellin GPY.VerticalKernel GPY.FiniteIntegral
open GPY.LocalIntegral GPY.EulerAbsolute GPY.EulerLimit GPY.ExtendEulerCutoff
open GPY.LocalEuler GPY.SelbergBridge GPY.DivisorExpansion GPY.ErrorMultiplicity
open GPY.GenericDiagonal GPY.RootDensity GPY.Unweighted GPY.FullLocalDiagonal

/-- The symmetric local lcm bilinear form. -/
noncomputable def localBilinear (W : ℕ) (ν : ArithmeticFunction ℝ)
    (v w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ W.divisors, ∑ e ∈ W.divisors, v d * w e * ν (Nat.lcm d e)

/-- The mixed form reduces to the previously defined quadratic form. -/
theorem localBilinear_self (W : ℕ) (ν : ArithmeticFunction ℝ) (w : ℕ → ℝ) :
    localBilinear W ν w w = localQuadratic W ν w := rfl

/-- Enlarging the primorial cutoff does not change a mixed padded form. -/
theorem bilinear_primorial_extend (R M : ℕ) (hRM : R ≤ M)
    (ν : ArithmeticFunction ℝ) (v w : ℕ → ℝ) :
    localBilinear (primorial R) ν (paddedWeight R v) (paddedWeight R w) =
      localBilinear (primorial M) ν (paddedWeight R v) (paddedWeight R w) := by
  classical
  let D := (primorial R).divisors
  let E := (primorial M).divisors
  have hsub : D ⊆ E := primorial_divisors_mono hRM
  have hv : ∀ d ∈ E, d ∉ D → paddedWeight R v d = 0 := by
    intro d hd hn
    exact paddedWeight_eq_zero_of_outside hRM hd hn v
  have hw : ∀ d ∈ E, d ∉ D → paddedWeight R w d = 0 := by
    intro d hd hn
    exact paddedWeight_eq_zero_of_outside hRM hd hn w
  unfold localBilinear
  calc
    _ = ∑ d ∈ D, ∑ e ∈ E,
        paddedWeight R v d * paddedWeight R w e * ν (Nat.lcm d e) := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_subset hsub
      intro e he hn
      rw [hw e he hn]
      ring
    _ = _ := by
      apply Finset.sum_subset hsub
      intro d hd hn
      simp [hv d hd hn]

/-- The finite mixed Euler integrand, for two possibly different degrees. -/
noncomputable def mixedFiniteIntegrand (R m n : ℕ) (c : ℝ) (M : ℕ)
    (ν : ArithmeticFunction ℝ) (t u : ℝ) : ℂ :=
  kernel m c ((1 : ℝ) / (R : ℝ)) t * kernel n c ((1 : ℝ) / (R : ℝ)) u *
    rawCutoff ν c M t u

/-- The finite double kernel sum factors into the corresponding mixed Euler
product. -/
theorem mixed_kernel_sum_eq_euler (R m n M : ℕ) (c t u : ℝ)
    (ν : ArithmeticFunction ℝ) (hν : ν.IsMultiplicative) :
    (∑ d ∈ (primorial M).divisors, ∑ e ∈ (primorial M).divisors,
      (((μ d : ℤ) : ℂ) * ((μ e : ℤ) : ℂ) * (ν (Nat.lcm d e) : ℂ)) *
        kernel m c ((d : ℝ) / (R : ℝ)) t * kernel n c ((e : ℝ) / (R : ℝ)) u) =
      mixedFiniteIntegrand R m n c M ν t u := by
  unfold mixedFiniteIntegrand rawCutoff
  rw [← finite_dirichlet_euler (primorial M) (squarefree_primorial M) ν hν]
  rw [kernel_one_div_nat, kernel_one_div_nat]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  rw [kernel_nat_ratio, kernel_nat_ratio]
  unfold line
  ring

/-- Exact finite mixed local integral on an arbitrary primorial cutoff. -/
theorem bilinear_eq_double_euler_integral (R M ell₁ ell₂ : ℕ) (S : Finset ℕ)
    (hR : 0 < R) (hdeg₁ : 0 < S.card + ell₁) (hdeg₂ : 0 < S.card + ell₂)
    (c : ℝ) (hc : 0 < c) (ν : ArithmeticFunction ℝ) (hν : ν.IsMultiplicative) :
    (localBilinear (primorial M) ν
      (paddedWeight R (gpyCoefficient R ell₁ S))
      (paddedWeight R (gpyCoefficient R ell₂ S)) : ℂ) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) ^ 2) *
        ∫ t : ℝ, ∫ u : ℝ, mixedFiniteIntegrand R (S.card + ell₁) (S.card + ell₂) c M ν t u := by
  classical
  let D := (primorial M).divisors
  let A : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  let f : ℕ → ℝ → ℂ := fun d => kernel (S.card + ell₁) c ((d : ℝ) / (R : ℝ))
  let g : ℕ → ℝ → ℂ := fun d => kernel (S.card + ell₂) c ((d : ℝ) / (R : ℝ))
  let a : ℕ → ℕ → ℂ := fun d e => ((μ d : ℤ) : ℂ) * ((μ e : ℤ) : ℂ) *
    (ν (Nat.lcm d e) : ℂ)
  have hf : ∀ d ∈ D, Integrable (f d) := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hratio : 0 < (d : ℝ) / (R : ℝ) := by
      apply div_pos <;> exact_mod_cast (by omega : 0 < _)
    exact kernel_integrable (S.card + ell₁) hdeg₁ c _ hc hratio
  have hg : ∀ d ∈ D, Integrable (g d) := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hratio : 0 < (d : ℝ) / (R : ℝ) := by
      apply div_pos <;> exact_mod_cast (by omega : 0 < _)
    exact kernel_integrable (S.card + ell₂) hdeg₂ c _ hc hratio
  have hsums := double_finite D D f g a hf hg
  have hbilinear :
      (localBilinear (primorial M) ν (paddedWeight R (gpyCoefficient R ell₁ S))
        (paddedWeight R (gpyCoefficient R ell₂ S)) : ℂ) =
      A ^ 2 * ∑ d ∈ D, ∑ e ∈ D, a d e * (∫ t : ℝ, f d t) * (∫ u : ℝ, g e u) := by
    unfold localBilinear
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    rw [paddedCoefficient_eq_integral R ell₁ S d hR hdpos hdeg₁ c hc,
      paddedCoefficient_eq_integral R ell₂ S e hR hepos hdeg₂ c hc]
    dsimp [A, a, f, g]
    ring
  calc
    _ = A ^ 2 * ∑ d ∈ D, ∑ e ∈ D, a d e * (∫ t : ℝ, f d t) * (∫ u : ℝ, g e u) := hbilinear
    _ = A ^ 2 * ∫ t : ℝ, ∫ u : ℝ, ∑ d ∈ D, ∑ e ∈ D, a d e * f d t * g e u := by
      rw [hsums]
    _ = _ := by
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with t
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with u
      exact mixed_kernel_sum_eq_euler R (S.card + ell₁) (S.card + ell₂) M c t u ν hν

#print axioms localBilinear_self
#print axioms bilinear_primorial_extend
#print axioms mixed_kernel_sum_eq_euler
#print axioms bilinear_eq_double_euler_integral
end GPY.MixedFiniteIntegral
