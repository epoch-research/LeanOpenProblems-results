import Submission.Erdos975ConditionalHarmonic
import Submission.Erdos975QuadraticTransferCounting

/-!
# The conditional degree-two hyperbola transfer

The ordinary mean of polynomial root coefficients implies a harmonic mean.
The finite lower-half estimates then show that all boundary and finite-prefix
terms vanish after division by `N log N`.  The diagonal of the divisor
hyperbola contains at most one divisor per input.

The main theorem applies to every eventually positive integral quadratic,
without requiring irreducibility or a theorem establishing its root mean.
-/

open Polynomial Filter Finset Topology Nat
open scoped ArithmeticFunction.sigma

namespace Erdos975QuadraticTransferLimit

open Erdos975SourceAudit Erdos975QuadraticTransferGrowth
open Erdos975QuadraticTransferRoots Erdos975QuadraticTransferCounting
open Erdos975CutoffSmoothing Erdos975Hyperbola

lemma Ioc_zero_eq_Icc_one (N : ℕ) : Ioc 0 N = Icc 1 N := by
  ext n
  simp only [mem_Ioc, mem_Icc]
  omega

/-- Because an arithmetic function vanishes at zero, inclusive root sums
agree with sums over positive moduli. -/
theorem root_sum_Iic_eq_Ioc (f : ℤ[X]) (N : ℕ) :
    (∑ q ≤ N, polynomialRootCoeff f q) = rhoSum f N := by
  have hs : Iic N = insert 0 (Ioc 0 N) := by
    ext q
    simp only [mem_Iic, mem_insert, mem_Ioc]
    omega
  rw [hs, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add, rhoSum]

/-- Ordinary root mean in the `Ioc` convention. -/
theorem rhoSum_mean (f : ℤ[X]) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ rhoSum f N / (N : ℝ)) atTop (𝓝 C) := by
  simpa only [rhoSum, Ioc_zero_eq_Icc_one] using hmean

/-- The harmonic root mean follows from the ordinary one by Abel summation. -/
theorem rhoHarmonic_mean (f : ℤ[X]) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ rhoHarmonic f N / Real.log (N : ℝ)) atTop (𝓝 C) := by
  have h := Erdos975ConditionalHarmonic.mean_to_harmonic
    (fun q ↦ polynomialRootCoeff f q) C hmean
  simpa only [rhoHarmonic, Ioc_zero_eq_Icc_one] using h

/-- The ordinary root sum at any fixed multiple of the cutoff is negligible
at the `N log N` scale. -/
theorem scaled_rho_error (f : ℤ[X]) (K : ℕ) (hK : 0 < K) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ rhoSum f (K * N) / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  have hscale : Tendsto (fun N : ℕ ↦ K * N) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N hK) tendsto_id
  have hA := (rhoSum_mean f C hmean).comp hscale
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (hA.const_mul (K : ℝ)).div_atTop hlog
  have hsmall' : Tendsto (fun N : ℕ ↦
      ((K : ℝ) * (rhoSum f (K * N) / ((K * N : ℕ) : ℝ))) / Real.log (N : ℝ))
      atTop (𝓝 0) := by simpa only [Function.comp_def] using hsmall
  apply hsmall'.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hlogne : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  simp only [Nat.cast_mul]
  field_simp

/-- The true lower half has the same normalized constant as the root mean. -/
theorem lowerSum_tendsto (f : ℤ[X]) (K T : ℕ) (hK : 0 < K)
    (hupper : ∀ n : ℕ, 0 < n → Nat.sqrt (value f n) ≤ K * n)
    (htail : ∀ n : ℕ, T ≤ n → 0 < value f n ∧
      n ≤ 2 * (Nat.sqrt (value f n) + 1)) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ lowerSum f N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 C) := by
  have hA := rhoSum_mean f C hmean
  have hH := rhoHarmonic_mean f C hmean
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := hA.div_atTop hlog
  have hes := scaled_rho_error f K hK C hmean
  have hlinT : Tendsto (fun N : ℕ ↦ (T : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlinTK : Tendsto (fun N : ℕ ↦ ((T : ℝ) * K) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hl := (hH.sub (he.const_mul 3)).sub hlinT
  have hu := ((hH.add he).add (hes.const_mul 2)).add hlinTK
  have hl' : Tendsto (fun N : ℕ ↦ rhoHarmonic f N / Real.log (N : ℝ) -
      3 * ((rhoSum f N / (N : ℝ)) / Real.log (N : ℝ)) -
      (T : ℝ) / Real.log (N : ℝ)) atTop (𝓝 C) := by simpa using hl
  have hu' : Tendsto (fun N : ℕ ↦ rhoHarmonic f N / Real.log (N : ℝ) +
      (rhoSum f N / (N : ℝ)) / Real.log (N : ℝ) +
      2 * (rhoSum f (K * N) / ((N : ℝ) * Real.log (N : ℝ))) +
      ((T : ℝ) * K) / Real.log (N : ℝ)) atTop (𝓝 C) := by simpa using hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hu'
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdiv := div_le_div_of_nonneg_right (lowerSum_finite_bounds f N K T hK hupper htail).1
      (mul_nonneg hNr.le hlogpos.le)
    have heq : ((N : ℝ) * rhoHarmonic f N - 3 * rhoSum f N - (T : ℝ) * N) /
        ((N : ℝ) * Real.log (N : ℝ)) =
        rhoHarmonic f N / Real.log (N : ℝ) -
          3 * ((rhoSum f N / (N : ℝ)) / Real.log (N : ℝ)) -
          (T : ℝ) / Real.log (N : ℝ) := by
      field_simp
    rwa [heq] at hdiv
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdiv := div_le_div_of_nonneg_right (lowerSum_finite_bounds f N K T hK hupper htail).2
      (mul_nonneg hNr.le hlogpos.le)
    have heq : ((N : ℝ) * rhoHarmonic f N + rhoSum f N +
        2 * rhoSum f (K * N) + (T : ℝ) * (K : ℝ) * N) /
        ((N : ℝ) * Real.log (N : ℝ)) =
        rhoHarmonic f N / Real.log (N : ℝ) +
          (rhoSum f N / (N : ℝ)) / Real.log (N : ℝ) +
          2 * (rhoSum f (K * N) / ((N : ℝ) * Real.log (N : ℝ))) +
          ((T : ℝ) * K) / Real.log (N : ℝ) := by
      field_simp
    rwa [heq] at hdiv

/-- The divisor sum over positive natural inputs. -/
noncomputable def positiveDivisorSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, ((value f n).divisors.card : ℝ)

/-- The square-root diagonal has at most one term per input. -/
noncomputable def diagonalSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (squareDivisors (value f n) : ℝ)

/-- Summed exact hyperbola decomposition. -/
theorem divisorSum_hyperbola (f : ℤ[X]) (N : ℕ) :
    positiveDivisorSum f N + diagonalSum f N = 2 * lowerSum f N := by
  have h : (∑ n ∈ Ioc 0 N, (((value f n).divisors.card : ℝ) +
        (squareDivisors (value f n) : ℝ))) =
      ∑ n ∈ Ioc 0 N, 2 * (small (value f n) (Nat.sqrt (value f n)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    exact_mod_cast divisor_hyperbola (value f n)
  simpa only [positiveDivisorSum, diagonalSum, lowerSum, Finset.sum_add_distrib,
    ← Finset.mul_sum] using h

/-- A square-root diagonal contains at most one divisor, whether or not the
value is positive. -/
theorem diagonalSum_bounds (f : ℤ[X]) (N : ℕ) :
    0 ≤ diagonalSum f N ∧ diagonalSum f N ≤ N := by
  constructor
  · unfold diagonalSum
    positivity
  · unfold diagonalSum
    calc
      _ ≤ ∑ _n ∈ Ioc 0 N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [squareDivisors_eq_indicator]
        split_ifs <;> norm_num
      _ = (N : ℝ) := by simp [Nat.card_Ioc]

/-- The square diagonal is negligible at scale `N log N`. -/
theorem diagonalSum_tendsto_zero (f : ℤ[X]) :
    Tendsto (fun N : ℕ ↦ diagonalSum f N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    have hl : 0 ≤ Real.log (N : ℝ) :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).le
    exact div_nonneg (diagonalSum_bounds f N).1 (mul_nonneg hn hl)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hl : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hd := div_le_div_of_nonneg_right (diagonalSum_bounds f N).2 (mul_nonneg hn.le hl.le)
    have heq : (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) =
        1 / Real.log (N : ℝ) := by field_simp
    rwa [heq] at hd

/-- Natural-cutoff asymptotic for positive inputs. -/
theorem positiveDivisorSum_tendsto (f : ℤ[X]) (K T : ℕ) (hK : 0 < K)
    (hupper : ∀ n : ℕ, 0 < n → Nat.sqrt (value f n) ≤ K * n)
    (htail : ∀ n : ℕ, T ≤ n → 0 < value f n ∧
      n ≤ 2 * (Nat.sqrt (value f n) + 1)) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ positiveDivisorSum f N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 (2 * C)) := by
  have hl := (lowerSum_tendsto f K T hK hupper htail C hmean).const_mul 2
  have hd := diagonalSum_tendsto_zero f
  have ht : Tendsto (fun N : ℕ ↦
      2 * (lowerSum f N / ((N : ℝ) * Real.log (N : ℝ))) -
      diagonalSum f N / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 (2 * C)) := by
    simpa using hl.sub hd
  apply ht.congr
  intro N
  have heq : 2 * lowerSum f N - diagonalSum f N = positiveDivisorSum f N := by
    linarith [divisorSum_hyperbola f N]
  rw [← heq]
  simp only [div_eq_mul_inv]
  ring

/-- Include the zeroth summand of the exact specification. -/
theorem spec_sum_eq_positive (f : ℤ[X]) (N : ℕ) :
    Erdos975.Erdos975Sum f (N : ℝ) =
      ((value f 0).divisors.card : ℝ) + positiveDivisorSum f N := by
  rw [Erdos975Diagnostic.sum_as_divisor_card, Nat.floor_natCast]
  have hs : Iic N = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_Iic, mem_insert, mem_Ioc]
    omega
  rw [hs, Finset.sum_insert (by simp)]
  rfl

/-- Natural-cutoff version of the exact specification sum. -/
theorem spec_natural_tendsto (f : ℤ[X]) (K T : ℕ) (hK : 0 < K)
    (hupper : ∀ n : ℕ, 0 < n → Nat.sqrt (value f n) ≤ K * n)
    (htail : ∀ n : ℕ, T ≤ n → 0 < value f n ∧
      n ≤ 2 * (Nat.sqrt (value f n) + 1)) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ Erdos975.Erdos975Sum f (N : ℝ) /
      ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 (2 * C)) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ ↦
      (((value f 0).divisors.card : ℝ) / (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_atTop hlog
  have hd := positiveDivisorSum_tendsto f K T hK hupper htail C hmean
  have ht : Tendsto (fun N : ℕ ↦
      (((value f 0).divisors.card : ℝ) / (N : ℝ)) / Real.log (N : ℝ) +
      positiveDivisorSum f N / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 (2 * C)) := by
    simpa using hzero.add hd
  apply ht.congr
  intro N
  rw [spec_sum_eq_positive]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- **Conditional degree-two hyperbola transfer.**  In fact, the transfer
works for any real root-mean constant `C`; irreducibility is not needed. -/
theorem erdos975_degree_two_of_root_mean (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ≤ N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * Real.log x))
      atTop (𝓝 (2 * C)) := by
  have hmean' : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C) := by
    simpa only [root_sum_Iic_eq_Ioc, rhoSum, Ioc_zero_eq_Icc_one] using hmean
  obtain ⟨K, T, hK, hupper, htail⟩ := quadratic_sqrt_bounds f hdeg hpos
  exact (Erdos975Diagnostic.real_tendsto_iff_nat f (2 * C)).2
    (spec_natural_tendsto f K T hK hupper htail C hmean')

/-- The positive conclusion, with the explicit constant `2*C`. -/
theorem erdos975_degree_two_positive_of_root_mean (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (C : ℝ) (hC : 0 < C)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ≤ N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c) :=
  ⟨2 * C, mul_pos (by norm_num) hC, erdos975_degree_two_of_root_mean f hdeg hpos C hmean⟩

/-- All of the specification's hypotheses, together with an explicit positive
root mean, yield both positivity of `2 * C` and the exact limit.  Degree two
already implies the nonzero-degree hypothesis, and irreducibility is not used
in the transfer. -/
theorem erdos_975_degree_two_explicit (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (_hdeg0 : f.natDegree ≠ 0) (_hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (C : ℝ) (hC : 0 < C)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ≤ N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) :
    0 < 2 * C ∧ Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 (2 * C)) :=
  ⟨mul_pos (by norm_num) hC, erdos975_degree_two_of_root_mean f hdeg hpos C hmean⟩

/-- The complete degree-two specialization of the original specification,
conditional only on the existence of a positive ordinary root mean. -/
theorem erdos_975_degree_two_conditional :
    ∀ f : ℤ[X], f.natDegree = 2 → f.natDegree ≠ 0 → Irreducible f →
      (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →
      (∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
        (∑ q ≤ N, polynomialRootCoeff f q) / (N : ℝ)) atTop (𝓝 C)) →
      ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
        Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c) := by
  intro f hdeg hdeg0 hirr hpos hmean
  obtain ⟨C, hC, hCmean⟩ := hmean
  obtain ⟨hc, ht⟩ := erdos_975_degree_two_explicit f hdeg hdeg0 hirr hpos C hC hCmean
  exact ⟨2 * C, hc, ht⟩

#print axioms scaled_rho_error
#print axioms lowerSum_tendsto
#print axioms divisorSum_hyperbola
#print axioms diagonalSum_tendsto_zero
#print axioms positiveDivisorSum_tendsto
#print axioms spec_natural_tendsto
#print axioms erdos975_degree_two_of_root_mean
#print axioms erdos975_degree_two_positive_of_root_mean
#print axioms erdos_975_degree_two_explicit
#print axioms erdos_975_degree_two_conditional

end Erdos975QuadraticTransferLimit
