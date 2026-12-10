import Submission.RootDensity
import Submission.QuadraticBands
import Submission.QuadraticHyperbola
import Submission.QuadraticGrowth

/-!
# The complete degree-two case of the divisor mean

For an irreducible integer quadratic which is eventually positive, the
inclusive divisor sum divided by `x log x` tends to `2*A`, where `A > 0` is
the common ordinary and harmonic root-density constant.

The error in doubling the intrinsic small-divisor count is a signed middle
minus overlap count. Both sets lie in a fixed multiplicative band, whose
summatory count is `O(N)` by periodic root counting. The quadratic bounds are
used only eventually: the generic band-domination theorem removes and then
restores the finite prefix before taking the limit. This file has no
connection to `Submission.Spec`.
-/

open Filter Polynomial
open scoped Topology

namespace Erdos975

/-- At a positive polynomial value, the divisor-finset band is exactly the
periodic-predicate band. In particular, modulus zero is excluded on both sides. -/
lemma polynomial_quadratic_band_count_eq (f : Polynomial ℤ) (L U n : ℕ)
    (hpos : 1 ≤ f.eval (n : ℤ)) :
    ((⌊f.eval (n : ℤ)⌋₊).divisors.filter
      (fun d ↦ n ≤ L * d ∧ d ≤ U * n)).card =
        quadraticBandCount (polynomialDivisibility f) L U n := by
  have heval : (⌊f.eval (n : ℤ)⌋₊ : ℤ) = f.eval (n : ℤ) := by
    rw [Nat.floor_int]
    exact Int.toNat_of_nonneg (by omega)
  have hm : ⌊f.eval (n : ℤ)⌋₊ ≠ 0 := by
    intro hm
    rw [hm, Nat.cast_zero] at heval
    omega
  have hdvd (d : ℕ) : d ∣ ⌊f.eval (n : ℤ)⌋₊ ↔ polynomialDivisibility f d n := by
    change d ∣ ⌊f.eval (n : ℤ)⌋₊ ↔ (d : ℤ) ∣ f.eval (n : ℤ)
    rw [← Int.natCast_dvd_natCast, heval]
  unfold quadraticBandCount
  apply congrArg (fun s : Finset ℕ ↦ s.card)
  apply Finset.ext
  intro d
  constructor
  · intro hd
    obtain ⟨hdm, hlow, hupp⟩ := Finset.mem_filter.mp hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hdm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hupp⟩, hlow,
        (hdvd d).mp (Nat.dvd_of_mem_divisors hdm)⟩
  · intro hd
    obtain ⟨hdn, hlow, hdiv⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(hdvd d).mpr hdiv, hm⟩,
        hlow, (Finset.mem_Icc.mp hdn).2⟩

/-- The normalized hyperbola error tends to zero. This needs only a global
linear bound for the root counts, not a limit or irreducibility hypothesis. -/
theorem quadratic_hyperbola_error_tendsto_zero (f : Polynomial ℤ)
    (hdeg : f.natDegree = 2) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (hR : ∃ C : ℝ, ∀ N : ℕ,
      residueSum (polynomialDivisibility f) N ≤ C * (N : ℝ)) :
    Tendsto
      (fun N : ℕ ↦
        ((∑ n ≤ N, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) -
          2 * (∑ n ≤ N, (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
            (fun d ↦ d ≤ n)).card : ℝ))) / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨U, hU, hbound⟩ := quadratic_natFloor_eval_bounds f hdeg hpos
  have herror : ∀ᶠ n : ℕ in atTop,
      |(ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) -
          2 * (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)| ≤
        (quadraticBandCount (polynomialDivisibility f) 2 U n : ℝ) := by
    filter_upwards [hbound, hpos.natCast_atTop] with n hn hnpos
    rw [← polynomial_quadratic_band_count_eq f 2 U n hnpos]
    exact abs_sigma_zero_sub_two_mul_small_le_band
      ⌊f.eval (n : ℤ)⌋₊ n 2 U hn.1 (by norm_num) hU hn.2.1 hn.2.2
  have hlim := quadratic_band_dominated_sum_tendsto_zero
    (polynomialDivisibility f) (polynomialDivisibility_periodic f) hR 2 U
    (fun n ↦ (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) -
      2 * (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)) herror
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hlim

/-- The quadratic natural-argument limit with its exact constant, assuming
only the harmonic root limit and a global linear root-count bound. -/
theorem quadratic_divisor_nat_asymptotic_of_root_means (f : Polynomial ℤ)
    (hdeg : f.natDegree = 2) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    {A : ℝ}
    (hH : Tendsto
      (fun N : ℕ ↦ residueHarmonicSum (polynomialDivisibility f) N / Real.log (N : ℝ))
      atTop (𝓝 A))
    (hR : ∃ C : ℝ, ∀ N : ℕ,
      residueSum (polynomialDivisibility f) N ≤ C * (N : ℝ)) :
    Tendsto
      (fun N : ℕ ↦
        (∑ n ≤ N, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
          ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 (2 * A)) := by
  have hsmall := polynomial_small_sum_tendsto f hpos hH
    (by obtain ⟨C, hC⟩ := hR; exact ⟨C, Eventually.of_forall hC⟩)
  have herror := quadratic_hyperbola_error_tendsto_zero f hdeg hpos hR
  have hlim := (hsmall.const_mul 2).add herror
  simp only [add_zero] at hlim
  apply hlim.congr'
  exact Eventually.of_forall fun N ↦ by dsimp only; ring

/-- Real-variable form of the exact quadratic root-mean transfer. -/
theorem quadratic_divisor_real_asymptotic_of_root_means (f : Polynomial ℤ)
    (hdeg : f.natDegree = 2) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    {A : ℝ}
    (hH : Tendsto
      (fun N : ℕ ↦ residueHarmonicSum (polynomialDivisibility f) N / Real.log (N : ℝ))
      atTop (𝓝 A))
    (hR : ∃ C : ℝ, ∀ N : ℕ,
      residueSum (polynomialDivisibility f) N ≤ C * (N : ℝ)) :
    Tendsto
      (fun x : ℝ ↦
        (∑ n ≤ ⌊x⌋₊, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
          (x * Real.log x))
      atTop (𝓝 (2 * A)) :=
  (tendsto_floor_normalized_iff _ _).mpr
    (quadratic_divisor_nat_asymptotic_of_root_means f hdeg hpos hH hR)

/-- Unconditional quadratic asymptotics, exhibiting the same positive `A`
for both root means and twice that constant for both divisor means. -/
theorem quadratic_divisor_asymptotics (f : Polynomial ℤ)
    (hdeg : f.natDegree = 2) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ A : ℝ, 0 < A ∧
      Tendsto (fun N : ℕ ↦ residueSum (polynomialDivisibility f) N / (N : ℝ))
        atTop (𝓝 A) ∧
      Tendsto
        (fun N : ℕ ↦ residueHarmonicSum (polynomialDivisibility f) N / Real.log (N : ℝ))
        atTop (𝓝 A) ∧
      Tendsto
        (fun N : ℕ ↦
          (∑ n ≤ N, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
            ((N : ℝ) * Real.log (N : ℝ)))
        atTop (𝓝 (2 * A)) ∧
      Tendsto
        (fun x : ℝ ↦
          (∑ n ≤ ⌊x⌋₊, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
            (x * Real.log x))
        atTop (𝓝 (2 * A)) := by
  obtain ⟨A, hA, hR, hH, C, _, hC⟩ :=
    polynomial_residue_means_and_bound f hirr (by omega)
  have hnat := quadratic_divisor_nat_asymptotic_of_root_means f hdeg hpos hH ⟨C, hC⟩
  exact ⟨A, hA, hR, hH, hnat, (tendsto_floor_normalized_iff _ _).mpr hnat⟩

/-- Every irreducible, eventually positive integer polynomial of degree two
has a positive limiting divisor mean in the original real-floor formulation. -/
theorem divisor_limit_of_natDegree_eq_two (f : Polynomial ℤ)
    (hdeg : f.natDegree = 2) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x : ℝ ↦
        (∑ n ≤ ⌊x⌋₊, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
          (x * Real.log x)) atTop (𝓝 c) := by
  obtain ⟨A, hA, _, _, _, hreal⟩ := quadratic_divisor_asymptotics f hdeg hirr hpos
  exact ⟨2 * A, mul_pos (by norm_num) hA, hreal⟩

end Erdos975
