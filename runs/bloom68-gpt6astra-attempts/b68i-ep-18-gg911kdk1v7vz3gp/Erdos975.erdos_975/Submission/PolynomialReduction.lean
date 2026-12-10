import Submission.MiddleDivisors
import Submission.PolynomialGrowth
import Submission.SmallDivisors

/-!
# The remaining arithmetic limit for Erdős 975

For degree greater than two, the divisor sum decomposes into twice the small
part plus the middle part, up to a finite prefix. The small part has the
expected limit under explicit hypotheses on the polynomial's root counts.
This file proves that reduction; it does not assume or prove convergence of
the middle part.
-/

open Filter Polynomial
open scoped Topology

namespace Erdos975

/-- Divisibility of a polynomial value, including the ordinary convention at zero. -/
def polynomialDivisibility (f : Polynomial ℤ) (d n : ℕ) : Prop :=
  (d : ℤ) ∣ f.eval (n : ℤ)

instance (f : Polynomial ℤ) (d : ℕ) : DecidablePred (polynomialDivisibility f d) :=
  fun n ↦ inferInstanceAs (Decidable ((d : ℤ) ∣ f.eval (n : ℤ)))

lemma polynomialDivisibility_periodic (f : Polynomial ℤ) :
    ∀ d > 0, ∀ n, polynomialDivisibility f d (n + d) ↔
      polynomialDivisibility f d n := by
  intro d _ n
  apply dvd_iff_dvd_of_dvd_sub
  simpa only [Nat.cast_add, add_sub_cancel_left] using
    Polynomial.sub_dvd_eval_sub ((n : ℤ) + d) (n : ℤ) f

/-- The intrinsic middle divisors: both members of a complementary pair exceed
its natural input. This definition agrees with the exact floor convention. -/
noncomputable def polynomialMiddleSum (f : Polynomial ℤ) (N : ℕ) : ℝ :=
  ∑ n ≤ N,
    (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
      (fun d ↦ n < d ∧ n < ⌊f.eval (n : ℤ)⌋₊ / d)).card : ℝ)

lemma polynomial_small_count_eq (f : Polynomial ℤ) (n : ℕ)
    (hpos : 1 ≤ f.eval (n : ℤ)) :
    ((⌊f.eval (n : ℤ)⌋₊).divisors.filter (fun d ↦ d ≤ n)).card =
      smallDivisorCount (polynomialDivisibility f) n := by
  have heval : (⌊f.eval (n : ℤ)⌋₊ : ℤ) = f.eval (n : ℤ) := by
    rw [Nat.floor_int]
    exact Int.toNat_of_nonneg (by omega)
  have hm : ⌊f.eval (n : ℤ)⌋₊ ≠ 0 := by
    intro hm
    rw [hm, Nat.cast_zero] at heval
    omega
  unfold smallDivisorCount
  apply congrArg (fun s : Finset ℕ ↦ s.card)
  apply Finset.ext
  intro d
  have hdvd : d ∣ ⌊f.eval (n : ℤ)⌋₊ ↔ (d : ℤ) ∣ f.eval (n : ℤ) := by
    rw [← Int.natCast_dvd_natCast, heval]
  constructor
  · intro hd
    obtain ⟨hdm, hdn⟩ := Finset.mem_filter.mp hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hdm
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, hdn⟩,
      hdvd.mp (Nat.dvd_of_mem_divisors hdm)⟩
  · intro hd
    obtain ⟨hdn, hdvd'⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdvd.mpr hdvd', hm⟩, (Finset.mem_Icc.mp hdn).2⟩

/-- Explicit root-mean assumptions imply the small-divisor asymptotic for
polynomial values. Initial nonpositive values cause only a finite change. -/
theorem polynomial_small_sum_tendsto (f : Polynomial ℤ)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) {A : ℝ}
    (hH : Tendsto
      (fun N : ℕ ↦ residueHarmonicSum (polynomialDivisibility f) N /
        Real.log (N : ℝ)) atTop (𝓝 A))
    (hR : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      residueSum (polynomialDivisibility f) N ≤ C * (N : ℝ)) :
    Tendsto
      (fun N : ℕ ↦
        (∑ n ≤ N, (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
          (fun d ↦ d ≤ n)).card : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 A) := by
  have heq :
      (fun n : ℕ ↦ (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
        (fun d ↦ d ≤ n)).card : ℝ)) =ᶠ[atTop]
      (fun n ↦ (smallDivisorCount (polynomialDivisibility f) n : ℝ)) := by
    filter_upwards [hpos.natCast_atTop] with n hn
    rw [polynomial_small_count_eq f n hn]
  apply (tendsto_normalized_sum_iff_of_eventuallyEq _ _ heq A).mpr
  exact smallDivisorSum_tendsto_of_residueSum_linear
    (polynomialDivisibility f) (polynomialDivisibility_periodic f) hH hR

/-- Under the known-type root-mean hypotheses, the only remaining limit in
degree greater than two is that of the middle-divisor contribution. -/
theorem polynomial_divisor_limit_iff_middle (f : Polynomial ℤ)
    (hdeg : 2 < f.natDegree) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (A c : ℝ)
    (hH : Tendsto
      (fun N : ℕ ↦ residueHarmonicSum (polynomialDivisibility f) N /
        Real.log (N : ℝ)) atTop (𝓝 A))
    (hR : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      residueSum (polynomialDivisibility f) N ≤ C * (N : ℝ)) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ≤ N, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 c) ↔
    Tendsto
      (fun N : ℕ ↦ polynomialMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 (c - 2 * A)) := by
  exact tendsto_sigma_zero_Iic_normalized_iff
    (fun n ↦ ⌊f.eval (n : ℤ)⌋₊)
    (eventually_mul_self_lt_natFloor_eval f hdeg hpos) A c
    (polynomial_small_sum_tendsto f hpos hH hR)

lemma polynomialMiddleSum_nonneg (f : Polynomial ℤ) (N : ℕ) :
    0 ≤ polynomialMiddleSum f N :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- A limit of the normalized middle sum is automatically nonnegative. -/
lemma polynomialMiddleSum_limit_nonneg (f : Polynomial ℤ) (B : ℝ)
    (hB : Tendsto
      (fun N : ℕ ↦ polynomialMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 B)) : 0 ≤ B := by
  apply ge_of_tendsto hB
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  apply div_nonneg (polynomialMiddleSum_nonneg f N)
  apply mul_nonneg (Nat.cast_nonneg _)
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))

/-- With a positive root-mean constant, mere existence of a finite middle limit
is enough: positivity of the total limiting constant follows automatically. -/
theorem polynomial_positive_limit_iff_middle (f : Polynomial ℤ)
    (hdeg : 2 < f.natDegree) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (A : ℝ) (hA : 0 < A)
    (hH : Tendsto
      (fun N : ℕ ↦ residueHarmonicSum (polynomialDivisibility f) N /
        Real.log (N : ℝ)) atTop (𝓝 A))
    (hR : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      residueSum (polynomialDivisibility f) N ≤ C * (N : ℝ)) :
    (∃ c > (0 : ℝ), Tendsto
      (fun N : ℕ ↦ (∑ n ≤ N, (ArithmeticFunction.sigma 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 c)) ↔
    ∃ B : ℝ, Tendsto
      (fun N : ℕ ↦ polynomialMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 B) := by
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨c - 2 * A, (polynomial_divisor_limit_iff_middle f hdeg hpos A c hH hR).mp hc⟩
  · rintro ⟨B, hB⟩
    have hBpos := polynomialMiddleSum_limit_nonneg f B hB
    refine ⟨2 * A + B, by linarith, ?_⟩
    apply (polynomial_divisor_limit_iff_middle f hdeg hpos A (2 * A + B) hH hR).mpr
    simpa only [add_sub_cancel_left] using hB

end Erdos975
