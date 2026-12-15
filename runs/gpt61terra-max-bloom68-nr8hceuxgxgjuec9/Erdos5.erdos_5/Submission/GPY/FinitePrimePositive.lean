import Submission.GPY.ShiftedTotient
import Submission.GPY.SelbergBridge
import Submission.GPY.LocalScaling

/-!
# Exact finite-period interpretation of the GPY prime local term

For squarefree-supported coefficients, the reduced-root lcm quadratic form
is the mean of a square over the translated reduced residue classes modulo
the primorial.  This does not require the tuple to be admissible, or the
local densities to be strictly between zero and one, and does not invoke
any distribution of primes.  It complements the Selberg diagonalization in
`GPY.SelbergBridge` and applies directly to the actual prime-weighted local
main term.
-/

open Finset
open scoped BigOperators

namespace GPY.FinitePrimePositive

open GPY.Detector GPY.DivisorExpansion GPY.Progressions GPY.BVQuantitative
open GPY.RootCRT GPY.RootDensity GPY.IndependentCRT GPY.ShiftedTotient
open GPY.SelbergBridge GPY.LocalScaling GPY.ErrorMultiplicity

/-- Exact reduced-root count on a squarefree common period. -/
theorem sum_reduced_root_indicator_complete (Q q h : ℕ) (hQ : Squarefree Q)
    (hqQ : q ∣ Q) (S : Finset ℕ) :
    (∑ a ∈ shiftedReduced Q h, if q ∣ tupleProduct S a then (1 : ℝ) else 0) =
      (Q.totient : ℝ) * ((reducedRoots q S h).card : ℝ) / (q.totient : ℝ) := by
  classical
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hq0 : q ≠ 0 := by
    intro hq
    subst q
    exact hQ0 (Nat.eq_zero_of_zero_dvd hqQ)
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hmul : q * (Q / q) = Q := Nat.mul_div_cancel' hqQ
  have hcop : Nat.Coprime q (Q / q) := by
    apply Nat.coprime_of_squarefree_mul
    simpa only [hmul] using hQ
  have hcard := card_reducedRootPeriod q (Q / q) h hcop S
  have hphiQ : Q.totient = q.totient * (Q / q).totient := by
    simpa only [hmul] using Nat.totient_mul hcop
  have hsets : (shiftedReduced Q h).filter (fun a => q ∣ tupleProduct S a) =
      reducedRootPeriod q (Q / q) h S := by
    ext a
    simp only [shiftedReduced, classes, reducedRootPeriod, Finset.mem_filter,
      Finset.mem_range, hmul]
    tauto
  have hcount : (∑ a ∈ shiftedReduced Q h,
      if q ∣ tupleProduct S a then (1 : ℝ) else 0) =
      ((reducedRootPeriod q (Q / q) h S).card : ℝ) := by
    rw [Finset.sum_boole, hsets]
  rw [hcount, hcard, hphiQ]
  push_cast
  field_simp

/-- The general reduced-root quadratic form at interval length one. -/
noncomputable def primeLocalForm (R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
    (w d * w e) * rootMain 1 (Nat.lcm d e) h S

/-- Multiplying by the primorial totient gives the sum of divisor-weight
squares on the translated reduced residue classes. -/
theorem totient_primorial_mul_primeLocalForm (R h : ℕ) (S : Finset ℕ)
    (w : ℕ → ℝ) (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    ((primorial R).totient : ℝ) * primeLocalForm R h S w =
      ∑ n ∈ shiftedReduced (primorial R) h,
        (divisorWeight (Finset.Icc 1 R) w S n) ^ 2 := by
  classical
  have hexp := weighted_square_expansion (shiftedReduced (primorial R) h)
    (Finset.Icc 1 R) w S (fun _ => 1)
  simp only [one_mul] at hexp
  rw [hexp]
  unfold primeLocalForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hdSf : Squarefree d
  · by_cases heSf : Squarefree e
    · have hddiv : d ∣ primorial R := (Nat.mem_divisors.mp
        (mem_primorial_divisors_of_squarefree hd hdSf)).1
      have hediv : e ∣ primorial R := (Nat.mem_divisors.mp
        (mem_primorial_divisors_of_squarefree he heSf)).1
      have hqdiv : Nat.lcm d e ∣ primorial R := Nat.lcm_dvd hddiv hediv
      rw [sum_reduced_root_indicator_complete (primorial R) (Nat.lcm d e) h
        (squarefree_primorial R) hqdiv S]
      simp only [rootMain, Nat.cast_one, one_div]
      ring
    · simp [hsupp e heSf]
  · simp [hsupp d hdSf]

/-- The prime local lcm quadratic form is nonnegative even for inadmissible
tuples and zero local densities. -/
theorem primeLocalForm_nonneg (R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) : 0 ≤ primeLocalForm R h S w := by
  have hphi : (0 : ℝ) < (primorial R).totient := by
    exact_mod_cast Nat.totient_pos.mpr (primorial_pos R)
  have hsq : 0 ≤ ∑ n ∈ shiftedReduced (primorial R) h,
      (divisorWeight (Finset.Icc 1 R) w S n) ^ 2 :=
    Finset.sum_nonneg (fun n hn => sq_nonneg _)
  rw [← totient_primorial_mul_primeLocalForm R h S w hsupp] at hsq
  exact nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using hsq) hphi

/-- In particular, the actual GPY prime local main term is nonnegative. -/
theorem primeLocalMain_nonneg (X R ell h : ℕ) (S : Finset ℕ) :
    0 ≤ primeLocalMain X R ell h S := by
  rw [primeLocalMain_linear]
  have hform : primeLocalMain 1 R ell h S =
      primeLocalForm R h S (gpyCoefficient R ell S) := rfl
  rw [hform]
  exact mul_nonneg (Nat.cast_nonneg X)
    (primeLocalForm_nonneg R h S _ (gpyCoefficient_squarefree_support R ell S))

/-- Both normalized inside and outside local terms are nonnegative. -/
theorem pointInside_nonneg (R k ell h : ℕ) (S : Finset ℕ) :
    0 ≤ pointInside R k ell h S := by
  unfold pointInside
  exact div_nonneg (primeLocalMain_nonneg 1 R ell h S)
    (pow_nonneg (Real.log_natCast_nonneg R) _)

theorem pointOutside_nonneg (R k ell h : ℕ) (S : Finset ℕ) :
    0 ≤ pointOutside R k ell h S := by
  unfold pointOutside
  exact div_nonneg (primeLocalMain_nonneg 1 R ell h S)
    (pow_nonneg (Real.log_natCast_nonneg R) _)

#print axioms sum_reduced_root_indicator_complete
#print axioms totient_primorial_mul_primeLocalForm
#print axioms primeLocalForm_nonneg
#print axioms primeLocalMain_nonneg
#print axioms pointInside_nonneg
#print axioms pointOutside_nonneg

end GPY.FinitePrimePositive
