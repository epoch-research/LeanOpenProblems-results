import Submission.Maynard.MultiBV
import Submission.Maynard.MultiMass

/-!
# From multidimensional main terms to prime pairs and bounded gaps

The finite detector translates positivity of a prime-log moment into many
prime tuple coordinates.  Combined with the unconditional uniform mass and
prime-moment remainder bounds, an explicit positive *local main-term margin*
would imply the moment inequality.  The cofinal version yields bounded
consecutive gaps.  No such positive local margin or bounded-gap theorem is
asserted unconditionally here.
-/

open Filter Finset Real
open scoped Topology BigOperators

namespace Maynard.PrimeDetector

open Maynard.MultiSieve Maynard.MultiProgressions Maynard.MultiBV Maynard.MultiMass
open GPY.ScaleBounds GPY.Bridge

/-- The prime-log weight is at most the prime indicator times the largest
logarithm in the dyadic window. -/
theorem theta_le_log_mul_indicator {X n s : ℕ} (hX : 1 ≤ X)
    (hn : n ≤ 2 * X) (hs : s ≤ X) :
    GPY.Detector.theta (n + s) ≤ Real.log (3 * (X : ℝ)) * primeIndicator (n + s) := by
  classical
  by_cases hp : (n + s).Prime
  · simpa [primeIndicator, hp] using GPY.TrivialProgression.theta_le_log_threeX hX hn hs
  · simp [GPY.Detector.theta, primeIndicator, hp]

/-- The sum of prime-log moments is bounded by the corresponding sum of
prime-indicator moments times `log(3X)`. -/
theorem thetaMoments_le_log_primeMoments {k X : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hX : 1 ≤ X) (hshift : ∀ i, h i ≤ X) :
    (∑ i : Fin k, thetaMoment X D coeff h i) ≤
      Real.log (3 * (X : ℝ)) *
        ∑ i : Fin k, primeMoment (Finset.Ioc X (2 * X)) D coeff h i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  unfold thetaMoment primeMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn' := (Finset.mem_Ioc.mp hn).2
  have hb := theta_le_log_mul_indicator hX hn' (hshift i)
  have hw := sieveWeight_nonneg D coeff h n
  have hm := mul_le_mul_of_nonneg_right hb hw
  nlinarith

/-- A positive prime-log moment detects more than `r` prime tuple entries. -/
theorem more_than_r_primes_of_thetaMoment {k r X : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hX : 1 ≤ X) (hshift : ∀ i, h i ≤ X)
    (hwin : (r : ℝ) * Real.log (3 * (X : ℝ)) *
        mass (Finset.Ioc X (2 * X)) D coeff h < ∑ i : Fin k, thetaMoment X D coeff h i) :
    ∃ n ∈ Finset.Ioc X (2 * X), 0 < sieveWeight D coeff h n ∧
      r < (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
  have hL : 0 < Real.log (3 * (X : ℝ)) := by
    apply Real.log_pos
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hupper := thetaMoments_le_log_primeMoments D coeff h hX hshift
  have hpos : (r : ℝ) * mass (Finset.Ioc X (2 * X)) D coeff h <
      ∑ i : Fin k, primeMoment (Finset.Ioc X (2 * X)) D coeff h i := by
    apply (mul_lt_mul_iff_of_pos_left hL).mp
    nlinarith
  exact more_than_r_primes_of_moment (Finset.Ioc X (2 * X)) D coeff h hpos

/-- A positive two-prime detector gives a bounded *consecutive* prime gap
starting beyond the dyadic scale. -/
theorem gap_of_positive_thetaMoment {k X H : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hX : 1 ≤ X) (hH : H ≤ X) (hshift : ∀ i, h i ≤ H)
    (hinj : Function.Injective h)
    (hwin : Real.log (3 * (X : ℝ)) * mass (Finset.Ioc X (2 * X)) D coeff h <
      ∑ i : Fin k, thetaMoment X D coeff h i) :
    ∃ m : ℕ, X < Nat.nth Nat.Prime m ∧ primeGap m ≤ H := by
  have hw : ((1 : ℕ) : ℝ) * Real.log (3 * (X : ℝ)) *
      mass (Finset.Ioc X (2 * X)) D coeff h < ∑ i : Fin k, thetaMoment X D coeff h i := by
    simpa using hwin
  obtain ⟨n, hn, hwpos, hcard⟩ := more_than_r_primes_of_thetaMoment (r := 1) D coeff h hX
    (fun i => (hshift i).trans hH) hw
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  have hpi : (n + h i).Prime := (Finset.mem_filter.mp hi).2
  have hpj : (n + h j).Prime := (Finset.mem_filter.mp hj).2
  have hneq : h i ≠ h j := fun heq => hij (hinj heq)
  have hn' := (Finset.mem_Ioc.mp hn).1
  rcases lt_or_gt_of_ne hneq with hij' | hji'
  · obtain ⟨m, hpm, hgap⟩ := GPY.Detector.consecutive_gap_le_of_prime_pair hpi hpj
      (show n + h i < n + h j by omega)
    refine ⟨m, ?_, ?_⟩
    · rw [hpm]
      omega
    · have hji := hshift j
      exact hgap.trans (by omega)
  · obtain ⟨m, hpm, hgap⟩ := GPY.Detector.consecutive_gap_le_of_prime_pair hpj hpi
      (show n + h j < n + h i by omega)
    refine ⟨m, ?_, ?_⟩
    · rw [hpm]
      omega
    · have hij := hshift i
      exact hgap.trans (by omega)

/-- If positive multidimensional moments exist on cofinally many scales for
one fixed injective tuple of diameter at most `H`, then there are cofinally
many consecutive prime gaps of size at most `H`.  The moment hypothesis is
explicit and is not claimed here. -/
theorem cofinal_bounded_gaps_of_thetaMoments {k H : ℕ} (h : Fin k → ℕ)
    (hinj : Function.Injective h) (hshift : ∀ i, h i ≤ H)
    (hwin : ∃ᶠ X : ℕ in atTop, ∃ (D : Finset (Fin k → ℕ))
      (coeff : (Fin k → ℕ) → ℝ),
      Real.log (3 * (X : ℝ)) * mass (Finset.Ioc X (2 * X)) D coeff h <
        ∑ i : Fin k, thetaMoment X D coeff h i) :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ H := by
  intro N
  have hlarge : ∀ᶠ X : ℕ in atTop, max (H + 1) (Nat.nth Nat.Prime N) ≤ X :=
    eventually_ge_atTop _
  obtain ⟨X, ⟨⟨D, coeff, hpos⟩, hX⟩⟩ := (hwin.and_eventually hlarge).exists
  have hH : H ≤ X := (Nat.le_add_right H 1).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := by have := (le_max_left (H + 1) (Nat.nth Nat.Prime N)).trans hX; omega
  obtain ⟨m, hm, hgap⟩ := gap_of_positive_thetaMoment D coeff h hX1 hH hshift hinj hpos
  have hle : Nat.nth Nat.Prime N ≤ Nat.nth Nat.Prime m := by
    have := (le_max_right (H + 1) (Nat.nth Nat.Prime N)).trans hX
    omega
  have hNm : N ≤ m := (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1 hle
  exact ⟨m, hNm, hgap⟩

#print axioms thetaMoments_le_log_primeMoments
#print axioms more_than_r_primes_of_thetaMoment
#print axioms gap_of_positive_thetaMoment
#print axioms cofinal_bounded_gaps_of_thetaMoments

end Maynard.PrimeDetector
