import Submission.Maynard.OutsiderTransformBound

/-!
# Prime-factor majorant for outside-shift distance budgets

For a nonzero distance, the `B(n)=n/φ(n)²` divisor budget is bounded by a
finite product over the large prime divisors of that distance.  This uses
only squarefree Euler products and the existing collision-weight
infrastructure.  The bound is pointwise; averaging is treated separately.
-/

open Finset
open scoped BigOperators

namespace Maynard.OutsiderDistance

open Maynard.PrimeGWeights Maynard.OutsiderTransformBound Maynard.CollisionBudget
open GPY.SingularCollision GPY.SingularSecondMoment GPY.CollisionDivisors

/-- Prime factors of `t` which are not already in the wheel. -/
noncomputable def availablePrimes (W t : ℕ) : Finset ℕ :=
  t.primeFactors.filter (fun p => ¬ p ∣ W)

/-- Their squarefree product. -/
noncomputable def availableRadical (W t : ℕ) : ℕ :=
  ∏ p ∈ availablePrimes W t, p

theorem availablePrimes_prime {W t p : ℕ} (hp : p ∈ availablePrimes W t) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem availableRadical_squarefree (W t : ℕ) : Squarefree (availableRadical W t) := by
  unfold availableRadical
  exact squarefree_prod_primes _ (fun p hp => availablePrimes_prime hp)

theorem availableRadical_pos (W t : ℕ) : 0 < availableRadical W t :=
  Nat.pos_of_ne_zero (availableRadical_squarefree W t).ne_zero

theorem primeFactors_availableRadical (W t : ℕ) :
    (availableRadical W t).primeFactors = availablePrimes W t := by
  unfold availableRadical
  exact Nat.primeFactors_prod (fun p hp => availablePrimes_prime hp)

/-- Every squarefree divisor of `t` coprime to the wheel divides the
available radical. -/
theorem dvd_availableRadical {W t a : ℕ} (ht : 0 < t)
    (ha : Squarefree a) (hcop : Nat.Coprime W a) (had : a ∣ t) :
    a ∣ availableRadical W t := by
  have hsub : a.primeFactors ⊆ availablePrimes W t := by
    intro p hp
    have hpt := Nat.primeFactors_mono had ht.ne' hp
    have hpa := Nat.dvd_of_mem_primeFactors hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hnot : ¬ p ∣ W := fun hpW => hpprime.ne_one
      (Nat.eq_one_of_dvd_coprimes hcop hpW hpa)
    exact Finset.mem_filter.mpr ⟨hpt, hnot⟩
  have hdvd := Finset.prod_dvd_prod_of_subset a.primeFactors (availablePrimes W t) id hsub
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree ha, availableRadical] using hdvd

/-- `B(p)` has a uniform `8/p` upper bound at every prime. -/
theorem B_prime_le_eight_div {p : ℕ} (hp : p.Prime) :
    B p ≤ 8 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hphi : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
    norm_num
  unfold B
  rw [hphi]
  rw [div_le_div_iff₀ (sq_pos_of_pos hpm) hp0]
  nlinarith [sq_nonneg ((p : ℝ) - 2)]

/-- The scalar distance budget is at most the Euler product over primes
not already in the wheel. -/
theorem distanceScalar_le_available_product {W R t : ℕ} (ht : 0 < t) :
    distanceScalar W R t ≤ ∏ p ∈ availablePrimes W t, (1 + B p) := by
  classical
  let P := availablePrimes W t
  let M := availableRadical W t
  let T := (Finset.Icc 1 R).filter
    (fun a => Squarefree a ∧ Nat.Coprime W a ∧ a ∣ t)
  have hM : Squarefree M := availableRadical_squarefree W t
  have hM0 : M ≠ 0 := (availableRadical_pos W t).ne'
  have hsub : T ⊆ M.divisors := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    exact Nat.mem_divisors.mpr ⟨dvd_availableRadical ht ha'.1 ha'.2.1 ha'.2.2, hM0⟩
  have hsum : distanceScalar W R t = ∑ a ∈ T, B a := by
    unfold distanceScalar
    rw [Finset.sum_filter]
  calc
    _ = ∑ a ∈ T, B a := hsum
    _ ≤ ∑ a ∈ M.divisors, B a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha hnot => B_nonneg a)
    _ = ∏ p ∈ M.primeFactors, (1 + B p) := by
      simpa only [BAF_apply] using
        (BAF_multiplicative.prodPrimeFactors_one_add_of_squarefree hM).symm
    _ = _ := by rw [primeFactors_availableRadical]

/-- If the wheel contains all primes through `D`, each scalar budget at a
nonzero distance is bounded by the existing large-prime gap weight. -/
theorem distanceScalar_le_gapWeight {W R D t : ℕ} (ht : 0 < t)
    (hW : ContainsSmallPrimes W D) :
    distanceScalar W R t ≤ gapWeight 2 (D + 1) t := by
  classical
  let P := availablePrimes W t
  let Q := t.primeFactors.filter (fun p => D + 1 ≤ p)
  have hsub : P ⊆ Q := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpprime := Nat.prime_of_mem_primeFactors hp'.1
    have hlarge : D < p := by
      by_contra hnot
      exact hp'.2 (hW p hpprime (Nat.le_of_not_gt hnot))
    exact Finset.mem_filter.mpr ⟨hp'.1, by omega⟩
  have hprod : (∏ p ∈ P, (1 + B p)) ≤ ∏ p ∈ Q, (1 + B p) := by
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hp
      have := B_nonneg p
      linarith
    · intro p hp hpnot
      have := B_nonneg p
      linarith
  have hfac : (∏ p ∈ Q, (1 + B p)) ≤
      ∏ p ∈ Q, (1 + localConstant 2 / (p : ℝ)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have := B_nonneg p
      linarith
    · intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have h := B_prime_le_eight_div hpprime
      have hc : localConstant 2 = 8 := by norm_num [localConstant]
      rw [hc]
      linarith
  exact (distanceScalar_le_available_product ht).trans
    (hprod.trans (by simpa [gapWeight, Q] using hfac))

/-- The vector distance budget is bounded by a product of one-distance
large-prime collision factors, provided no outside shift is a tuple shift. -/
theorem distanceBudget_le_gapProduct {k W R D : ℕ} (h : Fin k → ℕ) (s : ℕ)
    (houtside : ∀ i, s ≠ h i) (hW : ContainsSmallPrimes W D) :
    distanceBudget W R h s ≤
      ∏ i, gapWeight 2 (D + 1) (Nat.dist s (h i)) := by
  unfold distanceBudget
  apply Finset.prod_le_prod
  · intro i hi
    exact distanceScalar_nonneg _ _ _
  · intro i hi
    have hd : 0 < Nat.dist s (h i) := Nat.dist_pos_of_ne (houtside i)
    exact distanceScalar_le_gapWeight hd hW

#print axioms dvd_availableRadical
#print axioms B_prime_le_eight_div
#print axioms distanceScalar_le_available_product
#print axioms distanceScalar_le_gapWeight
#print axioms distanceBudget_le_gapProduct

end Maynard.OutsiderDistance
