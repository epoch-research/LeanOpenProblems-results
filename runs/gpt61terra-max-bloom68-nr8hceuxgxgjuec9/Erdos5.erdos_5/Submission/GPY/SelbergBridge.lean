import Submission.GPY.RootDensity
import Submission.GPY.Unweighted
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Primorial

/-!
# Exact Selberg diagonalization of the GPY mass main term

For a nonempty admissible tuple, its root density satisfies Mathlib's
`BoundingSieve` conditions.  Taking the sieve primes up to `R`, every
squarefree coefficient supported on `1 ≤ d ≤ R` is supported on divisors
of the primorial.  We connect the actual GPY lcm sum to Mathlib's verified
Selberg diagonalization.  This is a finite identity, not its asymptotic
estimation; it uses neither BV nor the small-gap theorem.
-/

open Finset
open scoped BigOperators

namespace GPY.SelbergBridge

open GPY.Detector GPY.DivisorExpansion GPY.RootBounds GPY.RootCRT GPY.RootPrime
open GPY.RootDensity GPY.SingularSubsets GPY.Unweighted GPY.ErrorMultiplicity

/-- The usual local admissibility condition for a finite tuple. -/
def Admissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (setResidues p S).card < p

/-- Nonempty tuples have at least one occupied residue modulo every prime. -/
theorem massDensity_prime_pos (S : Finset ℕ) (hS : S.Nonempty)
    (p : ℕ) (hp : p.Prime) : 0 < massDensity S p := by
  rw [massDensity_prime p hp S]
  apply div_pos
  · have hc : 0 < (setResidues p S).card := by
      apply Finset.card_pos.mpr
      exact hS.image (fun h => h % p)
    exact_mod_cast hc
  · exact_mod_cast hp.pos

/-- Admissibility says that the unweighted local density is strictly less
than one at each prime. -/
theorem massDensity_prime_lt_one (S : Finset ℕ) (hS : Admissible S)
    (p : ℕ) (hp : p.Prime) : massDensity S p < 1 := by
  rw [massDensity_prime p hp S]
  apply (div_lt_one (by exact_mod_cast hp.pos)).2
  exact_mod_cast hS p hp

/-- A finite sieve instance with the actual tuple-root density.  The support
and total mass are irrelevant for the algebraic diagonalization. -/
noncomputable def massSieve (R : ℕ) (S : Finset ℕ) (hne : S.Nonempty)
    (hadm : Admissible S) : BoundingSieve where
  support := ∅
  prodPrimes := primorial R
  prodPrimes_squarefree := squarefree_primorial R
  weights := fun _ => 0
  weights_nonneg := by intro n; simp
  totalMass := 0
  nu := massDensity S
  nu_mult := massDensity_multiplicative S
  nu_pos_of_prime := by
    intro p hp hdiv
    exact massDensity_prime_pos S hne p hp
  nu_lt_one_of_prime := by
    intro p hp hdiv
    exact massDensity_prime_lt_one S hadm p hp

/-- Restrict an arbitrary coefficient to the GPY divisor range. -/
noncomputable def paddedWeight (R : ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∈ Finset.Icc 1 R then w d else 0

/-- Every squarefree GPY-range divisor divides the primorial. -/
theorem mem_primorial_divisors_of_squarefree {R d : ℕ}
    (hd : d ∈ Finset.Icc 1 R) (hsf : Squarefree d) :
    d ∈ (primorial R).divisors := by
  apply Nat.mem_divisors.mpr
  refine ⟨hsf.dvd_primorial.trans (primorial_dvd_primorial (Finset.mem_Icc.mp hd).2), ?_⟩
  exact (primorial_pos R).ne'

/-- For any squarefree-supported coefficient, padding lets us replace the
short divisor range by all divisors of the primorial. -/
theorem sum_eq_primorial_divisors (R : ℕ) (w f : ℕ → ℝ)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    (∑ d ∈ Finset.Icc 1 R, w d * f d) =
      ∑ d ∈ (primorial R).divisors, paddedWeight R w d * f d := by
  classical
  let D := Finset.Icc 1 R
  let T := D.filter Squarefree
  let E := (primorial R).divisors
  have hTD : T ⊆ D := Finset.filter_subset _ _
  have hTE : T ⊆ E := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    exact mem_primorial_divisors_of_squarefree hd'.1 hd'.2
  have hD : (∑ d ∈ T, w d * f d) = ∑ d ∈ D, w d * f d := by
    apply Finset.sum_subset hTD
    intro d hd hnot
    have hn : ¬ Squarefree d := by
      intro hs
      exact hnot (Finset.mem_filter.mpr ⟨hd, hs⟩)
    simp [hsupp d hn]
  have hT : (∑ d ∈ T, w d * f d) =
      ∑ d ∈ T, paddedWeight R w d * f d := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdD : d ∈ Finset.Icc 1 R := (Finset.mem_filter.mp hd).1
    rw [paddedWeight, if_pos hdD]
  have hE : (∑ d ∈ T, paddedWeight R w d * f d) =
      ∑ d ∈ E, paddedWeight R w d * f d := by
    apply Finset.sum_subset hTE
    intro d hd hnot
    by_cases hdD : d ∈ D
    · have hn : ¬ Squarefree d := by
        intro hs
        exact hnot (Finset.mem_filter.mpr ⟨hdD, hs⟩)
      have hdD' : d ∈ Finset.Icc 1 R := hdD
      rw [paddedWeight, if_pos hdD', hsupp d hn, zero_mul]
    · have hdD' : d ∉ Finset.Icc 1 R := hdD
      rw [paddedWeight, if_neg hdD', zero_mul]
  exact hD.symm.trans (hT.trans hE)

/-- The finite GPY mass lcm sum can be written entirely over divisors of
its sieve primorial. -/
theorem unweightedMain_eq_primorial (R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    unweightedMain 1 R S w =
      ∑ d ∈ (primorial R).divisors, ∑ e ∈ (primorial R).divisors,
        paddedWeight R w d * paddedWeight R w e * massDensity S (Nat.lcm d e) := by
  classical
  let D := Finset.Icc 1 R
  let E := (primorial R).divisors
  have hraw : unweightedMain 1 R S w =
      ∑ d ∈ D, w d * ∑ e ∈ D, w e * massDensity S (Nat.lcm d e) := by
    unfold unweightedMain
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    simp only [massDensity_apply, Nat.cast_one, one_div, div_eq_mul_inv]
    ring
  have hinner : ∀ d, (∑ e ∈ D, w e * massDensity S (Nat.lcm d e)) =
      ∑ e ∈ E, paddedWeight R w e * massDensity S (Nat.lcm d e) := by
    intro d
    exact sum_eq_primorial_divisors R w (fun e => massDensity S (Nat.lcm d e)) hsupp
  rw [hraw]
  simp_rw [hinner]
  rw [sum_eq_primorial_divisors R w
    (fun d => ∑ e ∈ E, paddedWeight R w e * massDensity S (Nat.lcm d e)) hsupp]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  ring

/-- Mathlib's `lambdaSquared` main sum is the corresponding lcm-density
quadratic form. -/
theorem massSieve_main_eq_lcm (R : ℕ) (S : Finset ℕ) (hne : S.Nonempty)
    (hadm : Admissible S) (w : ℕ → ℝ) :
    (massSieve R S hne hadm).mainSum (BoundingSieve.lambdaSquared w) =
      ∑ d ∈ (primorial R).divisors, ∑ e ∈ (primorial R).divisors,
        w d * w e * massDensity S (Nat.lcm d e) := by
  let s := massSieve R S hne hadm
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  have hddiv : d ∣ primorial R := (Nat.mem_divisors.mp hd).1
  have hgcd : Nat.gcd d e ∣ s.prodPrimes := (Nat.gcd_dvd_left d e).trans hddiv
  have hneν : massDensity S (Nat.gcd d e) ≠ 0 := BoundingSieve.nu_ne_zero hgcd
  have hlcm := (massDensity_multiplicative S).map_lcm hneν
  change massDensity S d * w d * massDensity S e * w e *
      (massDensity S (Nat.gcd d e))⁻¹ =
        w d * w e * massDensity S (Nat.lcm d e)
  rw [hlcm]
  ring

/-- Exact Selberg diagonalization of the actual GPY unweighted local main
term, for a nonempty admissible tuple.  No asymptotic is asserted here. -/
theorem gpy_unweightedMain_eq_selberg_diagonal (R ell : ℕ) (S : Finset ℕ)
    (hne : S.Nonempty) (hadm : Admissible S) :
    unweightedMain 1 R S (gpyCoefficient R ell S) =
      ∑ r ∈ (primorial R).divisors,
        ((massSieve R S hne hadm).selbergTerms r)⁻¹ *
          (∑ d ∈ (primorial R).divisors,
            if r ∣ d then massDensity S d * paddedWeight R (gpyCoefficient R ell S) d
            else 0) ^ 2 := by
  have hsupport := gpyCoefficient_squarefree_support R ell S
  rw [unweightedMain_eq_primorial R S (gpyCoefficient R ell S) hsupport,
    ← massSieve_main_eq_lcm R S hne hadm (paddedWeight R (gpyCoefficient R ell S)),
    BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  rfl

#print axioms massDensity_prime_pos
#print axioms massDensity_prime_lt_one
#print axioms sum_eq_primorial_divisors
#print axioms unweightedMain_eq_primorial
#print axioms massSieve_main_eq_lcm
#print axioms gpy_unweightedMain_eq_selberg_diagonal

end GPY.SelbergBridge
