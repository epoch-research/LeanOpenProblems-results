import Submission.PrimePool
import Submission.SubsetProducts

/-!
# A quantitative finite construction

A product-one threshold for a prime pool gives an explicit binomial lower bound
on the number of Carmichael numbers up to a prescribed product height. The
threshold hypothesis is retained explicitly; it is not asserted for arbitrary
prime pools.
-/

open Nat
open scoped BigOperators

namespace Erdos1057.Auxiliary

/-- An explicit multiplicative lower bound furnished by a prime pool and a
short product-one threshold. All hypotheses are finite and the counting set is
exactly the set used in the conjecture. -/
theorem choose_le_carmichael_count_mul
    (P : Finset ℕ) (M D t Y : ℕ)
    (hprime : ∀ p ∈ P, p.Prime)
    (hdiv : ∀ p ∈ P, p - 1 ∣ M)
    (hbound : ∀ p ∈ P, p ≤ Y)
    (hY : 1 ≤ Y)
    (hzero : ∀ S ⊆ P, D ≤ S.card →
      ∃ U ⊆ S, U.Nonempty ∧ M ∣ (∏ p ∈ U, p) - 1)
    (ht : D + 1 ≤ t) :
    Nat.choose P.card t ≤
      {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ (Y : ℝ) ^ t}.ncard *
        (∑ j ∈ Finset.range D, Nat.choose P.card j) := by
  classical
  let g : ℕ → ZMod M := fun p ↦ p
  have hzero' : ∀ S ⊆ P, D ≤ S.card →
      ∃ U ⊆ S, U.Nonempty ∧ (∏ p ∈ U, g p) = 1 := by
    intro S hSP hDS
    obtain ⟨U, hUS, hU, hmod⟩ := hzero S hSP hDS
    refine ⟨U, hUS, hU, ?_⟩
    have hpos : 1 ≤ ∏ p ∈ U, p :=
      (one_lt_prod_of_primes (fun p hp ↦ hprime p (hSP (hUS hp))) hU).le
    have hm := (Nat.modEq_iff_dvd' hpos).mpr hmod
    have he := (ZMod.natCast_eq_natCast_iff 1 (∏ p ∈ U, p) M).mpr hm
    simpa [g] using he.symm
  let F := P.powerset.filter fun U ↦
    (∏ p ∈ U, g p) = 1 ∧ t - D + 1 ≤ U.card ∧ U.card ≤ t
  have hFsub : ∀ U ∈ F, U ⊆ P := by
    intro U hU
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  have hFcard : ∀ U ∈ F, 2 ≤ U.card := by
    intro U hU
    have hc := (Finset.mem_filter.mp hU).2.2.1
    omega
  have hFmod : ∀ U ∈ F, M ∣ (∏ p ∈ U, p) - 1 := by
    intro U hU
    have hpos : 1 ≤ ∏ p ∈ U, p :=
      (one_lt_prod_of_primes (fun p hp ↦ hprime p (hFsub U hU hp))
        (Finset.card_pos.mp (by have := hFcard U hU; omega))).le
    apply (Nat.modEq_iff_dvd' hpos).mp
    apply (ZMod.natCast_eq_natCast_iff 1 (∏ p ∈ U, p) M).mp
    have he := (Finset.mem_filter.mp hU).2.1
    simpa [g] using he.symm
  have hFbound : ∀ U ∈ F, ((∏ p ∈ U, p : ℕ) : ℝ) ≤ (Y : ℝ) ^ t := by
    intro U hU
    have hprod : (∏ p ∈ U, p) ≤ Y ^ U.card := by
      exact Finset.prod_le_pow_card U (fun p ↦ p) Y
        (fun p hp ↦ hbound p (hFsub U hU hp))
    have hpow : Y ^ U.card ≤ Y ^ t :=
      pow_right_mono₀ hY (Finset.mem_filter.mp hU).2.2.2
    exact_mod_cast hprod.trans hpow
  have hcount := prime_pool_family_card_le hprime hdiv hFsub hFcard hFmod hFbound
  apply (product_one_subset_count P g D t hzero' (by omega)).trans
  convert Nat.mul_le_mul_right
    (∑ j ∈ Finset.range D, Nat.choose P.card j) hcount using 1 <;> congr 2
  ext U
  simp only [F, Finset.mem_filter]

end Erdos1057.Auxiliary
