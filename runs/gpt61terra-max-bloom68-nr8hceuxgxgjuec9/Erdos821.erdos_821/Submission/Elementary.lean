import Mathlib

/-!
# An elementary case of Erdős Problem 821

For each odd prime `p`, the distinct numbers `p` and `2 * p` both have
Euler totient `p - 1`. Thus the totient fiber over `p - 1` has at least two
elements. Since there are arbitrarily large primes, this proves the desired
infinitude when `ε ≥ 1`: the power `(p - 1) ^ (1 - ε)` is at most one.

The fiber finiteness proof below is important because `Set.ncard` is defined
as zero for infinite sets. This file does not claim the remaining case
`0 < ε < 1`.
-/

namespace Erdos821

/-- The number of natural numbers whose Euler totient is `n`. This is the
same transparent `Set.ncard` definition as the count in Problem 821. -/
noncomputable def fiberCount (n : ℕ) : ℕ :=
  {m : ℕ | Nat.totient m = n}.ncard

/-- A uniform bound on the members of a given totient fiber. -/
theorem totient_fiber_bound (n m : ℕ) (h : Nat.totient m = n) :
    m ≤ n * primorial (n + 1) := by
  by_cases hn : n = 0
  · have hm : m = 0 := Nat.totient_eq_zero.mp (h.trans hn)
    simp [hm, hn]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let radical : ℕ := ∏ p ∈ m.primeFactors, p
  have hrad_dvd_m : radical ∣ m := Nat.prod_primeFactors_dvd m
  -- Euler's product formula shows that the quotient by the radical divides `n`.
  have hquot_dvd_n : m / radical ∣ n := by
    rw [← h, Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_right _ _
  -- Every prime factor `p` of `m` satisfies `p - 1 ∣ n`, hence `p ≤ n + 1`.
  have hprimes_subset : m.primeFactors ⊆ (n + 1).primesLE := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hpred_dvd_n : p - 1 ∣ n := by
      simpa [Nat.totient_prime hp_prime, h] using Nat.totient_dvd_of_dvd hp_dvd_m
    have hpred_le : p - 1 ≤ n := Nat.le_of_dvd hnpos hpred_dvd_n
    rw [Nat.mem_primesLE]
    exact ⟨by omega, hp_prime⟩
  have hrad_dvd_primorial : radical ∣ primorial (n + 1) := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hprimes_subset
  have hm_dvd_bound : m ∣ n * primorial (n + 1) := by
    calc
      m = (m / radical) * radical := (Nat.div_mul_cancel hrad_dvd_m).symm
      _ ∣ n * primorial (n + 1) := Nat.mul_dvd_mul hquot_dvd_n hrad_dvd_primorial
  exact Nat.le_of_dvd (mul_pos hnpos (primorial_pos _)) hm_dvd_bound

/-- Every Euler-totient fiber, including the fiber over zero, is finite. -/
theorem totient_fiber_finite (n : ℕ) : {m : ℕ | Nat.totient m = n}.Finite := by
  apply (Set.finite_Iic (n * primorial (n + 1))).subset
  intro m hm
  exact totient_fiber_bound n m hm

/-- An odd prime `p` and `2 * p` are distinct members of the fiber of `p - 1`. -/
theorem two_le_fiberCount_prime_pred (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    2 ≤ fiberCount (p - 1) := by
  have hne : p ≠ 2 * p := by
    have hp_pos := hp.pos
    omega
  have hpair : ({p, 2 * p} : Set ℕ) ⊆ {m : ℕ | Nat.totient m = p - 1} := by
    intro m hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact Nat.totient_prime hp
    · change Nat.totient (2 * p) = p - 1
      rw [Nat.totient_two_mul_of_odd hodd, Nat.totient_prime hp]
  have hcard := Set.ncard_le_ncard hpair (totient_fiber_finite (p - 1))
  change 2 ≤ {m : ℕ | Nat.totient m = p - 1}.ncard
  simpa only [Set.ncard_pair hne] using hcard

/-- The exact superlevel set in Problem 821 is infinite for every `ε ≥ 1`. -/
theorem erdos_821_of_one_le (ε : ℝ) (hε : 1 ≤ ε) :
    {n : ℕ | (fiberCount n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro bound
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (bound + 3)
  have hp3 : 3 ≤ p := by omega
  have hpodd : Odd p := hp.odd_iff.mpr hp3
  have htwo : (2 : ℝ) ≤ (fiberCount (p - 1) : ℝ) := by
    exact_mod_cast two_le_fiberCount_prime_pred p hp hpodd
  have hone : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ p - 1 by omega)
  have hpow : ((p - 1 : ℕ) : ℝ) ^ (1 - ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hone (sub_nonpos.mpr hε)
  refine ⟨p - 1, ?_, by omega⟩
  change ((p - 1 : ℕ) : ℝ) ^ (1 - ε) < (fiberCount (p - 1) : ℝ)
  exact lt_of_le_of_lt hpow (lt_of_lt_of_le (by norm_num) htwo)

end Erdos821

#print axioms Erdos821.totient_fiber_finite
#print axioms Erdos821.two_le_fiberCount_prime_pred
#print axioms Erdos821.erdos_821_of_one_le
