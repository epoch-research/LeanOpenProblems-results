import Submission.Maynard.BoundedGaps
import Mathlib.NumberTheory.Bertrand

/-!
# A smaller explicit bounded-gap witness

Any finite set of primes all larger than its cardinality is admissible:
small moduli miss the residue zero, and large moduli have more residues than
tuple elements.  Applying the verified 10,000-dimensional DHL theorem to
consecutive primes with indices 10,000 through 19,999 gives a much smaller
explicit diameter than the factorial-wheel example.
-/

open Finset
open scoped BigOperators

namespace Maynard.PrimeTupleBound

open Maynard.BoundedGaps GPY.SelbergBridge GPY.SingularSubsets

/-- A set of primes each exceeding the size of the set is admissible. -/
theorem large_primes_admissible (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ S.card < q) : Admissible S := by
  classical
  intro p hp
  by_cases hsmall : p ≤ S.card
  · have hzero : 0 ∉ setResidues p S := by
      intro hz
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hz
      have hq' := hS q hq
      have hdiv : p ∣ q := Nat.dvd_of_mod_eq_zero heq
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.1).mp hdiv
      omega
    have hsub : setResidues p S ⊆ (Finset.range p).erase 0 := by
      intro a ha
      apply Finset.mem_erase.mpr
      refine ⟨?_, ?_⟩
      · intro hzeroa
        subst a
        exact hzero ha
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range] at hc
    have hpp : 0 < p := hp.pos
    omega
  · have hc : (setResidues p S).card ≤ S.card := by
      exact Finset.card_image_le
    omega

/-- The `k` primes with zero-based indices from `k` to `2k-1`. -/
noncomputable def largePrimeTuple (k : ℕ) (i : Fin k) : ℕ :=
  Nat.nth Nat.Prime (k + i.val)

theorem largePrimeTuple_injective (k : ℕ) : Function.Injective (largePrimeTuple k) := by
  intro i j hij
  have hidx := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij
  apply Fin.ext
  change k + i.val = k + j.val at hidx
  omega

theorem largePrimeTuple_admissible (k : ℕ) :
    Admissible (Finset.univ.image (largePrimeTuple k)) := by
  classical
  let S := Finset.univ.image (largePrimeTuple k)
  have hc : S.card = k := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (largePrimeTuple_injective k)]
    simp
  apply large_primes_admissible S
  intro q hq
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
  constructor
  · exact Nat.prime_nth_prime _
  · rw [hc]
    have hp := Nat.add_two_le_nth_prime (k + i.val)
    dsimp [largePrimeTuple]
    omega

/-- The width of the concrete 10,000-prime admissible tuple. -/
noncomputable def primeTupleDiameter : ℕ :=
  Nat.nth Nat.Prime 19999 - Nat.nth Nat.Prime 10000

/-- Arbitrarily late consecutive prime gaps are bounded by the diameter of
the primes at indices `10000,...,19999` (zero-based). -/
theorem cofinal_bounded_prime_gaps_by_prime_tuple :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ primeTupleDiameter := by
  intro N
  let h := largePrimeTuple 10000
  let lo := Nat.nth Nat.Prime 10000
  let hi := Nat.nth Nat.Prime 19999
  have hinj : Function.Injective h := largePrimeTuple_injective 10000
  have hadm : Admissible (Finset.univ.image h) := largePrimeTuple_admissible 10000
  have hbound (i : Fin 10000) : lo ≤ h i ∧ h i ≤ hi := by
    constructor
    · apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2
      omega
    · apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2
      have := i.isLt
      omega
  obtain ⟨n, hn, i, j, hij, hpi, hpj⟩ :=
    dhl_10000_2_tuple h hinj hadm (Nat.nth Nat.Prime N)
  have hneq : h i ≠ h j := fun heq => hij (hinj heq)
  rcases lt_or_gt_of_ne hneq with hij' | hji'
  · obtain ⟨m, hpm, hgap⟩ := GPY.Detector.consecutive_gap_le_of_prime_pair hpi hpj
      (show n + h i < n + h j by omega)
    have hNm : N ≤ m := by
      apply (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1
      rw [hpm]
      omega
    refine ⟨m, hNm, ?_⟩
    change primeGap m ≤ hi - lo
    exact hgap.trans (by have := hbound i; have := hbound j; omega)
  · obtain ⟨m, hpm, hgap⟩ := GPY.Detector.consecutive_gap_le_of_prime_pair hpj hpi
      (show n + h j < n + h i by omega)
    have hNm : N ≤ m := by
      apply (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1
      rw [hpm]
      omega
    refine ⟨m, hNm, ?_⟩
    change primeGap m ≤ hi - lo
    exact hgap.trans (by have := hbound i; have := hbound j; omega)

/-- Bertrand's postulate gives a simple numeral-only upper bound on every
prime index. -/
theorem nth_prime_le_two_pow (n : ℕ) : Nat.nth Nat.Prime n ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ n ih =>
      let q := Nat.nth Nat.Prime n
      have hqprime : q.Prime := Nat.prime_nth_prime n
      obtain ⟨p, hp, hqp, hpbound⟩ := Nat.exists_prime_lt_and_le_two_mul q hqprime.ne_zero
      have hnext : Nat.nth Nat.Prime (n + 1) ≤ p := by
        by_contra hn
        have hp_le := Nat.le_nth_of_lt_nth_succ (Nat.lt_of_not_ge hn) hp
        omega
      calc
        _ ≤ p := hnext
        _ ≤ 2 * q := hpbound
        _ ≤ 2 * 2 ^ (n + 1) := Nat.mul_le_mul_left 2 ih
        _ = _ := by simp [pow_succ, Nat.mul_comm]

/-- In particular, a concrete numeral-only gap bound, still far from
optimal but substantially smaller than the factorial construction. -/
theorem cofinal_bounded_prime_gaps_two_pow :
    ∀ N : ℕ, ∃ m ≥ N, primeGap m ≤ 2 ^ 20000 := by
  intro N
  obtain ⟨m, hm, hgap⟩ := cofinal_bounded_prime_gaps_by_prime_tuple N
  refine ⟨m, hm, hgap.trans ?_⟩
  have hprime := nth_prime_le_two_pow 19999
  dsimp [primeTupleDiameter]
  exact (Nat.sub_le _ _).trans (by simpa using hprime)


/-- The numeral-only bound is formally smaller than the earlier factorial
bound; the large power is never evaluated. -/
theorem two_pow_lt_factorial_bound :
    (2 : ℕ) ^ 20000 < Nat.factorial 10000 * 9999 := by
  let I := Finset.Ico 5000 10000
  have hsub : I ⊆ Finset.range 10000 := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr hi'.2
  have hprod : (16 : ℕ) ^ 5000 ≤ Nat.factorial 10000 := by
    calc
      _ = ∏ _i ∈ I, (16 : ℕ) := by
        rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ i ∈ I, (i + 1) := by
        apply Finset.prod_le_prod (fun i hi => Nat.zero_le _)
        intro i hi
        have hi' := Finset.mem_Ico.mp hi
        omega
      _ ≤ ∏ i ∈ Finset.range 10000, (i + 1) := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsub
        · intro i hi; omega
        · intro i hi hn; omega
      _ = _ := Finset.prod_range_add_one_eq_factorial 10000
  have heq : (16 : ℕ) ^ 5000 = (2 : ℕ) ^ 20000 := by
    calc
      _ = ((2 : ℕ) ^ 4) ^ 5000 := by rfl
      _ = (2 : ℕ) ^ (4 * 5000) := (pow_mul 2 4 5000).symm
      _ = _ := by congr 1 <;> omega
  rw [heq] at hprod
  have hf := Nat.factorial_pos 10000
  omega

#print axioms two_pow_lt_factorial_bound

#print axioms large_primes_admissible
#print axioms largePrimeTuple_admissible
#print axioms cofinal_bounded_prime_gaps_by_prime_tuple
#print axioms nth_prime_le_two_pow
#print axioms cofinal_bounded_prime_gaps_two_pow

end Maynard.PrimeTupleBound
