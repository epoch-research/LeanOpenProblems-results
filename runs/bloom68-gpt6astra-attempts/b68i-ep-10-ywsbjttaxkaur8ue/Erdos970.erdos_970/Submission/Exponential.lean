import Submission.Basic

/-!
# An exponential uniform bound

A sum of `m` geometric sequences which vanishes at the first `m` indices
vanishes everywhere. Applying this to a product of prime-root detectors gives
an interval bound of `2 ^ k`. This is not a quadratic bound.
-/

namespace JacobsthalAux

open scoped BigOperators

/-- Initial zeros determine a finite sum of geometric sequences. The bases need
not be distinct, and may be zero. -/
theorem geometric_sum_zero_of_initial {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b c : ι → ℂ)
    (h : ∀ n < s.card, ∑ i ∈ s, c i * b i ^ n = 0) :
    ∀ n : ℕ, ∑ i ∈ s, c i * b i ^ n = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
      have hdiff (n : ℕ) :
          (∑ i ∈ insert a s, c i * b i ^ (n + 1)) -
            b a * (∑ i ∈ insert a s, c i * b i ^ n) =
          ∑ i ∈ s, (c i * (b i - b a)) * b i ^ n := by
        calc
          _ = ∑ i ∈ insert a s,
              (c i * b i ^ (n + 1) - b a * (c i * b i ^ n)) := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum]
          _ = ∑ i ∈ insert a s, (c i * (b i - b a)) * b i ^ n := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [pow_succ]
                ring
          _ = _ := by simp [Finset.sum_insert, ha]
      have hsmall : ∀ n < s.card, ∑ i ∈ s, (c i * (b i - b a)) * b i ^ n = 0 := by
        intro n hn
        rw [← hdiff]
        have h0 := h n (by rw [Finset.card_insert_of_notMem ha]; omega)
        have h1 := h (n + 1) (by rw [Finset.card_insert_of_notMem ha]; omega)
        rw [h0, h1]
        ring
      have hall := ih (fun i => c i * (b i - b a)) hsmall
      intro n
      induction n with
      | zero => exact h 0 (by rw [Finset.card_insert_of_notMem ha]; omega)
      | succ n hn =>
          have hd := hdiff n
          rw [hall n, hn, mul_zero, sub_zero] at hd
          exact hd

/-- The expansion of `r` two-term geometric factors has at most `2 ^ r`
geometric summands, so that many initial zeros force every value to vanish. -/
theorem geometric_product_zero_of_initial {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b d : ι → ℂ)
    (h : ∀ n < 2 ^ s.card, ∏ i ∈ s, (b i ^ n - d i) = 0) :
    ∀ n : ℕ, ∏ i ∈ s, (b i ^ n - d i) = 0 := by
  have hexpand (n : ℕ) :
      (∏ i ∈ s, (b i ^ n - d i)) =
        ∑ t ∈ s.powerset, (∏ i ∈ s \ t, -d i) * (∏ i ∈ t, b i) ^ n := by
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_pow, mul_comm]
  have hz := geometric_sum_zero_of_initial s.powerset
    (fun t => ∏ i ∈ t, b i) (fun t => ∏ i ∈ s \ t, -d i) (by
      intro n hn
      rw [← hexpand]
      exact h n (by simpa using hn))
  intro n
  rw [hexpand]
  exact hz n

/-- The prime-residue detector has a nonzero value among its first `2 ^ k`
values. The previously established factorial bound supplies a nonzero value
somewhere, without using either target conjecture. -/
theorem exists_avoiding_prime_residues_two_pow (k : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hcard : P.card ≤ k) (r : ℕ → ℕ) :
    ∃ i < 2 ^ k, ∀ p ∈ P, i % p ≠ r p % p := by
  classical
  let z : ℕ → ℂ := fun p => Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hpow (p : ℕ) (hp : p ∈ P) (i j : ℕ) :
      z p ^ i = z p ^ j ↔ i % p = j % p := by
    have hroot : IsPrimitiveRoot (z p) p :=
      Complex.isPrimitiveRoot_exp p (hprime p hp).ne_zero
    simpa only [← hroot.eq_orderOf] using
      (hroot.isOfFinOrder (hprime p hp).ne_zero).pow_inj_mod (n := i) (m := j)
  by_contra hnone
  have hzero : ∀ i < 2 ^ P.card, ∏ p ∈ P, (z p ^ i - z p ^ r p) = 0 := by
    intro i hi
    have hfail : ¬ ∀ p ∈ P, i % p ≠ r p % p := by
      intro havoid
      apply hnone
      exact ⟨i, hi.trans_le (Nat.pow_le_pow_right (by omega) hcard), havoid⟩
    push Not at hfail
    obtain ⟨p, hp, heq⟩ := hfail
    exact Finset.prod_eq_zero hp (sub_eq_zero.mpr ((hpow p hp i (r p)).mpr heq))
  have hall := geometric_product_zero_of_initial P z (fun p => z p ^ r p) hzero
  obtain ⟨i, _, hi⟩ := exists_avoiding_prime_residues_factorial k P hprime hcard r
  have hnz : (∏ p ∈ P, (z p ^ i - z p ^ r p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact sub_ne_zero.mpr (fun h => hi p hp ((hpow p hp i (r p)).mp h))
  exact hnz (hall i)

/-- An interval of `2 ^ k` consecutive integers contains an integer coprime to
any positive natural number with at most `k` distinct prime factors. -/
theorem exists_coprime_shift_two_pow (k n : ℕ) (hn : 0 < n)
    (hcard : n.primeFactors.card ≤ k) (a : ℤ) :
    ∃ i : ℕ, i < 2 ^ k ∧ (a + (i : ℤ)).natAbs.Coprime n := by
  obtain ⟨i, hi, hiavoid⟩ := exists_avoiding_prime_residues_two_pow k n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard
    (fun p => ((-a) % (p : ℤ)).toNat)
  refine ⟨i, hi, Nat.Coprime.symm (Nat.coprime_of_dvd ?_)⟩
  intro p hp hpn hpai
  apply hiavoid p (hp.mem_primeFactors hpn (Nat.ne_of_gt hn))
  have hdvd : (p : ℤ) ∣ a + (i : ℤ) := Int.natCast_dvd.mpr hpai
  have hmod : Int.ModEq (p : ℤ) (i : ℤ) (-a) := by
    have hz := Int.modEq_zero_iff_dvd.mpr hdvd
    simpa using hz.sub (Int.ModEq.refl a)
  have hnonneg : 0 ≤ (-a) % (p : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
  apply Int.natCast_modEq_iff.mp
  change (i : ℤ) % (p : ℤ) = ((((-a) % (p : ℤ)).toNat : ℕ) : ℤ) % (p : ℤ)
  rw [Int.toNat_of_nonneg hnonneg, Int.emod_emod]
  exact hmod

end JacobsthalAux
