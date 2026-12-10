import FormalConjecturesUtil

/-!
# An elementary factorial bound for coprime intervals

Among the first `k + 1` terms of an arithmetic progression with common difference
`k!` and initial term congruent to `1` modulo `k!`, no prime divides two terms.
This gives a uniform interval bound when the number of distinct prime factors
of the modulus is at most `k`.
-/

namespace Erdos970.Aux

/-- A prime dividing a term congruent to `1` modulo `k!` is greater than `k`. -/
theorem prime_gt_of_dvd_factorial_progression {k p j : ℕ} {b : ℤ}
    (hb : (k.factorial : ℤ) ∣ b - 1) (hp : p.Prime)
    (hdiv : (p : ℤ) ∣ b + (j : ℤ) * (k.factorial : ℤ)) : k < p := by
  by_contra h
  have hpd : (p : ℤ) ∣ (k.factorial : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos (by omega))
  have hpb : (p : ℤ) ∣ b := by
    simpa using dvd_sub hdiv (dvd_mul_of_dvd_right hpd (j : ℤ))
  have hpone : (p : ℤ) ∣ (1 : ℤ) := by
    simpa using dvd_sub hpb (dvd_trans hpd hb)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hpone)

/-- A prime divides at most one of the first `k + 1` terms of the progression. -/
theorem eq_of_prime_dvd_two_factorial_progression_terms
    (k : ℕ) (b : ℤ) (hb : (k.factorial : ℤ) ∣ b - 1)
    {p j l : ℕ} (hp : p.Prime) (hj : j ≤ k) (hl : l ≤ k)
    (hpj : (p : ℤ) ∣ b + (j : ℤ) * (k.factorial : ℤ))
    (hpl : (p : ℤ) ∣ b + (l : ℤ) * (k.factorial : ℤ)) : j = l := by
  have hkp : k < p := prime_gt_of_dvd_factorial_progression hb hp hpj
  have hnot : ¬ (p : ℤ) ∣ (k.factorial : ℤ) := by
    rw [Int.natCast_dvd_natCast, hp.dvd_factorial]
    omega
  have hdiff : (p : ℤ) ∣ ((j : ℤ) - l) * (k.factorial : ℤ) := by
    simpa only [sub_mul, add_sub_add_left_eq_sub] using dvd_sub hpj hpl
  have hdiff' : (p : ℤ) ∣ (j : ℤ) - l :=
    ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hdiff).resolve_right hnot
  have hsmall : (((j : ℤ) - l).natAbs : ℤ) < (p : ℤ) := by
    rw [Int.natCast_natAbs, abs_lt]
    constructor <;> omega
  have heq : (j : ℤ) - l = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiff' (by
      rw [Int.natAbs_natCast]
      exact_mod_cast hsmall)
  exact_mod_cast (sub_eq_zero.mp heq)

/-- Every interval of `(k + 1) * k!` consecutive integers contains an integer
coprime to any positive modulus with at most `k` distinct prime factors. -/
theorem exists_coprime_in_factorial_interval (k n : ℕ) (hn : 0 < n)
    (hk : n.primeFactors.card ≤ k) (a : ℤ) :
    ∃ i : ℕ, i < (k + 1) * k.factorial ∧ (a + i).natAbs.Coprime n := by
  classical
  obtain ⟨r, hr, hrmod⟩ := Int.existsUnique_equiv_nat (1 - a)
    (b := (k.factorial : ℤ)) (by exact_mod_cast Nat.factorial_pos k)
  have hrk : r < k.factorial := by exact_mod_cast hr
  have hb : (k.factorial : ℤ) ∣ a + r - 1 := by
    convert hrmod.symm.dvd using 1
    ring
  have hcan : ∃ j : Fin (k + 1),
      (a + r + (j.val : ℤ) * (k.factorial : ℤ)).natAbs.Coprime n := by
    by_contra hnone
    have hbad : ∀ j : Fin (k + 1), ∃ p : ℕ,
        p ∈ n.primeFactors ∧
          (p : ℤ) ∣ a + r + (j.val : ℤ) * (k.factorial : ℤ) := by
      intro j
      have hnot : ¬ (a + r + (j.val : ℤ) * (k.factorial : ℤ)).natAbs.Coprime n :=
        fun hc => hnone ⟨j, hc⟩
      obtain ⟨p, hp, hpj, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      exact ⟨p, hp.mem_primeFactors hpn (by omega), Int.natCast_dvd.mpr hpj⟩
    choose p hpmem hpdiv using hbad
    let f : Fin (k + 1) → {p : ℕ // p ∈ n.primeFactors} :=
      fun j => ⟨p j, hpmem j⟩
    have hfi : Function.Injective f := by
      intro j l h
      apply Fin.ext
      have hpEq : p j = p l := congrArg Subtype.val h
      apply eq_of_prime_dvd_two_factorial_progression_terms k (a + r) hb
        (Nat.prime_of_mem_primeFactors (hpmem j))
        (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ l.isLt) (hpdiv j)
      simpa only [hpEq] using hpdiv l
    have hcard : k + 1 ≤ n.primeFactors.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using
        Fintype.card_le_of_injective f hfi
    omega
  obtain ⟨j, hj⟩ := hcan
  refine ⟨r + j.val * k.factorial, ?_, ?_⟩
  · calc
      r + j.val * k.factorial < k.factorial + j.val * k.factorial :=
        Nat.add_lt_add_right hrk _
      _ ≤ k.factorial + k * k.factorial :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)) _
      _ = (k + 1) * k.factorial := by ring
  · simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using hj

end Erdos970.Aux
