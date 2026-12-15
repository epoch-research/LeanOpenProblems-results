import Submission.Restrictions
import Submission.PrimeBound

/-!
# A prime divisor forced by the pair estimate

For distinct odd moduli greater than one, simultaneous coverage implies
that at least one of the moduli is divisible by 3.
-/

namespace Erdos7
open Finset

/-- The second moment inequality on the prime set of the given system. -/
theorem Family.pair_bound (F : Family) (h : F.Covers) :
    1 ≤ Pairs.cost (fun i : F.primes ↦ i.val) univ := by
  obtain ⟨a, ha⟩ := F.to_box h
  exact Pairs.cost_ge_one (fun i : F.primes ↦ i.val)
    (fun i ↦ (Nat.mem_primeFactors.mp i.property).1.one_lt) ha

/-- Some modulus of an odd covering system is divisible by 3, allowing
arbitrary prime powers. -/
theorem Family.three_divides (F : Family) (h : F.Covers) : ∃ i, 3 ∣ F.m i := by
  have ht : 3 ∈ F.primes := by
    by_contra hn
    have hp (i : F.primes) : i.val.Prime := (Nat.mem_primeFactors.mp i.property).1
    have hl (i : F.primes) : 5 ≤ i.val := by
      have hodd := Nat.odd_iff.mp (F.period_odd.of_dvd_nat (Nat.mem_primeFactors.mp i.property).2.1)
      have := F.prime_ge_three i
      have he : i.val ≠ 3 := fun he ↦ hn (he ▸ i.property)
      omega
    exact (Pairs.cost_lt_one (p := fun i : F.primes ↦ i.val) (fun _ _ h ↦ h) hp hl univ).not_ge
      (F.pair_bound h)
  let _ := F.finiteIndex
  obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff (S := univ) (Nat.prime_iff.mp Nat.prime_three) F.m).mp
    (Nat.mem_primeFactors.mp ht).2.1
  exact ⟨i, hi⟩

/-- Another prime from the set `{5, 7, 11}` must also occur. -/
theorem Family.second_prime (F : Family) (h : F.Covers) :
    ∃ i, 5 ∣ F.m i ∨ 7 ∣ F.m i ∨ 11 ∣ F.m i := by
  let _ := F.finiteIndex
  obtain ⟨i, hi⟩ := F.three_divides h
  let t : F.primes := ⟨3, Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, hi.trans (F.dvd_period i), F.period_pos.ne'⟩⟩
  have hp (j : F.primes) := (Nat.mem_primeFactors.mp j.property).1
  have he : ∃ j : F.primes, j ≠ t ∧ j.val < 13 := by
    by_contra! hn
    exact (Pairs.cost_gap (p := fun j : F.primes ↦ j.val) (fun _ _ h ↦ h) hp t rfl hn).not_ge
      (F.pair_bound h)
  obtain ⟨j, hj, hl⟩ := he
  have hd := (Nat.mem_primeFactors.mp j.property).2.1
  obtain ⟨k, _, hk⟩ := (Prime.dvd_finsetProd_iff (S := univ) (Nat.prime_iff.mp (hp j)) F.m).mp hd
  have h3 : j.val ≠ 3 := fun h ↦ hj (Subtype.ext h)
  have hodd := Nat.odd_iff.mp ((F.odd k).of_dvd_nat hk)
  have h9 : j.val ≠ 9 := by
    intro he
    have hpj := hp j
    rw [he] at hpj
    exact (by decide : ¬Nat.Prime 9) hpj
  have := F.prime_ge_three j
  have hc : j.val = 5 ∨ j.val = 7 ∨ j.val = 11 := by omega
  exact ⟨k, by rcases hc with h5|h7|h11 <;> simp_all⟩

end Erdos7
