import Mathlib

/-!
# A root-in-progression obstruction for `k = l`

This file proves unconditional partial results only.  For a primitive,
positive, increasing arithmetic progression of length `k ≥ 2`, a hypothetical
`k`th-power product cannot have its `k`th root congruent to its first term
modulo the step.  In particular it cannot happen if `k` is coprime to the
Euler totient of the step.  The file does not import either admitted statement
from `Submission.Spec`.
-/

open scoped BigOperators

namespace Erdos672RootMemberBarrier

set_option maxHeartbeats 1000000

/-- If the product is a `k`th power, its root lies between the first term
and the last term, strictly below the latter. -/
theorem root_bounds {k n d q : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hd : 0 < d)
    (hprod : (∏ i ∈ Finset.range k, (n + i*d)) = q^k) :
    n ≤ q ∧ q < n + (k-1)*d := by
  have hk0 : k ≠ 0 := by omega
  have hlow : n^k ≤ q^k := by
    calc
      n^k = ∏ _i ∈ Finset.range k, n := by simp
      _ ≤ ∏ i ∈ Finset.range k, (n+i*d) := by
        apply Finset.prod_le_prod'
        intro i hi
        omega
      _ = q^k := hprod
  have hhigh : q^k < (n+(k-1)*d)^k := by
    calc
      q^k = ∏ i ∈ Finset.range k, (n+i*d) := hprod.symm
      _ < ∏ _i ∈ Finset.range k, (n+(k-1)*d) := by
        apply Finset.prod_lt_prod
        · intro i hi; positivity
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          have hmul : i*d ≤ (k-1)*d := Nat.mul_le_mul_right d (by omega)
          omega
        · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          have : 0 < (k-1)*d := Nat.mul_pos (by omega) hd
          simpa using this
      _ = (n+(k-1)*d)^k := by simp
  exact ⟨(Nat.pow_le_pow_iff_left hk0).mp hlow,
    (Nat.pow_lt_pow_iff_left hk0).mp hhigh⟩

/-- A `k`th-power root cannot be congruent to the first term modulo the step.
The proof uses the coprimality of adjacent terms, not any unproved conjecture. -/
theorem root_not_congruent {k n d q : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n + i*d)) = q^k) :
    ¬ q ≡ n [MOD d] := by
  intro hmod
  obtain ⟨hlo, hhi⟩ := root_bounds hk hn hd hprod
  have hdiv : d ∣ q-n := (Nat.modEq_iff_dvd' hlo).mp hmod.symm
  obtain ⟨j, hj⟩ := hdiv
  have hq : q = n+j*d := by
    rw [Nat.mul_comm] at hj
    omega
  have hj_lt : j < k-1 := by
    by_contra h
    have hjge : k-1 ≤ j := by omega
    have hmul := Nat.mul_le_mul_right d hjge
    rw [hq] at hhi
    omega
  have hnext : j+1 < k := by omega
  have ht : (n+j*d).Coprime d := (Nat.coprime_add_mul_right_left n d j).mpr hcop
  have hcadj : (n+j*d).Coprime (n+(j+1)*d) := by
    have hh : (n+j*d).Coprime (d+(n+j*d)) := Nat.coprime_add_self_right.mpr ht
    convert hh using 1 <;> ring
  have hdivnext : (n+(j+1)*d) ∣ q^k := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun i => n+i*d) (Finset.mem_range.mpr hnext)
  have htcop : (n+(j+1)*d).Coprime q := by
    rw [hq]
    exact hcadj.symm
  have heq : n+(j+1)*d = 1 := (htcop.pow_right k).eq_one_of_dvd hdivnext
  have hgt : 1 < n+(j+1)*d := by
    have hmul : 0 < (j+1)*d := Nat.mul_pos (by omega) hd
    omega
  omega

/-- A simple `k = l` obstruction: if the power map is an automorphism of
units modulo the step, no primitive progression can have a `k`th-power product. -/
theorem no_kth_power_if_coprime_totient {k n d : ℕ}
    (hk : 2 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hkt : (Nat.totient d).Coprime k) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^k := by
  intro hprod
  letI : NeZero d := ⟨by omega⟩
  have hkpos : 0 < k := by omega
  have hPd : (∏ i ∈ Finset.range k, (n+i*d)).Coprime d := by
    apply Nat.Coprime.prod_left
    intro i hi
    exact (Nat.coprime_add_mul_right_left n d i).mpr hcop
  have hqpow : (q^k).Coprime d := by rw [← hprod]; exact hPd
  have hqcop : q.Coprime d := (Nat.coprime_pow_left_iff hkpos q d).mp hqpow
  have hpowers : ((q : ZMod d)^k) = (n : ZMod d)^k := by
    have h := congrArg (fun x : ℕ => (x : ZMod d)) hprod.symm
    simpa only [Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, add_zero, Finset.prod_const, Finset.card_range] using h
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime q hqcop
  let v : (ZMod d)ˣ := ZMod.unitOfCoprime n hcop
  have hcard : (Nat.card (ZMod d)ˣ).Coprime k := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using hkt
  have hupow : u^k = v^k := by
    apply Units.ext
    simpa [u, v] using hpowers
  have huv : u = v := (Nat.Coprime.pow_left_bijective hcard).1 hupow
  have hcast : (q : ZMod d) = (n : ZMod d) := by
    have h := congrArg (fun w : (ZMod d)ˣ => (w : ZMod d)) huv
    simpa [u, v] using h
  exact root_not_congruent hk hn hd hcop hprod
    ((ZMod.natCast_eq_natCast_iff q n d).mp hcast)

/-- For any odd length, a power-of-two step cannot yield a `k`th power. -/
theorem no_kth_power_odd_two_power_step {k n a : ℕ}
    (hk : 2 ≤ k) (hodd : Odd k) (hn : 0 < n) (hcop : n.Coprime (2^a)) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*2^a)) ≠ q^k := by
  apply no_kth_power_if_coprime_totient hk hn (by positivity) hcop
  cases a with
  | zero => simp
  | succ a =>
    rw [Nat.totient_prime_pow_succ Nat.prime_two a]
    simpa using hodd.coprime_two_left.pow_left a

/-- When the length is odd and not divisible by three, the same argument
covers every step whose prime divisors are contained in `{2,3}`. -/
theorem no_kth_power_odd_two_three_step {k n a b : ℕ}
    (hk : 2 ≤ k) (hodd : Odd k) (h3 : ¬ 3 ∣ k) (hn : 0 < n)
    (hcop : n.Coprime (2^a * 3^b)) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*(2^a*3^b))) ≠ q^k := by
  apply no_kth_power_if_coprime_totient hk hn (by positivity) hcop
  have h23 : (2^a).Coprime (3^b) := (show Nat.Coprime 2 3 by decide).pow a b
  rw [Nat.totient_mul h23]
  apply Nat.Coprime.mul_left
  · cases a with
    | zero => simp
    | succ a =>
      rw [Nat.totient_prime_pow_succ Nat.prime_two a]
      simpa using hodd.coprime_two_left.pow_left a
  · cases b with
    | zero => simp
    | succ b =>
      rw [Nat.totient_prime_pow_succ Nat.prime_three b]
      have hthree : (3:ℕ).Coprime k := Nat.prime_three.coprime_iff_not_dvd.mpr h3
      simpa using (hthree.pow_left b).mul_left hodd.coprime_two_left

/-- The first unresolved odd length, restricted to this explicit step family. -/
theorem no_35th_power_two_three_step {n a b : ℕ}
    (hn : 0 < n) (hcop : n.Coprime (2^a * 3^b)) (q : ℕ) :
    (∏ i ∈ Finset.range 35, (n+i*(2^a*3^b))) ≠ q^35 := by
  exact no_kth_power_odd_two_three_step (by omega) (by decide) (by decide) hn hcop q

#print axioms root_bounds
#print axioms root_not_congruent
#print axioms no_kth_power_if_coprime_totient
#print axioms no_kth_power_odd_two_power_step
#print axioms no_kth_power_odd_two_three_step
#print axioms no_35th_power_two_three_step

end Erdos672RootMemberBarrier
