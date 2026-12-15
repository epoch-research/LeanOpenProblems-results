import Submission.Spec
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Elementary partial results for Erdős 672.  Nothing in this file assumes the conjecture. -/

namespace Erdos672Attack

open scoped BigOperators

/-- If a prime exponent in `m` is exactly one, then `m` is not a nontrivial power. -/
theorem ne_pow_of_factorization_eq_one {m p l : ℕ}
    (hf : m.factorization p = 1) (hl : 1 < l) (q : ℕ) : m ≠ q ^ l := by
  intro h
  have hfac := congrArg (fun a : ℕ => a.factorization p) h
  have hmul : 1 = l * q.factorization p := by
    simpa [hf, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] using hfac
  have hl1 : l ∣ 1 := ⟨q.factorization p, hmul⟩
  have : l = 1 := Nat.dvd_one.mp hl1
  omega

/-- A prime that occurs in exactly one nonzero factor, to the first power, obstructs all powers. -/
theorem finset_prod_ne_pow_of_unique_prime_exp
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (i : α) (hi : i ∈ s) (p : ℕ)
    (hnz : ∀ j ∈ s, f j ≠ 0)
    (hfi : (f i).factorization p = 1) (hnot : ∀ j ∈ s, j ≠ i → ¬p ∣ f j)
    (l : ℕ) (hl : 1 < l) (q : ℕ) : (∏ j ∈ s, f j) ≠ q ^ l := by
  apply ne_pow_of_factorization_eq_one (p := p) ?_ hl q
  rw [Nat.factorization_prod hnz]
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · exact hfi
  · intro j hj hji
    exact Nat.factorization_eq_zero_of_not_dvd (hnot j hj hji)
  · intro h
    exact (h hi).elim

/-- Convenient variant when the unique factor is itself the prime. -/
theorem finset_prod_ne_pow_of_unique_prime
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (i : α) (hi : i ∈ s) (p : ℕ) (hp : p.Prime)
    (hnz : ∀ j ∈ s, f j ≠ 0)
    (hfi : f i = p) (hnot : ∀ j ∈ s, j ≠ i → ¬p ∣ f j)
    (l : ℕ) (hl : 1 < l) (q : ℕ) : (∏ j ∈ s, f j) ≠ q ^ l := by
  apply finset_prod_ne_pow_of_unique_prime_exp s f i hi p hnz ?_ hnot l hl q
  simp [hfi, hp.factorization]

/-- A prime in the upper half of a positive progression obstructs every nontrivial power. -/
theorem ap_prod_ne_pow_of_upper_half_prime
    {n d k i : ℕ} (hn : 0 < n) (hd : 0 < d) (hi : i < k)
    (hp : (n + i*d).Prime) (hupper : n + (k-1)*d < 2*(n+i*d))
    (l : ℕ) (hl : 1 < l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n + j*d)) ≠ q ^ l := by
  let p := n + i*d
  have hp' : p.Prime := hp
  have hposp : 0 < p := hp'.pos
  apply finset_prod_ne_pow_of_unique_prime (Finset.range k) (fun j => n+j*d) i
    (Finset.mem_range.mpr hi) p hp' ?_ rfl ?_ l hl q
  · intro j hj
    omega
  · intro j hj hji hdiv
    have hj' : j < k := Finset.mem_range.mp hj
    have hbound : n+j*d < 2*p := by
      have hle : j ≤ k-1 := by omega
      have hm := Nat.mul_le_mul_right d hle
      dsimp [p]
      omega
    have hpos : 0 < n+j*d := by omega
    obtain ⟨a, ha⟩ := hdiv
    have ha1 : a = 1 := by nlinarith
    have heq : n+j*d = n+i*d := by simpa [p, ha1] using ha
    have : j = i := Nat.mul_right_cancel hd (Nat.add_left_cancel heq)
    exact hji this

/-- A large prime divisor appearing only to exponent one is a general obstruction. -/
theorem ap_prod_ne_pow_of_large_singleton
    {n d k i p : ℕ} (hn : 0 < n) (hcop : n.gcd d = 1)
    (hi : i < k) (hp : p.Prime) (hpk : k ≤ p)
    (hdiv : p ∣ n+i*d) (hdiv2 : ¬ p^2 ∣ n+i*d)
    (l : ℕ) (hl : 1 < l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n + j*d)) ≠ q ^ l := by
  have hnzi : n+i*d ≠ 0 := by omega
  have hfi : (n+i*d).factorization p = 1 := by
    have hv1 := (hp.dvd_iff_one_le_factorization hnzi).mp hdiv
    have hv2 : ¬ 2 ≤ (n+i*d).factorization p := by
      intro h
      exact hdiv2 ((hp.pow_dvd_iff_le_factorization hnzi).mpr h)
    omega
  have hpnd : ¬p ∣ d := by
    intro hpd
    have hmul : p ∣ i*d := dvd_mul_of_dvd_right hpd i
    have hpn : p ∣ n := by
      have h := Nat.dvd_sub hdiv hmul
      simpa using h
    have hpone : p ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd hpn hpd
    exact hp.not_dvd_one hpone
  apply finset_prod_ne_pow_of_unique_prime_exp (Finset.range k) (fun j => n+j*d) i
    (Finset.mem_range.mpr hi) p ?_ hfi ?_ l hl q
  · intro j hj
    omega
  · intro j hj hji hdivj
    have hj' : j < k := Finset.mem_range.mp hj
    by_cases hij : i ≤ j
    · have hdiff : p ∣ (j-i)*d := by
        have h := Nat.dvd_sub hdivj hdiv
        simpa only [Nat.add_sub_add_left, Nat.sub_mul] using h
      have hdiff' : p ∣ j-i := (hp.dvd_mul.mp hdiff).resolve_right hpnd
      have hle : p ≤ j-i := Nat.le_of_dvd (by omega) hdiff'
      omega
    · have hdiff : p ∣ (i-j)*d := by
        have h := Nat.dvd_sub hdiv hdivj
        simpa only [Nat.add_sub_add_left, Nat.sub_mul] using h
      have hdiff' : p ∣ i-j := (hp.dvd_mul.mp hdiff).resolve_right hpnd
      have hle : p ≤ i-j := Nat.le_of_dvd (by omega) hdiff'
      omega

/-- In a primitive progression, a term which is itself a prime at least `k` obstructs all powers. -/
theorem ap_prod_ne_pow_of_large_prime_term
    {n d k i : ℕ} (hn : 0 < n) (_hd : 0 < d) (hcop : n.gcd d = 1)
    (hi : i < k) (hp : (n + i*d).Prime) (hpk : k ≤ n + i*d)
    (l : ℕ) (hl : 1 < l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n + j*d)) ≠ q ^ l := by
  let p := n + i*d
  have hp' : p.Prime := hp
  have hself : p ∣ n+i*d := by dsimp [p]; exact dvd_rfl
  have hpnd : ¬p ∣ d := by
    intro hpd
    have hmul : p ∣ i*d := dvd_mul_of_dvd_right hpd i
    have hpn : p ∣ n := by
      have h := Nat.dvd_sub hself hmul
      simpa using h
    have hpone : p ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd hpn hpd
    exact hp'.not_dvd_one hpone
  apply finset_prod_ne_pow_of_unique_prime (Finset.range k) (fun j => n+j*d) i
    (Finset.mem_range.mpr hi) p hp' ?_ rfl ?_ l hl q
  · intro j hj
    omega
  · intro j hj hji hdiv
    have hj' : j < k := Finset.mem_range.mp hj
    by_cases hij : i ≤ j
    · have hdiff : p ∣ (j-i)*d := by
        have h := Nat.dvd_sub hdiv hself
        simpa only [Nat.add_sub_add_left, Nat.sub_mul] using h
      have hdiff' : p ∣ j-i := (hp'.dvd_mul.mp hdiff).resolve_right hpnd
      have hle : p ≤ j-i := Nat.le_of_dvd (by omega) hdiff'
      dsimp [p] at hle
      omega
    · have hdiff : p ∣ (i-j)*d := by
        have h := Nat.dvd_sub hself hdiv
        simpa only [Nat.add_sub_add_left, Nat.sub_mul] using h
      have hdiff' : p ∣ i-j := (hp'.dvd_mul.mp hdiff).resolve_right hpnd
      have hle : p ≤ i-j := Nat.le_of_dvd (by omega) hdiff'
      dsimp [p] at hle
      omega

/-- An all-exponents Erdős 672 subcase: consecutive integers when the first is at most the length.

The proof is Bertrand's postulate: a prime occurs exactly once in the upper half of the interval. -/
theorem consecutive_initial_le_length
    {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hnk : n ≤ k)
    (l : ℕ) (hl : 1 < l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n + j*1)) ≠ q ^ l := by
  let N := n+(k-1)
  let r := N/2
  have hr : r ≠ 0 := by dsimp [r,N]; omega
  obtain ⟨p, hp, hrp, hp2r⟩ := Nat.exists_prime_lt_and_le_two_mul r hr
  have hpN : p ≤ N := by dsimp [r] at hp2r; omega
  have hnp : n ≤ p := by dsimp [r,N] at hrp; omega
  have hNp : N < 2*p := by dsimp [r] at hrp; omega
  let i := p-n
  have hi : i < k := by dsimp [i,N] at *; omega
  have hieq : n+i*1 = p := by dsimp [i]; omega
  have hp' : (n+i*1).Prime := by rw [hieq]; exact hp
  have hupper : n+(k-1)*1 < 2*(n+i*1) := by rw [hieq]; simpa [N] using hNp
  exact ap_prod_ne_pow_of_upper_half_prime hn (by decide) hi hp' hupper l hl q

/-- The analogous result for odd progressions of difference two. -/
theorem odd_progression_initial_le_twice_length
    {n k : ℕ} (hn : 0 < n) (hnodd : n % 2 = 1) (hk : 3 ≤ k) (hnk : n ≤ 2*k-1)
    (l : ℕ) (hl : 1 < l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n + j*2)) ≠ q ^ l := by
  let N := n+(k-1)*2
  let r := N/2
  have hr : r ≠ 0 := by dsimp [r,N]; omega
  obtain ⟨p, hp, hrp, hp2r⟩ := Nat.exists_prime_lt_and_le_two_mul r hr
  have hpN : p ≤ N := by dsimp [r] at hp2r; omega
  have hnp : n ≤ p := by dsimp [r,N] at hrp; omega
  have hNp : N < 2*p := by dsimp [r] at hrp; omega
  have hoddp : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with htwo | hodd
    · dsimp [r,N] at hrp
      omega
    · exact hodd
  let i := (p-n)/2
  have hi : i < k := by dsimp [i,N] at *; omega
  have hieq : n+i*2 = p := by dsimp [i]; omega
  have hp' : (n+i*2).Prime := by rw [hieq]; exact hp
  have hupper : n+(k-1)*2 < 2*(n+i*2) := by rw [hieq]; simpa [N] using hNp
  exact ap_prod_ne_pow_of_upper_half_prime hn (by decide) hi hp' hupper l hl q

/-- For every fixed primitive positive progression, Dirichlet gives arbitrarily
large prefix lengths whose products are not a nontrivial power.  This does NOT
settle the missing quantifier: other lengths can still require a different argument. -/
theorem arbitrarily_long_nonpower_prefixes
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) :
    ∀ K : ℕ, ∃ k > K, ∀ l > 1, ∀ q : ℕ,
      (∏ j ∈ Finset.range k, (n + j*d)) ≠ q ^ l := by
  intro K
  have hcop' : n.Coprime d := Nat.coprime_iff_gcd_eq_one.mpr hcop
  obtain ⟨p, hpbig, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (n+K*d) (Nat.ne_of_gt hd) hcop'
  have hnp : n ≤ p := by omega
  have hpd : d ∣ p-n := (Nat.modEq_iff_dvd' hnp).mp hmod.symm
  obtain ⟨i, hi⟩ := hpd
  have hpin : p = n+i*d := by
    have hi' : p-n = i*d := by simpa [Nat.mul_comm] using hi
    omega
  have hKi : K < i := by
    by_contra hh
    have hle : i ≤ K := by omega
    have hle' := Nat.mul_le_mul_right d hle
    omega
  refine ⟨i+1, by omega, ?_⟩
  intro l hl q
  apply ap_prod_ne_pow_of_upper_half_prime (i := i) hn hd (by omega) ?_ ?_ l hl q
  · rw [← hpin]
    exact hp
  · simp only [Nat.add_sub_cancel]
    rw [← hpin]
    have := hp.pos
    omega

/-- Singleton-prime arguments cannot cover every primitive four-term progression:
    75, 98, 121, 144 have a powerful (squarefull) product. -/
theorem primitive_powerful_example :
    Nat.gcd 75 23 = 1 ∧
    (∏ j ∈ Finset.range 4, (75 + j*23)) = 128066400 ∧
    Nat.Powerful (∏ j ∈ Finset.range 4, (75 + j*23)) := by
  have h2 : (2^5 : ℕ).primeFactors = {2} := by
    apply Nat.primeFactors_prime_pow <;> norm_num
  have h3 : (3^3 : ℕ).primeFactors = {3} := by
    apply Nat.primeFactors_prime_pow <;> norm_num
  have h5 : (5^2 : ℕ).primeFactors = {5} := by
    apply Nat.primeFactors_prime_pow <;> norm_num
  have h7 : (7^2 : ℕ).primeFactors = {7} := by
    apply Nat.primeFactors_prime_pow <;> norm_num
  have h11 : (11^2 : ℕ).primeFactors = {11} := by
    apply Nat.primeFactors_prime_pow <;> norm_num
  have hfactors : (128066400 : ℕ).primeFactors = {2,3,5,7,11} := by
    conv_lhs => rw [show (128066400 : ℕ) = 2^5*3^3*5^2*7^2*11^2 by norm_num]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [h2,h3,h5,h7,h11]
    ext p
    simp
  have hpowerful : Nat.Powerful 128066400 := by
    change ∀ p ∈ (128066400 : ℕ).primeFactors, p ^ 2 ∣ 128066400
    rw [hfactors]
    norm_num
  have hprod : (∏ j ∈ Finset.range 4, (75 + j*23)) = 128066400 := by
    norm_num [Finset.prod_range_succ]
  refine ⟨by norm_num, hprod, ?_⟩
  rw [hprod]
  exact hpowerful

/-- A powerful number has no prime divisor to exponent exactly one. -/
theorem powerful_no_singleton {m p : ℕ} (hm : Nat.Powerful m) (hp : p.Prime) :
    m.factorization p ≠ 1 := by
  intro h
  have hnz : m ≠ 0 := by
    intro hz
    subst m
    simp at h
  have hpdiv : p ∣ m := (hp.dvd_iff_one_le_factorization hnz).mpr (by omega)
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdiv, hnz⟩
  have hp2 : p^2 ∣ m := hm p hmem
  have hv : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hnz).mp hp2
  omega

/-- Coprime prime-factor exponents obstruct all nontrivial powers, even with no singleton. -/
theorem ne_pow_of_coprime_factorizations {m p r l : ℕ}
    (hcop : (m.factorization p).Coprime (m.factorization r))
    (hl : 1 < l) (q : ℕ) : m ≠ q ^ l := by
  intro h
  have hp := congrArg (fun a : ℕ => a.factorization p) h
  have hr := congrArg (fun a : ℕ => a.factorization r) h
  have hdp : l ∣ m.factorization p := by
    refine ⟨q.factorization p, ?_⟩
    simpa [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] using hp
  have hdr : l ∣ m.factorization r := by
    refine ⟨q.factorization r, ?_⟩
    simpa [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] using hr
  have hd1 : l ∣ 1 := by
    simpa [Nat.coprime_iff_gcd_eq_one.mp hcop] using Nat.dvd_gcd hdp hdr
  have : l = 1 := Nat.dvd_one.mp hd1
  omega

/-- The powerful primitive example is nevertheless not any nontrivial power. -/
theorem primitive_powerful_example_not_pow (l : ℕ) (hl : 1 < l) (q : ℕ) :
    (∏ j ∈ Finset.range 4, (75 + j*23)) ≠ q^l := by
  have hf : (∏ j ∈ Finset.range 4, (75 + j*23)) = 128066400 := by
    norm_num [Finset.prod_range_succ]
  rw [hf]
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hv2 : (128066400 : ℕ).factorization 2 = 5 := by
    have hlo : 5 ≤ (128066400 : ℕ).factorization 2 :=
      (hp2.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
    have hhi : ¬ 6 ≤ (128066400 : ℕ).factorization 2 := by
      intro h
      have h' : (2:ℕ)^6 ∣ 128066400 := (hp2.pow_dvd_iff_le_factorization (by norm_num)).mpr h
      norm_num at h'
    omega
  have hv3 : (128066400 : ℕ).factorization 3 = 3 := by
    have hlo : 3 ≤ (128066400 : ℕ).factorization 3 :=
      (hp3.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
    have hhi : ¬ 4 ≤ (128066400 : ℕ).factorization 3 := by
      intro h
      have h' : (3:ℕ)^4 ∣ 128066400 := (hp3.pow_dvd_iff_le_factorization (by norm_num)).mpr h
      norm_num at h'
    omega
  apply ne_pow_of_coprime_factorizations (p := 2) (r := 3) ?_ hl q
  rw [hv2,hv3]
  norm_num

#print axioms ne_pow_of_factorization_eq_one
#print axioms finset_prod_ne_pow_of_unique_prime_exp
#print axioms finset_prod_ne_pow_of_unique_prime
#print axioms ap_prod_ne_pow_of_upper_half_prime
#print axioms ap_prod_ne_pow_of_large_singleton
#print axioms ap_prod_ne_pow_of_large_prime_term
#print axioms consecutive_initial_le_length
#print axioms odd_progression_initial_le_twice_length
#print axioms arbitrarily_long_nonpower_prefixes
#print axioms primitive_powerful_example
#print axioms powerful_no_singleton
#print axioms ne_pow_of_coprime_factorizations
#print axioms primitive_powerful_example_not_pow

end Erdos672Attack
