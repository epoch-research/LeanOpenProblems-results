import Submission.Partial
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Odd prime-factor complexity of a totient

For a positive integer `n`, the number of distinct non-Fermat odd primes
in `n` is at most the number of odd prime factors of `phi(n)`, counted with
multiplicity. This is the finite arithmetic bridge used in the independent
spectral argument. This file does not formalize that spectral argument or
prove finiteness of collisions.
-/

namespace Erdos1003.Spectral

open scoped Nat ArithmeticFunction.Omega
open Finset

/-- Number of odd prime factors, with multiplicity. -/
def oddOmega (n : ℕ) : ℕ := Ω (ordCompl[2] n)

@[simp] theorem oddOmega_one : oddOmega 1 = 0 := by
  simp [oddOmega]

/-- On positive inputs, zero odd prime-factor complexity is exactly a power of two. -/
theorem oddOmega_eq_zero_iff_power_two {n : ℕ} (hn : n ≠ 0) :
    oddOmega n = 0 ↔ ∃ k : ℕ, n = 2^k := by
  constructor
  · intro hz
    have hcp : 0 < ordCompl[2] n := Nat.ordCompl_pos 2 hn
    have hc1 : ordCompl[2] n = 1 := by
      have hc := (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one).mp hz
      rcases hc with hc | hc
      · omega
      · exact hc
    refine ⟨n.factorization 2, ?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self n 2
    rw [hc1, mul_one] at h
    exact h.symm
  · rintro ⟨k, rfl⟩
    unfold oddOmega
    rw [Nat.ordCompl_self_pow Nat.prime_two]
    exact ArithmeticFunction.cardFactors_one

theorem oddOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddOmega (a*b) = oddOmega a + oddOmega b := by
  unfold oddOmega
  rw [Nat.ordCompl_mul]
  exact ArithmeticFunction.cardFactors_mul (Nat.ordCompl_pos 2 ha).ne'
    (Nat.ordCompl_pos 2 hb).ne'

theorem oddOmega_prod {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    oddOmega (∏ x ∈ s, f x) = ∑ x ∈ s, oddOmega (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, f x ≠ 0 := by
      intro x hx
      exact hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, oddOmega_mul hfa (Finset.prod_ne_zero_iff.mpr hfs),
      Finset.sum_insert ha, ih hfs]

theorem oddOmega_le_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) :
    oddOmega a ≤ oddOmega b := by
  obtain ⟨c, rfl⟩ := hab
  have hc : c ≠ 0 := (mul_ne_zero_iff.mp hb).2
  rw [oddOmega_mul ha hc]
  omega

/-- For a prime p, the predecessor has no odd prime factor precisely when p
is 2 or a Fermat prime. -/
theorem oddOmega_pred_eq_zero_iff {p : ℕ} (hp : Nat.Prime p) :
    oddOmega (p-1) = 0 ↔ p = 2 ∨ ∃ i : ℕ, p = Nat.fermatNumber i := by
  have hp2 : 2 ≤ p := hp.two_le
  constructor
  · intro hz
    have hpn : p-1 ≠ 0 := by omega
    have hcp : 0 < ordCompl[2] (p-1) := Nat.ordCompl_pos 2 hpn
    have hc1 : ordCompl[2] (p-1) = 1 := by
      have hc := (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one).mp hz
      rcases hc with hc | hc
      · omega
      · exact hc
    by_cases h2 : p = 2
    · exact Or.inl h2
    · right
      let e := (p-1).factorization 2
      have heq : (2:ℕ)^e = p-1 := by
        have he := Nat.ordProj_mul_ordCompl_eq_self (p-1) 2
        rw [hc1, mul_one] at he
        exact he
      have he0 : e ≠ 0 := by
        intro h
        rw [h, pow_zero] at heq
        apply h2
        omega
      have hpeq : p = 2^e+1 := by omega
      have hprime : Nat.Prime ((2:ℕ)^e+1) := by simpa [← hpeq] using hp
      obtain ⟨i, hi⟩ := Nat.pow_of_pow_add_prime (by norm_num : 1 < (2:ℕ)) he0 hprime
      refine ⟨i, ?_⟩
      simpa [Nat.fermatNumber, hi] using hpeq
  · rintro (rfl | ⟨i, rfl⟩)
    · simp [oddOmega]
    · have hsub : Nat.fermatNumber i - 1 = 2^(2^i) := by simp [Nat.fermatNumber]
      rw [hsub]
      unfold oddOmega
      rw [Nat.ordCompl_self_pow Nat.prime_two]
      exact ArithmeticFunction.cardFactors_one

theorem oddOmega_pred_pos_iff {p : ℕ} (hp : Nat.Prime p) :
    0 < oddOmega (p-1) ↔ p ≠ 2 ∧ ¬ ∃ i : ℕ, p = Nat.fermatNumber i := by
  rw [Nat.pos_iff_ne_zero]
  change ¬ (oddOmega (p-1) = 0) ↔ _
  rw [oddOmega_pred_eq_zero_iff hp]
  simp only [not_or]

/-- The primes counted by nu; the decidable predicate avoids an unbounded
search over Fermat indices. -/
def nonFermatSupport (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => 0 < oddOmega (p-1))

theorem mem_nonFermatSupport {n p : ℕ} :
    p ∈ nonFermatSupport n ↔
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ ¬ ∃ i : ℕ, p = Nat.fermatNumber i := by
  rw [nonFermatSupport, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hh⟩
    exact ⟨hp, (oddOmega_pred_pos_iff (Nat.mem_primeFactors.mp hp).1).mp hh⟩
  · rintro ⟨hp, hh⟩
    exact ⟨hp, (oddOmega_pred_pos_iff (Nat.mem_primeFactors.mp hp).1).mpr hh⟩

/-- The product of distinct prime predecessors divides the totient. -/
theorem prod_prime_pred_dvd_totient (n : ℕ) :
    (∏ p ∈ n.primeFactors, (p-1)) ∣ Nat.totient n := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_left _ _

/-- The finite support bound needed for the odd-part complexity corollary. -/
theorem nonFermat_count_le_oddOmega_totient {n : ℕ} (hn : 0 < n) :
    (nonFermatSupport n).card ≤ oddOmega (Nat.totient n) := by
  have hpms : ∀ p ∈ n.primeFactors, p-1 ≠ 0 := by
    intro p hp
    have hh := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  have hproduct : (∏ p ∈ n.primeFactors, (p-1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hpms
  have hcount : (nonFermatSupport n).card ≤
      ∑ p ∈ n.primeFactors, oddOmega (p-1) := by
    rw [nonFermatSupport, Finset.card_filter]
    apply Finset.sum_le_sum
    intro p hp
    split_ifs <;> omega
  rw [← oddOmega_prod n.primeFactors (fun p => p-1) hpms] at hcount
  exact hcount.trans (oddOmega_le_of_dvd hproduct (Nat.totient_pos.mpr hn).ne'
    (prod_prime_pred_dvd_totient n))

/-- In a collision, the total non-Fermat support on both sides is at most
    twice the odd prime-factor multiplicity of the common totient. -/
theorem collision_nonFermat_count_le {n : ℕ}
    (hφ : Nat.totient n = Nat.totient (n+1)) :
    (nonFermatSupport (n*(n+1))).card ≤ 2 * oddOmega (Nat.totient n) := by
  have hn : 0 < n := by
    by_contra! hh
    have hz : n = 0 := by omega
    subst n
    norm_num at hφ
  have hcop : n.Coprime (n+1) := by simp
  have hunion : nonFermatSupport (n*(n+1)) =
      nonFermatSupport n ∪ nonFermatSupport (n+1) := by
    simp only [nonFermatSupport, hcop.primeFactors_mul, Finset.filter_union]
  have hleft := nonFermat_count_le_oddOmega_totient hn
  have hright := nonFermat_count_le_oddOmega_totient (show 0 < n+1 by omega)
  rw [← hφ] at hright
  calc
    (nonFermatSupport (n*(n+1))).card ≤
        (nonFermatSupport n).card + (nonFermatSupport (n+1)).card := by
          rw [hunion]
          exact Finset.card_union_le _ _
    _ ≤ oddOmega (Nat.totient n) + oddOmega (Nat.totient n) := Nat.add_le_add hleft hright
    _ = 2 * oddOmega (Nat.totient n) := by omega


end Erdos1003.Spectral
