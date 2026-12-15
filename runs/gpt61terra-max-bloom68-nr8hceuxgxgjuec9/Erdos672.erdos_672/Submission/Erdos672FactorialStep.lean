import Submission.ConcordantDescent
import Submission.ExploreAP
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Primorial

/-!
# An arbitrary-length even-exponent family for Erdős 672

If the common difference is divisible by `(k-1)!`, a primitive progression of
length `k` has pairwise coprime terms.  A square product of pairwise coprime
natural numbers has square factors; the first four factors would then be four
squares in nonconstant arithmetic progression, contrary to Fermat's theorem.

We also prove the stronger result assuming only that the primorial of `k-1`
(the product of the primes less than `k`) divides the common difference.
The module includes versions in the actual finset/set AP specification. This
is only a partial result: it treats even exponents for restricted families of
differences, not the unrestricted Erdős 672 conjecture or odd exponents.
-/

open scoped BigOperators Nat

namespace Erdos672FactorialStep

/-- A primitive progression is pairwise coprime if its terms are coprime to
the possible positive index differences. -/
theorem ap_pairwise_coprime_of_coprime_differences {k n d : ℕ}
    (hcop : n.Coprime d)
    (hstep : ∀ a t, 0 < t → t < k → (n+a*d).Coprime t) :
    (Finset.range k : Set ℕ).Pairwise (fun i j => (n+i*d).Coprime (n+j*d)) := by
  have ascending : ∀ a b : ℕ, a < b → b < k → (n+a*d).Coprime (n+b*d) := by
    intro a b hab hbk
    have had : (n+a*d).Coprime d := (Nat.coprime_add_mul_right_left n d a).mpr hcop
    have hadiff : (n+a*d).Coprime (b-a) := hstep a (b-a) (by omega) (by omega)
    have hamul : (n+a*d).Coprime ((b-a)*d) := hadiff.mul_right had
    have heq : n+b*d = (n+a*d)+(b-a)*d := by
      calc
        n+b*d = n+(a+(b-a))*d := by rw [Nat.add_sub_of_le (Nat.le_of_lt hab)]
        _ = (n+a*d)+(b-a)*d := by ring
    rw [heq, Nat.coprime_self_add_right]
    exact hamul
  intro i hi j hj hne
  have hi' : i < k := Finset.mem_range.mp hi
  have hj' : j < k := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ascending i j hij hj'
  · exact (ascending j i hji hi').symm

/-- It suffices that all possible positive index differences divide `d`.
No positivity assumption on `n` or `d` is needed for this lemma. -/
theorem ap_pairwise_coprime_of_dvd_differences {k n d : ℕ}
    (hcop : n.Coprime d) (hstep : ∀ t, 0 < t → t < k → t ∣ d) :
    (Finset.range k : Set ℕ).Pairwise (fun i j => (n + i*d).Coprime (n + j*d)) := by
  apply ap_pairwise_coprime_of_coprime_differences hcop
  intro a t ht htk
  have had : (n+a*d).Coprime d := (Nat.coprime_add_mul_right_left n d a).mpr hcop
  exact had.of_dvd_right (hstep t ht htk)

/-- It is enough for each prime below the length, rather than every index
difference, to divide the common difference. -/
theorem ap_pairwise_coprime_of_primes_dvd {k n d : ℕ}
    (hcop : n.Coprime d) (hprime : ∀ p, p.Prime → p < k → p ∣ d) :
    (Finset.range k : Set ℕ).Pairwise (fun i j => (n+i*d).Coprime (n+j*d)) := by
  apply ap_pairwise_coprime_of_coprime_differences hcop
  intro a t ht htk
  have had : (n+a*d).Coprime d := (Nat.coprime_add_mul_right_left n d a).mpr hcop
  apply Nat.coprime_of_dvd
  intro p hp hpa hpt
  have hpk : p < k := lt_of_le_of_lt (Nat.le_of_dvd ht hpt) htk
  have hpd : p ∣ d := hprime p hp hpk
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes had hpa hpd)

/-- The primorial of `m` divides `m!`, so the primorial step hypothesis below
is implied by the requested factorial step hypothesis. -/
theorem primorial_dvd_factorial (m : ℕ) : primorial m ∣ (m)! := by
  unfold primorial
  apply Finset.prod_primes_dvd ((m)!)
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨hp_le, hp_prime⟩ := Finset.mem_filter.mp hp
    exact Nat.dvd_factorial hp_prime.pos (by simpa using hp_le)

/-- A primitive AP is pairwise coprime when the primorial of `k-1` divides its
common difference. -/
theorem ap_pairwise_coprime_of_primorial_dvd {k n d : ℕ}
    (hcop : n.gcd d = 1) (hprim : primorial (k-1) ∣ d) :
    (Finset.range k : Set ℕ).Pairwise (fun i j => (n+i*d).Coprime (n+j*d)) := by
  apply ap_pairwise_coprime_of_primes_dvd (Nat.coprime_iff_gcd_eq_one.mpr hcop)
  intro p hp hpk
  have hp_le : p ≤ k-1 := by omega
  exact ((hp.dvd_primorial_iff).2 hp_le).trans hprim

/-- The factorial hypothesis implies pairwise coprimality of all AP terms. -/
theorem ap_pairwise_coprime_of_factorial_dvd {k n d : ℕ}
    (hcop : n.gcd d = 1) (hfac : (k-1)! ∣ d) :
    (Finset.range k : Set ℕ).Pairwise (fun i j => (n + i*d).Coprime (n + j*d)) := by
  apply ap_pairwise_coprime_of_dvd_differences (Nat.coprime_iff_gcd_eq_one.mpr hcop)
  intro t ht htk
  exact (Nat.dvd_factorial ht (by omega)).trans hfac

/-- Every factor of a square product of pairwise coprime natural numbers is a
square.  This also handles zero factors and does not assume the product is
positive. -/
theorem square_factors_of_pairwise_coprime {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ)
    (hpair : (s : Set α).Pairwise (fun i j => (f i).Coprime (f j)))
    {q : ℕ} (hprod : (∏ i ∈ s, f i) = q^2) :
    ∀ i ∈ s, ∃ r : ℕ, f i = r^2 := by
  intro i hi
  have hrest : (f i).Coprime (∏ j ∈ s.erase i, f j) := by
    apply Nat.Coprime.prod_right
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    exact hpair hi hjs hji.symm
  have hp : f i * (∏ j ∈ s.erase i, f j) = q^2 :=
    (Finset.mul_prod_erase s f hi).trans hprod
  obtain ⟨r, _, hr, _⟩ := ConcordantDescent.coprime_factors_of_square hrest hp
  exact ⟨r, hr⟩

/-- A positive-difference AP of length at least four with pairwise coprime
terms cannot have a square product. -/
theorem ap_prod_ne_square_of_pairwise_coprime {k n d : ℕ}
    (hk : 4 ≤ k) (hd : 0 < d)
    (hpair : (Finset.range k : Set ℕ).Pairwise
      (fun i j => (n + i*d).Coprime (n + j*d))) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n + i*d)) ≠ q^2 := by
  intro hprod
  have hsquare := square_factors_of_pairwise_coprime (Finset.range k)
    (fun i => n+i*d) hpair hprod
  obtain ⟨a, ha⟩ := hsquare 0 (Finset.mem_range.mpr (by omega))
  obtain ⟨b, hb⟩ := hsquare 1 (Finset.mem_range.mpr (by omega))
  obtain ⟨c, hc⟩ := hsquare 2 (Finset.mem_range.mpr (by omega))
  obtain ⟨e, he⟩ := hsquare 3 (Finset.mem_range.mpr (by omega))
  have h1 : a^2+c^2 = 2*b^2 := by
    rw [← ha, ← hb, ← hc]
    ring
  have h2 : b^2+e^2 = 2*c^2 := by
    rw [← hb, ← hc, ← he]
    ring
  have heq : a^2 = b^2 := ConcordantDescent.fermat_four_squares a b c e h1 h2
  have hne : a^2 ≠ b^2 := by
    rw [← ha, ← hb]
    simp only [zero_mul, one_mul, add_zero]
    omega
  exact hne heq

/-- Arbitrary length and all even exponents, under the weaker condition that
all possible positive index differences divide `d`. -/
theorem ap_prod_ne_even_pow_of_dvd_differences {k n d l : ℕ}
    (hk : 4 ≤ k) (hd : 0 < d) (hcop : n.Coprime d)
    (hstep : ∀ t, 0 < t → t < k → t ∣ d) (hl : 2 ∣ l) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n + i*d)) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    ap_prod_ne_square_of_pairwise_coprime hk hd
      (ap_pairwise_coprime_of_dvd_differences hcop hstep) (q^r)

/-- **Primorial-step family.** It suffices for the common difference to be
a multiple of the product of the primes less than `k`; no powers of those primes
are needed. -/
theorem ap_prod_ne_even_pow_of_primorial_dvd {k n d l : ℕ}
    (hk : 4 ≤ k) (hd : 0 < d) (hcop : n.gcd d = 1)
    (hprim : primorial (k-1) ∣ d) (hl : 2 ∣ l) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    ap_prod_ne_square_of_pairwise_coprime hk hd
      (ap_pairwise_coprime_of_primorial_dvd hcop hprim) (q^r)

/-- **Factorial-step family.** For every `k ≥ 4`, a primitive progression
with positive difference divisible by `(k-1)!` has no even-power product.
This is slightly stronger than the requested positive-`n`, positive-`l`
statement: neither of those positivity assumptions is needed. -/
theorem ap_prod_ne_even_pow_of_factorial_dvd {k n d l : ℕ}
    (hk : 4 ≤ k) (hd : 0 < d) (hcop : n.gcd d = 1)
    (hfac : (k-1)! ∣ d) (hl : 2 ∣ l) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n + i*d)) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    ap_prod_ne_square_of_pairwise_coprime hk hd
      (ap_pairwise_coprime_of_factorial_dvd hcop hfac) (q^r)

/-- For every length at least four this yields explicit, nonempty families:
take first term `1` and any positive multiple of `(k-1)!` as difference. -/
theorem explicit_factorial_step_family (k l t q : ℕ) (hk : 4 ≤ k) (hl : 2 ∣ l) :
    (∏ i ∈ Finset.range k, (1 + i*((k-1)!*(t+1)))) ≠ q^l := by
  apply ap_prod_ne_even_pow_of_factorial_dvd hk (by positivity) (by simp) ?_ hl q
  exact ⟨t+1, rfl⟩

/-- At length six the primorial condition covers difference `30`, while
`5! = 120` does not divide `30`.  The two conditions are genuinely different. -/
theorem primorial_strictly_weaker_at_six :
    primorial 5 ∣ 30 ∧ ¬ (5)! ∣ 30 := by
  decide

/-- A concrete six-term instance covered by the primorial theorem. -/
theorem six_terms_step_thirty (l q : ℕ) (hl : 2 ∣ l) :
    (∏ i ∈ Finset.range 6, (1+i*30)) ≠ q^l := by
  exact ap_prod_ne_even_pow_of_primorial_dvd (by decide) (by decide) (by decide)
    (by decide) hl q

/-- The primorial result in the original `Erdos672With` finset/set-AP format,
with the additional primorial-divisibility restriction on `d`. -/
theorem erdos672_spec_even_primorial_step {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ∣ l) :
    ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
      primorial (k-1) ∣ d → Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q^l := by
  intro s _ n _ d hd hcop hprim hap q
  have heq : s = ExploreAP.ap k n d := ((ExploreAP.ap_spec_iff s k n d).mp hap).2
  rw [heq, ExploreAP.ap_prod k n d hd]
  exact ap_prod_ne_even_pow_of_primorial_dvd hk hd hcop hprim hl q

/-- The same result in the original `Erdos672With` finset/set-AP format, with
only the additional factorial-divisibility restriction on `d`. -/
theorem erdos672_spec_even_factorial_step {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ∣ l) :
    ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
      (k-1)! ∣ d → Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q^l := by
  intro s _ n _ d hd hcop hfac hap q
  have heq : s = ExploreAP.ap k n d := ((ExploreAP.ap_spec_iff s k n d).mp hap).2
  rw [heq, ExploreAP.ap_prod k n d hd]
  exact ap_prod_ne_even_pow_of_factorial_dvd hk hd hcop hfac hl q

/-- Combining the new arbitrary-length family with the verified length-four
result removes the step restriction entirely when `k = 4`. -/
theorem ap_prod_ne_even_pow_of_four_or_primorial {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1)
    (hstep : k = 4 ∨ primorial (k-1) ∣ d) (hl : 2 ∣ l) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^l := by
  rcases hstep with hfour | hprim
  · subst k
    exact (ExploreAP.erdos_formula_iff 4 l).mp
      (ConcordantDescent.erdos672_four_even l hl) n hn d hd hcop q
  · exact ap_prod_ne_even_pow_of_primorial_dvd hk hd hcop hprim hl q

/-- The preceding union of cases, stated directly in the original finset/set
AP specification. -/
theorem erdos672_spec_even_four_or_primorial {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ∣ l) :
    ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
      (k = 4 ∨ primorial (k-1) ∣ d) →
      Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q^l := by
  intro s hs n hn d hd hcop hstep hap q
  rcases hstep with hfour | hprim
  · cases hfour
    exact ConcordantDescent.erdos672_four_even l hl s hs n hn d hd hcop hap q
  · exact erdos672_spec_even_primorial_step hk hl s hs n hn d hd hcop hprim hap q

#print axioms ap_pairwise_coprime_of_coprime_differences
#print axioms ap_pairwise_coprime_of_dvd_differences
#print axioms ap_pairwise_coprime_of_primes_dvd
#print axioms primorial_dvd_factorial
#print axioms ap_pairwise_coprime_of_primorial_dvd
#print axioms ap_pairwise_coprime_of_factorial_dvd
#print axioms square_factors_of_pairwise_coprime
#print axioms ap_prod_ne_square_of_pairwise_coprime
#print axioms ap_prod_ne_even_pow_of_dvd_differences
#print axioms ap_prod_ne_even_pow_of_primorial_dvd
#print axioms ap_prod_ne_even_pow_of_factorial_dvd
#print axioms explicit_factorial_step_family
#print axioms primorial_strictly_weaker_at_six
#print axioms six_terms_step_thirty
#print axioms erdos672_spec_even_primorial_step
#print axioms erdos672_spec_even_factorial_step
#print axioms ap_prod_ne_even_pow_of_four_or_primorial
#print axioms erdos672_spec_even_four_or_primorial

end Erdos672FactorialStep
