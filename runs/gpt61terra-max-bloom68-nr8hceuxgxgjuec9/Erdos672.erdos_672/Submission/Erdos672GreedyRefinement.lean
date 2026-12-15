import Submission.Erdos672PrimeRows
import Submission.Erdos672KernelBounds
import Submission.Erdos672Attack
import Mathlib.Tactic

/-!
# Prime-length isolation and an exact obstruction to singleton strategies

These are partial results, not a proof of Erdős 672.  At prime length `p`, if
`p` does not divide the step, there is a term divisible by `p`.  If the
entire product is an `l`th power, this term is divisible by `p^l`: the prime
is isolated because the index interval has length exactly `p`.

For even exponent `2*r` the previously kernel-checked all-length square
height bound then gives `(p-1)*d > 2*(p^r-1)`.  No outside prime-divisor
hypothesis is used.  The final example records that an isolated prime of
valuation not divisible by 2 does not exist in general.
-/

open scoped BigOperators

namespace Erdos672GreedyRefinement

/-- At prime length, the length-prime is necessarily present, and in a
power product its valuation in that term is at least the exponent. -/
theorem prime_length_forces_prime_power {p n d l q : ℕ}
    (hp : p.Prime) (hn : 0 < n) (hcop : n.Coprime d)
    (hpnd : ¬ p ∣ d)
    (hprod : (∏ i ∈ Finset.range p, (n + i*d)) = q^l) :
    ∃ j < p, p^l ∣ n+j*d := by
  let : Fact p.Prime := ⟨hp⟩
  have hstep : d.Coprime p := ((hp.coprime_iff_not_dvd).mpr hpnd).symm
  obtain ⟨j, hj, hjp⟩ :=
    Erdos672PrimeRows.exists_term_divisible_of_coprime_step (n := n) hp.pos hstep
  have hnz : n+j*d ≠ 0 := by omega
  have hvpos : 0 < padicValNat p (n+j*d) :=
    one_le_padicValNat_of_dvd hnz hjp
  have hvdiv : l ∣ padicValNat p (n+j*d) :=
    Erdos672PrimeRows.large_prime_exponent_dvd_of_power hn hp.pos hcop hp le_rfl hprod hj
  have hv : l ≤ padicValNat p (n+j*d) := Nat.le_of_dvd hvpos hvdiv
  exact ⟨j, hj, (padicValNat_dvd_iff_le hnz).mpr hv⟩

/-- When the exponent is positive the prime-power term above is unique. -/
theorem prime_length_unique_prime_power {p n d l q : ℕ}
    (hp : p.Prime) (hn : 0 < n) (hcop : n.Coprime d)
    (hpnd : ¬ p ∣ d) (hl : 0 < l)
    (hprod : (∏ i ∈ Finset.range p, (n+i*d)) = q^l) :
    ∃! j, j < p ∧ p^l ∣ n+j*d := by
  obtain ⟨j, hj, hjdiv⟩ := prime_length_forces_prime_power hp hn hcop hpnd hprod
  have hnotboth : ∀ a b : ℕ, a < b → b < p →
      p ∣ n+a*d → p ∣ n+b*d → False := by
    intro a b hab hbp ha hb
    have hdiff : p ∣ (b-a)*d := by
      have h := Nat.dvd_sub hb ha
      simpa only [Nat.add_sub_add_left, Nat.sub_mul] using h
    have hdist : p ∣ b-a := (hp.dvd_mul.mp hdiff).resolve_right hpnd
    have hle : p ≤ b-a := Nat.le_of_dvd (by omega) hdist
    omega
  refine ⟨j, ⟨hj, hjdiv⟩, ?_⟩
  intro t ht
  have hpdj : p ∣ n+j*d := (dvd_pow_self p (by omega : l ≠ 0)).trans hjdiv
  have hpdt : p ∣ n+t*d := (dvd_pow_self p (by omega : l ≠ 0)).trans ht.2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnotboth t j hlt hj hpdt hpdj
  · exact hnotboth j t hgt ht.1 hpdj hpdt


/-- In particular, the last term is at least `p^l`. -/
theorem prime_length_last_term_bound {p n d l q : ℕ}
    (hp : p.Prime) (hn : 0 < n) (hcop : n.Coprime d)
    (hpnd : ¬ p ∣ d)
    (hprod : (∏ i ∈ Finset.range p, (n + i*d)) = q^l) :
    p^l ≤ n+(p-1)*d := by
  obtain ⟨j, hj, hjdiv⟩ := prime_length_forces_prime_power hp hn hcop hpnd hprod
  have hpos : 0 < n+j*d := by omega
  have hle := Nat.le_of_dvd hpos hjdiv
  have hjle : j ≤ p-1 := by omega
  have hmult := Nat.mul_le_mul_right d hjle
  omega


/-- Elementary algebra behind the quantitative step bound. -/
theorem square_height_gap {x h n : ℕ} (hx : 1 ≤ x)
    (hlast : x^2 ≤ n+h) (hheight : 4*n < h^2) :
    2*(x-1) < h := by
  have hxsub : x-1+1 = x := by omega
  by_contra! hle
  have hsq : h^2 ≤ (2*(x-1))^2 := Nat.pow_le_pow_left hle 2
  nlinarith

/-- A prime-length even-power witness has a quantitative lower bound on its
step.  This uses the previously proved square-product height bound. -/
theorem prime_length_even_power_forces_large_step {p n d r q : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hpnd : ¬ p ∣ d)
    (hprod : (∏ i ∈ Finset.range p, (n + i*d)) = q^(2*r)) :
    2*(p^r-1) < (p-1)*d := by
  have hlast : p^(2*r) ≤ n+(p-1)*d :=
    prime_length_last_term_bound hp hn hcop hpnd hprod
  have hheight : 4*n < (p-1)^2*d^2 :=
    Erdos672KernelBounds.height_of_even_power hn hd hcop.gcd_eq_one hp5
      ⟨r, rfl⟩ hprod
  have hpow : p^(2*r) = (p^r)^2 := by rw [Nat.mul_comm, pow_mul]
  rw [hpow] at hlast
  have hx : 1 ≤ p^r := Nat.one_le_pow _ _ hp.pos
  have hmul : (p-1)^2*d^2 = ((p-1)*d)^2 := by ring
  rw [hmul] at hheight
  exact square_height_gap hx hlast hheight

/-- A usable nonpower criterion in the same range-product form. -/
theorem prime_length_no_even_power_of_small_step {p n d r : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hpnd : ¬ p ∣ d)
    (hsmall : (p-1)*d ≤ 2*(p^r-1)) (q : ℕ) :
    (∏ i ∈ Finset.range p, (n+i*d)) ≠ q^(2*r) := by
  intro hprod
  have h := prime_length_even_power_forces_large_step hp hp5 hn hd hcop hpnd hprod
  omega

/-- Without any extra assumption on divisibility of the step, the cases
`d = 1` and `d = 2` cannot produce an even power at any prime length
at least five. -/
theorem prime_length_no_even_power_step_le_two {p n d r : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hr : 0 < r) (hd2 : d ≤ 2) (q : ℕ) :
    (∏ i ∈ Finset.range p, (n+i*d)) ≠ q^(2*r) := by
  have hpnd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd (by omega)
  have hpow : p ≤ p^r := Nat.le_pow hr
  have hsub : p-1 ≤ p^r-1 := Nat.sub_le_sub_right hpow 1
  have hsmall : (p-1)*d ≤ 2*(p^r-1) := by
    calc
      (p-1)*d ≤ (p-1)*2 := Nat.mul_le_mul_left _ hd2
      _ = 2*(p-1) := by omega
      _ ≤ 2*(p^r-1) := Nat.mul_le_mul_left 2 hsub
  exact prime_length_no_even_power_of_small_step hp hp5 hn hd hcop hpnd hsmall q

/-- Kernel-checked arithmetic used in the `ell = k = 37` obstruction. -/
theorem split_37_key_comparison : (762 : ℕ)*149^36 < 157^37 := by
  norm_num

/-- Kernel-checked arithmetic used in the first `k = 106, ell = 53` step. -/
theorem split_53_key_comparison : (701064 : ℕ)*107^60 < 263^53 := by
  norm_num

/-- The numerical base of the all-prime lcm comparison. -/
theorem lcm_comparison_base : (16 : ℕ)^18 < 19^17 := by
  norm_num

/-- A prime is isolated in the four-term example when it divides exactly
one of its four terms. -/
def isolatedInExample (p : ℕ) : Prop :=
  ∃ i < 4, p ∣ 75+i*23 ∧ ∀ j < 4, p ∣ 75+j*23 → j = i

/-- The only isolated primes in the primitive progression `75,98,121,144`
are 5, 7 and 11.  This theorem proves the forward direction. -/
theorem isolated_prime_in_example {p : ℕ} (hp : p.Prime)
    (hisol : isolatedInExample p) : p = 5 ∨ p = 7 ∨ p = 11 := by
  obtain ⟨i, hi, hdiv, hunique⟩ := hisol
  have hpF : p ∣ 128066400 := by
    interval_cases i <;> exact dvd_trans hdiv (by norm_num)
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
    ext a
    simp
  have hm : p ∈ (128066400 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpF, by norm_num⟩
  rw [hfactors] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hp2 | hp3 | hp5 | hp7 | hp11
  · subst p
    have h1 : 1 = i := hunique 1 (by norm_num) (by norm_num)
    have h3' : 3 = i := hunique 3 (by norm_num) (by norm_num)
    omega
  · subst p
    have h0 : 0 = i := hunique 0 (by norm_num) (by norm_num)
    have h3' : 3 = i := hunique 3 (by norm_num) (by norm_num)
    omega
  · exact Or.inl hp5
  · exact Or.inr (Or.inl hp7)
  · exact Or.inr (Or.inr hp11)

/-- The three remaining candidates really are isolated. -/
theorem example_five_isolated : isolatedInExample 5 := by
  refine ⟨0, by norm_num, by norm_num, ?_⟩
  intro j hj hdiv
  interval_cases j <;> norm_num at *

theorem example_seven_isolated : isolatedInExample 7 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  intro j hj hdiv
  interval_cases j <;> norm_num at *

theorem example_eleven_isolated : isolatedInExample 11 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  intro j hj hdiv
  interval_cases j <;> norm_num at *

/-- Complete characterization of isolated prime divisors in the example. -/
theorem example_isolated_prime_iff {p : ℕ} (hp : p.Prime) :
    isolatedInExample p ↔ p = 5 ∨ p = 7 ∨ p = 11 := by
  constructor
  · exact isolated_prime_in_example hp
  · rintro (h5 | h7 | h11)
    · simpa [h5] using example_five_isolated
    · simpa [h7] using example_seven_isolated
    · simpa [h11] using example_eleven_isolated

/-- A useful exact-exponent criterion for the concrete arithmetic check. -/
theorem factorization_eq_two_of_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (h2 : p^2 ∣ m) (h3 : ¬ p^3 ∣ m) : m.factorization p = 2 := by
  have hlo : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm).mp h2
  have hhi : ¬ 3 ≤ m.factorization p := by
    intro h
    exact h3 ((hp.pow_dvd_iff_le_factorization hm).mpr h)
  omega

/-- Every isolated prime has valuation exactly 2 in the whole product. -/
theorem example_isolated_prime_even {p : ℕ} (hp : p.Prime)
    (hisol : isolatedInExample p) :
    (128066400 : ℕ).factorization p = 2 := by
  rcases isolated_prime_in_example hp hisol with h5 | h7 | h11
  · subst p
    apply factorization_eq_two_of_dvd <;> norm_num
  · subst p
    apply factorization_eq_two_of_dvd <;> norm_num
  · subst p
    apply factorization_eq_two_of_dvd <;> norm_num

/-- Yet the product is not a square (indeed it is not any nontrivial power). -/
theorem example_not_square (q : ℕ) :
    (∏ j ∈ Finset.range 4, (75+j*23)) ≠ q^2 :=
  Erdos672Attack.primitive_powerful_example_not_pow 2 (by omega) q


#print axioms prime_length_forces_prime_power
#print axioms prime_length_unique_prime_power
#print axioms prime_length_last_term_bound
#print axioms prime_length_even_power_forces_large_step
#print axioms prime_length_no_even_power_of_small_step
#print axioms prime_length_no_even_power_step_le_two
#print axioms split_37_key_comparison
#print axioms split_53_key_comparison
#print axioms lcm_comparison_base
#print axioms isolated_prime_in_example
#print axioms example_isolated_prime_iff
#print axioms example_isolated_prime_even
#print axioms example_not_square

end Erdos672GreedyRefinement
