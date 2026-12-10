import FormalConjecturesUtil
import Submission.Euler

/-!
# Arithmetic reductions for primitive AP products

Large primes occur in at most one progression term. A perfect-power product
therefore gives power-free coefficients supported on primes below the length.
The final theorem combines this reduction with Euler's four-term obstruction.
-/

namespace Erdos672.Arithmetic

open Finset

def apProduct (n d k : ℕ) : ℕ :=
  ∏ i ∈ range k, (n + i * d)

/-- The set-based progression has exactly the ordinary range product. -/
theorem product_of_isAP {s : Finset ℕ} {n d k : ℕ} (hd : 0 < d)
    (hap : Set.IsAPOfLengthWith s k n d) :
    (∏ i ∈ s, i) = apProduct n d k := by
  have hs : s = (range k).image (fun i : ℕ => n + i * d) := by
    apply Finset.coe_injective
    rw [hap.2]
    ext x
    simp [mul_comm]
  rw [hs, prod_image (fun i _ j _ hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij))]
  rfl

/-- Reduction of a composite perfect-power exponent to a prime exponent. -/
theorem prime_exponent_reduction {N q l : ℕ} (hl : 1 < l) (h : N = q ^ l) :
    ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ l = p * r ∧ N = (q ^ r) ^ p := by
  obtain ⟨p, hp, r, hr⟩ := Nat.exists_prime_and_dvd (ne_of_gt hl)
  have hrpos : 0 < r := by
    by_contra hn
    have hz : r = 0 := by omega
    simp [hz] at hr
    omega
  refine ⟨p, r, hp, hrpos, hr, ?_⟩
  rw [h, hr, mul_comm p r, pow_mul]

/-- Every term remains coprime to the common difference. -/
theorem term_coprime_step {n d : ℕ} (h : n.Coprime d) (i : ℕ) :
    (n + i * d).Coprime d :=
  (Nat.coprime_add_mul_right_left n d i).2 h

/-- Shared prime factors are restricted by the gap between the indices. -/
theorem gcd_terms_dvd_gap {n d i j : ℕ} (h : n.Coprime d) (hij : i ≤ j) :
    Nat.gcd (n + i * d) (n + j * d) ∣ j - i := by
  have hd : n + j * d = (n + i * d) + (j - i) * d := by
    calc
      n + j * d = n + (i + (j - i)) * d := by rw [Nat.add_sub_of_le hij]
      _ = (n + i * d) + (j - i) * d := by ring
  have hcp : (Nat.gcd (n + i * d) (n + j * d)).Coprime d :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) (term_coprime_step h i)
  apply hcp.dvd_of_dvd_mul_right
  apply (Nat.dvd_add_right (Nat.gcd_dvd_left (n + i * d) (n + j * d))).1
  rw [← hd]
  exact Nat.gcd_dvd_right _ _

/-- A prime at least the length can divide at most one term. -/
theorem large_prime_unique {n d k p i j : ℕ} (h : n.Coprime d)
    (hkp : k ≤ p) (hi : i < k) (hj : j < k)
    (hpi : p ∣ n + i * d) (hpj : p ∣ n + j * d) : i = j := by
  rcases le_total i j with hij | hji
  · have hdvd := (Nat.dvd_gcd hpi hpj).trans (gcd_terms_dvd_gap h hij)
    have hlt : j - i < p := by omega
    have hz := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hdvd := (Nat.dvd_gcd hpj hpi).trans (gcd_terms_dvd_gap h hji)
    have hlt : i - j < p := by omega
    have hz := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

/-- In a perfect-power AP product, each large-prime valuation of each term is
individually divisible by the exponent.  The conclusion alone is not a contradiction. -/
theorem large_prime_valuation {n d k p i q l : ℕ} (hn : 0 < n)
    (h : n.Coprime d) (hkp : k ≤ p) (hi : i < k)
    (hprod : apProduct n d k = q ^ l) : l ∣ (n + i * d).factorization p := by
  by_cases hpi : p ∣ n + i * d
  · have hfac : (apProduct n d k).factorization p =
        ∑ j ∈ range k, (n + j * d).factorization p := by
      unfold apProduct
      rw [Nat.factorization_prod (fun j _ => by omega)]
      simp
    have hs : (∑ j ∈ range k, (n + j * d).factorization p) =
        (n + i * d).factorization p := by
      apply sum_eq_single i
      · intro j hj hji
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpj
        exact hji (large_prime_unique h hkp (mem_range.1 hj) hi hpj hpi)
      · intro hnot
        exact False.elim (hnot (mem_range.2 hi))
    have heq : (n + i * d).factorization p = l * q.factorization p := by
      rw [← hs, ← hfac, hprod]
      simp
    rw [heq]
    exact dvd_mul_right _ _
  · rw [Nat.factorization_eq_zero_of_not_dvd hpi]
    exact dvd_zero _

/-- The part left after reducing all prime exponents modulo `l`. -/
noncomputable def powerKernel (N l : ℕ) : ℕ :=
  (Finsupp.mapRange (fun e : ℕ => e % l) (Nat.zero_mod l) N.factorization).prod
    (fun p e => p ^ e)

/-- The extracted power root. -/
noncomputable def powerRoot (N l : ℕ) : ℕ :=
  N.factorization.prod (fun p e => p ^ (e / l))

theorem powerKernel_factorization (N l p : ℕ) :
    (powerKernel N l).factorization p = N.factorization p % l := by
  have hle : Finsupp.mapRange (fun e : ℕ => e % l) (Nat.zero_mod l) N.factorization ≤
      N.factorization := by
    intro p
    simp only [Finsupp.mapRange_apply]
    exact Nat.mod_le _ _
  have hh := Nat.factorization_prod_pow_eq_self_of_le_factorization hle
  simpa [powerKernel] using congrArg (fun f : ℕ →₀ ℕ => f p) hh

theorem powerKernel_pos (N l : ℕ) : 0 < powerKernel N l := by
  unfold powerKernel
  rw [Finsupp.prod_mapRange_index (fun p => pow_zero p), Finsupp.prod]
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem powerRoot_pos (N l : ℕ) : 0 < powerRoot N l := by
  unfold powerRoot
  rw [Finsupp.prod]
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem powerKernel_mul_powerRoot {N : ℕ} (hN : N ≠ 0) (l : ℕ) :
    N = powerKernel N l * powerRoot N l ^ l := by
  calc
    N = N.factorization.prod (fun p e => p ^ e) :=
      (Nat.prod_factorization_pow_eq_self hN).symm
    _ = powerKernel N l * powerRoot N l ^ l := by
      unfold powerKernel powerRoot
      rw [Finsupp.prod_mapRange_index (fun p => pow_zero p)]
      simp only [Finsupp.prod]
      rw [← prod_pow, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add]
      congr 1
      simpa only [mul_comm] using (Nat.mod_add_div (N.factorization p) l).symm

/-- Exact reduction to power-free coefficients supported on primes below k.
This theorem is a necessary condition, not a nonexistence proof. -/
theorem small_prime_coefficients {n d k q l : ℕ} (hn : 0 < n) (hl : 0 < l)
    (h : n.Coprime d) (hprod : apProduct n d k = q ^ l) :
    ∀ i < k, ∃ a u : ℕ, 0 < a ∧ 0 < u ∧ n + i * d = a * u ^ l ∧
      (∀ p : ℕ, p.Prime → p ∣ a → p < k) ∧
      (∀ p : ℕ, a.factorization p < l) := by
  intro i hi
  refine ⟨powerKernel (n + i * d) l, powerRoot (n + i * d) l,
    powerKernel_pos _ _, powerRoot_pos _ _, powerKernel_mul_powerRoot (by omega) l,
    ?_, ?_⟩
  · intro p hp hpa
    by_contra hpk
    have hval := large_prime_valuation hn h (Nat.le_of_not_gt hpk) hi hprod
    have hz : (powerKernel (n + i * d) l).factorization p = 0 := by
      rw [powerKernel_factorization, Nat.mod_eq_zero_of_dvd hval]
    have hpos := hp.factorization_pos_of_dvd (ne_of_gt (powerKernel_pos _ _)) hpa
    omega
  · intro p
    rw [powerKernel_factorization]
    exact Nat.mod_lt _ hl

/-- If every small prime divides the step, all power-free coefficients vanish. -/
theorem term_power_of_small_primes_dvd_step {n d k q l : ℕ}
    (hn : 0 < n) (hl : 0 < l) (hnd : n.Coprime d)
    (hsmall : ∀ p : ℕ, p.Prime → p < k → p ∣ d)
    (hprod : apProduct n d k = q ^ l) :
    ∀ i < k, ∃ u : ℕ, 0 < u ∧ n + i * d = u ^ l := by
  intro i hi
  obtain ⟨a, u, ha, hu, hterm, hprimes, _⟩ :=
    small_prime_coefficients hn hl hnd hprod i hi
  have ha1 : a = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd hne
    have hpt : p ∣ n + i * d := hpa.trans ⟨u ^ l, hterm⟩
    have hpd : p ∣ d := hsmall p hp (hprimes p hp hpa)
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (term_coprime_step hnd i) hpt hpd)
  exact ⟨u, hu, by simpa only [ha1, one_mul] using hterm⟩

/-- Uniform square obstruction when the step contains every prime below the length. -/
theorem product_ne_square_of_small_primes_dvd_step {n d k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hk : 4 ≤ k) (hnd : n.Coprime d)
    (hsmall : ∀ p : ℕ, p.Prime → p < k → p ∣ d) (q : ℕ) :
    apProduct n d k ≠ q ^ 2 := by
  intro hprod
  have hterm := term_power_of_small_primes_dvd_step hn (by norm_num : 0 < 2)
    hnd hsmall hprod
  obtain ⟨a, _, ha⟩ := hterm 0 (by omega)
  obtain ⟨b, _, hb⟩ := hterm 1 (by omega)
  obtain ⟨c, _, hc⟩ := hterm 2 (by omega)
  obtain ⟨e, _, he⟩ := hterm 3 (by omega)
  simp only [zero_mul, add_zero] at ha
  simp only [one_mul] at hb
  apply EulerFour.product_four_ne_square n d (a * b * c * e) hn hd
  rw [he, hc, hb, ha]
  ring

/-- Every hypothetical even-power counterexample has a small prime not dividing its step. -/
theorem small_prime_missing_from_step_of_even_power {n d k q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hk : 4 ≤ k) (hnd : n.Coprime d)
    (hl : 2 ∣ l) (hprod : apProduct n d k = q ^ l) :
    ∃ p : ℕ, p.Prime ∧ p < k ∧ ¬ p ∣ d := by
  by_contra h
  push Not at h
  obtain ⟨r, rfl⟩ := hl
  apply product_ne_square_of_small_primes_dvd_step hn hd hk hnd h (q ^ r)
  rw [hprod, mul_comm 2 r, pow_mul]

end Erdos672.Arithmetic
