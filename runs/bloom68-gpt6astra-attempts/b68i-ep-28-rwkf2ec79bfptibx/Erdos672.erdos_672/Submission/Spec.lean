import FormalConjecturesUtil
import Submission.APTools
import Submission.SmoothDecomposition
import Submission.FullDecomposition
import Submission.EndpointSquare

/-!
# Erdős Problem 672

*Reference:* [erdosproblems.com/672](https://www.erdosproblems.com/672)
-/

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/-- The finite-set specification is equivalent to the ordinary indexed product statement. -/
theorem with_iff_range (k l : ℕ) :
    Erdos672With k l ↔
      ∀ n : ℕ, 0 < n → ∀ d : ℕ, 0 < d → n.gcd d = 1 →
        ∀ q : ℕ, (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l := by
  constructor
  · intro h n hn d hd hcop q
    let s := (Finset.range k).image (fun i : ℕ => n + i * d)
    have hap : Set.IsAPOfLengthWith (s : Set ℕ) (k : ℕ∞) n d :=
      Erdos672Tools.image_isAP k n d hd
    have hs : s.card = k := (Erdos672Tools.ap_iff_card_mem s k n d).mp hap |>.1
    have hne := h s hs n hn d hd hcop hap q
    rwa [Erdos672Tools.ap_prod_eq_range hd hap] at hne
  · intro h s _ n hn d hd hcop hap q
    rw [Erdos672Tools.ap_prod_eq_range hd hap]
    exact h n hn d hd hcop q

/-- A failure of the specification supplies an actual positive primitive numerical AP. -/
theorem not_with_iff_exists (k l : ℕ) :
    (¬ Erdos672With k l) ↔
      ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ n.gcd d = 1 ∧
        (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l := by
  classical
  constructor
  · intro h
    rw [with_iff_range] at h
    push Not at h
    obtain ⟨n, hn, d, hd, hcop, q, hpow⟩ := h
    exact ⟨n, d, q, hn, hd, hcop, hpow⟩
  · rintro ⟨n, d, q, hn, hd, hcop, hpow⟩ h
    exact (with_iff_range k l).mp h n hn d hd hcop q hpow

/-- Every hypothetical counterexample has the exact smooth/rough decomposition.
This is a necessary condition, not a nonexistence assertion. -/
theorem decomposition_of_not_with {k r : ℕ} (hr : 0 < r)
    (h : ¬ Erdos672With k r) :
    ∃ (n d q : ℕ) (A z : ℕ → ℕ) (J : Finset ℕ),
      0 < n ∧ 0 < d ∧ n.gcd d = 1 ∧
      (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r ∧
      Erdos672SmoothDecomposition.Decomposition n d k r A z J := by
  obtain ⟨n, d, q, hn, hd, hcop, hpow⟩ := (not_with_iff_exists k r).mp h
  obtain ⟨A, z, J, hdec⟩ :=
    Erdos672SmoothDecomposition.exists_smooth_decomposition hn hr hcop hpow
  exact ⟨n, d, q, A, z, J, hn, hd, hcop, hpow, hdec⟩

/-- The full coefficient system is an exact counterexample reformulation, retaining
all terms and their complete product. -/
theorem not_with_iff_full_decomposition {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    (¬ Erdos672With k r) ↔
      ∃ (n d q : ℕ) (a z C : ℕ → ℕ),
        0 < n ∧ 0 < d ∧ n.gcd d = 1 ∧
        Erdos672FullDecomposition.Decomposition n d k q r a z C := by
  constructor
  · intro h
    obtain ⟨n, d, q, hn, hd, hcop, hpow⟩ := (not_with_iff_exists k r).mp h
    obtain ⟨a, z, C, hdec⟩ :=
      Erdos672FullDecomposition.exists_full_decomposition hn hk hr hcop hpow
    exact ⟨n, d, q, a, z, C, hn, hd, hcop, hdec⟩
  · rintro ⟨n, d, q, a, z, C, hn, hd, hcop, hdec⟩
    exact (not_with_iff_exists k r).mpr ⟨n, d, q, hn, hd, hcop, hdec.product_eq⟩

/-- Excluding a divisor exponent excludes the original exponent. -/
theorem with_of_dvd_exponent {k l p : ℕ} (hpl : p ∣ l) (hp : Erdos672With k p) :
    Erdos672With k l := by
  obtain ⟨m, rfl⟩ := hpl
  intro s hs n hn d hd hcop hap q heq
  apply hp s hs n hn d hd hcop hap (q ^ m)
  rw [← pow_mul, Nat.mul_comm m p]
  exact heq

/-- Every counterexample at exponent greater than one has a prime-exponent counterexample. -/
theorem prime_exponent_of_not_with {k l : ℕ} (hl : 1 < l)
    (h : ¬ Erdos672With k l) :
    ∃ p : ℕ, p.Prime ∧ p ∣ l ∧ ¬ Erdos672With k p := by
  obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
  exact ⟨p, hp, hpl, fun hkp => h (with_of_dvd_exponent hpl hkp)⟩

/-- For each length, it suffices to exclude prime exponents. -/
theorem all_exponents_iff_primes (k : ℕ) :
    (∀ l : ℕ, 1 < l → Erdos672With k l) ↔
      ∀ p : ℕ, p.Prime → Erdos672With k p := by
  constructor
  · intro h p hp
    exact h p hp.two_le
  · intro h l hl
    obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
    exact with_of_dvd_exponent hpl (h p hp)

/-- Euler's four-term square-product obstruction, in the specification's notation. -/
theorem with_four_two : Erdos672With 4 2 := by
  intro s _ n hn d hd _ hap q
  exact Erdos672Tools.four_ap_finset_product_ne_square hn hd hap

/-- In particular, no four-term progression has a product of positive even exponent. -/
theorem with_four_even {l : ℕ} (hl : Even l) : Erdos672With 4 l := by
  exact with_of_dvd_exponent (even_iff_two_dvd.mp hl) with_four_two

/--
Can the product of an arithmetic progression of positive integers $n, n + d, ..., n + (k - 1)d$
of length $k ≥ 4$, with $(n, d) = 1$, be a perfect power?

Erdős believed not, i.e. that `Erdos672With k l` holds for all $k ≥ 4$ and $l > 1$.
-/
theorem erdos_672 :
    ∃ᵉ (k ≥ 4) (l > 1), ¬ Erdos672With k l := by
  sorry

end Erdos672

theorem Erdos672.erdos_672.disproof : ¬ (type_of% @Erdos672.erdos_672) := sorry
