import FormalConjecturesUtil
import Submission.FactorialBound
import Submission.SharpFactorial
import Submission.EulerFour
import Submission.RankQuartic
import Submission.SupportObstruction
import Submission.SupportObstruction.Short

/-!
# Erdős Problem 672

*Reference:* [erdosproblems.com/672](https://www.erdosproblems.com/672)
-/

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/-- The negation in the question is exactly an ordinary product equation. -/
lemma not_Erdos672With_iff (k l : ℕ) :
    ¬ Erdos672With k l ↔
      ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ n.Coprime d ∧ apProduct n d k = q ^ l := by
  classical
  constructor
  · intro h
    unfold Erdos672With at h
    push Not at h
    obtain ⟨s, hcard, n, hn, d, hd, hnd, hap, q, hpow⟩ := h
    refine ⟨n, d, q, hn, hd, hnd, ?_⟩
    rwa [prod_eq_apProduct hd hap] at hpow
  · rintro ⟨n, d, q, hn, hd, hnd, hpow⟩ h
    exact h (apTerms n d k) (apTerms_card hd) n hn d hd hnd (apTerms_isAP hd) q
      ((apTerms_prod hd).trans hpow)

/-- To settle the stated existence question it suffices, and is necessary, to consider
prime exponents. -/
lemma prime_exponent_reduction :
    (∃ᵉ (k ≥ 4) (l > 1), ¬ Erdos672With k l) ↔
      ∃ k p : ℕ, 4 ≤ k ∧ p.Prime ∧ ¬ Erdos672With k p := by
  constructor
  · rintro ⟨k, hk, l, hl, h⟩
    obtain ⟨n, d, q, hn, hd, hnd, hpow⟩ := (not_Erdos672With_iff k l).mp h
    obtain ⟨p, Q, hp, hpl, hQ⟩ := exists_prime_power_of_power hl hpow
    exact ⟨k, p, hk, hp, (not_Erdos672With_iff k p).mpr ⟨n, d, Q, hn, hd, hnd, hQ⟩⟩
  · rintro ⟨k, p, hk, hp, h⟩
    exact ⟨k, hk, p, hp.one_lt, h⟩

/-- Euler's descent settles length four for every even exponent. -/
theorem Erdos672With_four_of_even {l : ℕ} (hl : Even l) : Erdos672With 4 l := by
  intro s hs n hn d hd hnd hap q
  rw [prod_eq_apProduct hd hap]
  exact apProduct_four_ne_even_power hn hd hl

/-- The length restriction is essential: `18 * 25 * 32 = 120^2`. -/
lemma boundary_example : ¬ Erdos672With 3 2 := by
  apply (not_Erdos672With_iff 3 2).mpr
  refine ⟨18, 7, 120, by norm_num, by norm_num, by decide, ?_⟩
  norm_num [apProduct, Finset.prod_range_succ]

/-- Any counterexample has prime exponent and a bounded power-free coefficient root. -/
lemma counterexample_necessary_conditions
    (h : ∃ᵉ (k ≥ 4) (l > 1), ¬ Erdos672With k l) :
    ∃ k p n d q b : ℕ, 4 ≤ k ∧ p.Prime ∧ 0 < n ∧ 0 < d ∧ n.Coprime d ∧
      apProduct n d k = q ^ p ∧ 0 < b ∧
      (∏ i ∈ Finset.range k, powerFreePart p (n + i * d)) = b ^ p ∧
      b ∣ Nat.ceilRoot p (k - 1).factorial ∧
      ∀ i < k, ∀ r : ℕ, r.Prime → r ∣ powerFreePart p (n + i * d) → r < k := by
  obtain ⟨k, p, hk, hp, h⟩ := prime_exponent_reduction.mp h
  obtain ⟨n, d, q, hn, hd, hnd, hpow⟩ := (not_Erdos672With_iff k p).mp h
  obtain ⟨b, hb, hprod, hbound⟩ :=
    exists_prod_powerFreePart_eq_pow_dvd_ceilRoot_factorial hn (by omega) hp.pos hnd hpow
  refine ⟨k, p, n, d, q, b, hk, hp, hn, hd, hnd, hpow, hb, hprod, hbound, ?_⟩
  intro i hi r hr hri
  exact prime_dvd_powerFreePart_lt hn hp.pos hnd hi hpow hr hri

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
