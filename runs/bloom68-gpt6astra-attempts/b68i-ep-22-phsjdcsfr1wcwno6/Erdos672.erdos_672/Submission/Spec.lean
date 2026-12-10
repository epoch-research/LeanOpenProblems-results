import FormalConjecturesUtil
import Submission.Euler
import Submission.Reciprocal
import Submission.Factorial

/-!
# Erdős Problem 672

*Reference:* [erdosproblems.com/672](https://www.erdosproblems.com/672)
-/

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/-- The length-four case for every even exponent, by Euler's infinite descent. -/
theorem erdos672With_four_even {l : ℕ} (hl : 2 ∣ l) : Erdos672With 4 l := by
  intro s _ n hn d hd _ hap q
  have hs : s = (Finset.range 4).image (fun i : ℕ => n + i * d) := by
    apply Finset.coe_injective
    rw [hap.2]
    ext x
    simp [mul_comm]
  have hprod : (∏ i ∈ s, i) =
      n * (n + d) * (n + 2 * d) * (n + 3 * d) := by
    rw [hs, Finset.prod_image (fun i _ j _ hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij))]
    norm_num [Finset.prod_range_succ]
  obtain ⟨r, rfl⟩ := hl
  intro h
  have hp : q ^ (2 * r) = (q ^ r) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hprod, hp] at h
  exact EulerFour.product_four_ne_square n d (q ^ r) hn hd h

/-- Uniform necessary conditions on any hypothetical even-power counterexample.
These restrictions do not assert nonexistence for unrestricted starts and steps. -/
theorem even_power_restrictions {s : Finset ℕ} {n d k q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hk : 4 ≤ k) (hnd : n.gcd d = 1)
    (hap : Set.IsAPOfLengthWith s k n d) (hl : 2 ∣ l)
    (hpow : (∏ i ∈ s, i) = q ^ l) :
    (∃ p : ℕ, p.Prime ∧ p < k ∧ ¬ p ∣ d) ∧
      (13 ≤ k → ¬ 12 * Arithmetic.primorialBelow k ∣ n) := by
  rw [Arithmetic.product_of_isAP hd hap] at hpow
  exact ⟨Arithmetic.small_prime_missing_from_step_of_even_power hn hd hk hnd hl hpow,
    fun hk13 => Arithmetic.twelve_primorial_not_dvd_start_of_even_power hn hk13 hnd hl hpow⟩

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
