import FormalConjecturesUtil
import Submission.Small
import Submission.Cubes
import Submission.Four
import Submission.Weights

/-!
# Erdős Problem 672

*Reference:* [erdosproblems.com/672](https://www.erdosproblems.com/672)
-/

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/-- Verified exclusions for short progressions. -/
theorem short_cases {k l : ℕ} (hk : 4 ≤ k)
    (h : (k ≤ 19 ∧ Even l) ∨ (k = 4 ∧ 3 ∣ l)) : Erdos672With k l := by
  intro s _ n hn d hd hc hs q
  rw [prod_of_isAP hd hs]
  rcases h with ⟨hk', hl⟩ | ⟨rfl, m, rfl⟩
  · exact short_even hk hk' hl n d hn hd hc q
  · rw [mul_comm 3, pow_mul]
    exact four_cube n d hn hd hc (q^m)

/-- Further necessary conditions for any remaining prime exponent. -/
theorem step_conditions {k p n d q : ℕ} (hk : 4 ≤ k) (hp : p.Prime)
    (hn : 0 < n) (hd : 0 < d) (hc : n.Coprime d) (he : apProd n d k = q^p) :
    (k^16 ≤ p → ¬ p.Coprime d.totient) ∧ (k = 4 → Even d → p^2 ∣ d) := by
  refine ⟨Weighted.totient hn hd hk hc he, ?_⟩
  rintro rfl heven
  rcases hp.two_le.eq_or_lt with h|h
  · subst p; exact (four_square n d hn hd hc q he).elim
  exact four_dvd hp h hd hc heven he

/-- Every prime divisor of a successful exponent is bounded by the
length threshold or divides the totient of the common difference. -/
theorem exponent_factors {k l n d q : ℕ} (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d)
    (hc : n.Coprime d) (he : apProd n d k = q^l) {p : ℕ} (hp : p.Prime) (hl : p ∣ l) :
    p < k^16 ∨ p ∣ d.totient := by
  obtain ⟨m,rfl⟩ := hl
  rw [mul_comm p m, pow_mul] at he
  rcases lt_or_ge p (k^16) with h|h
  · exact Or.inl h
  exact Or.inr (of_not_not (fun H => (step_conditions hk hp hn hd hc he).1 h
    (hp.coprime_iff_not_dvd.mpr H)))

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
