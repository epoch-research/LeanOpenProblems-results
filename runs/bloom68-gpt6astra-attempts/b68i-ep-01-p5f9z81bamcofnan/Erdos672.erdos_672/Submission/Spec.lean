import FormalConjecturesUtil
import Submission.Progression
import Submission.FourSquare
import Submission.FactorialBudget
import Submission.CommonAnchor
import Submission.RootFibers
import Submission.Saturation
import Submission.Balance

/-!
# Erdős Problem 672

*Reference:* [erdosproblems.com/672](https://www.erdosproblems.com/672)
-/

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/-- The set formulation is equivalent to the usual product over the indices. -/
theorem erdos672With_iff_range (k l : ℕ) :
    Erdos672With k l ↔
      ∀ n d : ℕ, 0 < n → 0 < d → n.gcd d = 1 →
        ∀ q : ℕ, (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l := by
  constructor
  · intro h n d hn hd hnd q
    let s := (Finset.range k).image (fun i => n + i * d)
    have hs := Erdos672Aux.progression_isAPOfLengthWith n d k hd
    have hc := Erdos672Aux.progression_card n d k hd
    have hp := Erdos672Aux.prod_eq_prod_range_of_isAPOfLengthWith hs
    rw [← hp]
    exact h s hc n hn d hd hnd hs q
  · intro h s _ n hn d hd hnd hs q
    rw [Erdos672Aux.prod_eq_prod_range_of_isAPOfLengthWith hs]
    exact h n d hn hd hnd q

/-- An explicit positive primitive progression is exactly a counterexample. -/
theorem not_erdos672With_iff (k l : ℕ) :
    ¬ Erdos672With k l ↔
      ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ n.gcd d = 1 ∧
        (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l := by
  rw [erdos672With_iff_range]
  push Not
  aesop

/-- Any counterexample with exponent greater than one yields a prime-exponent one. -/
theorem counterexample_prime_exponent {k l : ℕ} (hl : 1 < l)
    (h : ¬ Erdos672With k l) :
    ∃ p : ℕ, p.Prime ∧ p ∣ l ∧ ¬ Erdos672With k p := by
  obtain ⟨n, d, q, hn, hd, hnd, heq⟩ := (not_erdos672With_iff k l).mp h
  obtain ⟨p, Q, hp, hpl, hQ⟩ := Erdos672Aux.exists_prime_exponent_dvd heq hl
  exact ⟨p, hp, hpl, (not_erdos672With_iff k p).mpr ⟨n, d, Q, hn, hd, hnd, hQ⟩⟩

/-- Euler's theorem rules out length four for every even exponent. -/
theorem erdos672With_four_of_even {l : ℕ} (hl : Even l) : Erdos672With 4 l := by
  apply (erdos672With_iff_range 4 l).mpr
  intro n d hn hd _ q heq
  obtain ⟨m, hm⟩ := hl
  apply Erdos672FourSquare.four_factors_ne_square n d (q ^ m) hn hd
  calc
    n * (n + d) * (n + 2 * d) * (n + 3 * d) =
        ∏ i ∈ Finset.range 4, (n + i * d) := by
      simp [Finset.prod_range_succ]
    _ = q ^ l := heq
    _ = (q ^ m) ^ 2 := by rw [hm, pow_add, pow_two]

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
