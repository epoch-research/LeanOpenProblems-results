import FormalConjecturesUtil
import Submission.Reductions
import Submission.FactorialOverlap
import Submission.HarmonicExtraction
import Submission.PrimeProfiles
import Submission.CubicBranch
import Submission.SquareBranch

/-!
# Erdős Problem 672

*Reference:* [erdosproblems.com/672](https://www.erdosproblems.com/672)
-/

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/-- The finite-set formulation is equivalent to the indexed product formulation. -/
theorem with_iff_range (k l : ℕ) :
    Erdos672With k l ↔
      ∀ n d : ℕ, 0 < n → 0 < d → n.gcd d = 1 →
        ∀ q : ℕ, (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l := by
  constructor
  · intro h n d hn hd hnd q hq
    have hs := Reduction.isAPOfLengthWith_image k n hd
    have hp := Reduction.prod_eq_prod_range hd hs
    exact h _ (Reduction.card_ap_image k n hd) n hn d hd hnd hs q (hp.trans hq)
  · intro h s _ n hn d hd hnd hs q hq
    exact h n d hn hd hnd q ((Reduction.prod_eq_prod_range hd hs).symm.trans hq)

/-- A counterexample can always be chosen with prime exponent. This is a reduction,
not an existence assertion. -/
theorem counterexample_iff_prime :
    (∃ᵉ (k ≥ 4) (l > 1), ¬ Erdos672With k l) ↔
      ∃ k p n d q : ℕ, 4 ≤ k ∧ p.Prime ∧ 0 < n ∧ 0 < d ∧ n.gcd d = 1 ∧
        (∏ i ∈ Finset.range k, (n + i * d)) = q ^ p := by
  classical
  constructor
  · rintro ⟨k, hk, l, hl, h⟩
    rw [with_iff_range] at h
    push Not at h
    obtain ⟨n, d, hn, hd, hnd, q, hq⟩ := h
    obtain ⟨p, r, hp, _, hpr⟩ := Reduction.exists_prime_exponent_of_pow hl hq
    exact ⟨k, p, n, d, r, hk, hp, hn, hd, hnd, hpr⟩
  · rintro ⟨k, p, n, d, q, hk, hp, hn, hd, hnd, hq⟩
    refine ⟨k, hk, p, hp.one_lt, ?_⟩
    intro h
    exact (with_iff_range k p).mp h n d hn hd hnd q hq

/-- The full nonexistence assertion is equivalent to its prime-exponent restriction. -/
theorem all_lengths_iff_prime_exponents :
    (∀ k : ℕ, 4 ≤ k → ∀ l : ℕ, 1 < l → Erdos672With k l) ↔
      ∀ k p n d q : ℕ, 4 ≤ k → p.Prime → 0 < n → 0 < d → n.gcd d = 1 →
        (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ p := by
  constructor
  · intro h k p n d q hk hp hn hd hnd
    exact (with_iff_range k p).mp (h k hk p hp.one_lt) n d hn hd hnd q
  · intro h k hk l hl
    apply (with_iff_range k l).mpr
    intro n d hn hd hnd q hq
    obtain ⟨p, r, hp, _, hpr⟩ := Reduction.exists_prime_exponent_of_pow hl hq
    exact h k p n d r hk hp hn hd hnd hpr

/-- The four-factor square case, proved by explicit rational descent. -/
theorem with_four_two : Erdos672With 4 2 := by
  apply (with_iff_range 4 2).mpr
  intro n d hn hd _ q hq
  have hnat : q ^ 2 = n * (n + d) * (n + 2 * d) * (n + 3 * d) := by
    simpa [Finset.prod_range_succ] using hq.symm
  have hrat : (q : ℚ) ^ 2 =
      (n : ℚ) * (n + d) * (n + 2 * d) * (n + 3 * d) := by exact_mod_cast hnat
  exact SquareDescent.product_four_exclusion n d q (by exact_mod_cast hn)
    (by exact_mod_cast hd) hrat

/-- Four positive primitive factors cannot have a product with even power exponent. -/
theorem with_four_even {l : ℕ} (hl : Even l) : Erdos672With 4 l := by
  apply (with_iff_range 4 l).mpr
  intro n d hn hd hnd q hq
  obtain ⟨m, rfl⟩ := hl
  apply (with_iff_range 4 2).mp with_four_two n d hn hd hnd (q ^ m)
  simpa [pow_two, pow_add] using hq

/-- The exact remaining prime-exponent problem after the length-four square exclusion. -/
theorem counterexample_iff_remaining_prime :
    (∃ᵉ (k ≥ 4) (l > 1), ¬ Erdos672With k l) ↔
      ∃ k p n d q : ℕ, 4 ≤ k ∧ p.Prime ∧ (5 ≤ k ∨ 3 ≤ p) ∧
        0 < n ∧ 0 < d ∧ n.gcd d = 1 ∧
        (∏ i ∈ Finset.range k, (n + i * d)) = q ^ p := by
  rw [counterexample_iff_prime]
  constructor
  · rintro ⟨k, p, n, d, q, hk, hp, hn, hd, hnd, hq⟩
    have hremaining : 5 ≤ k ∨ 3 ≤ p := by
      by_contra hh
      have hp2 := hp.two_le
      have hk4 : k = 4 := by omega
      have hp2' : p = 2 := by omega
      subst k p
      exact (with_iff_range 4 2).mp with_four_two n d hn hd hnd q hq
    exact ⟨k, p, n, d, q, hk, hp, hremaining, hn, hd, hnd, hq⟩
  · rintro ⟨k, p, n, d, q, hk, hp, _, hn, hd, hnd, hq⟩
    exact ⟨k, p, n, d, q, hk, hp, hn, hd, hnd, hq⟩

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
