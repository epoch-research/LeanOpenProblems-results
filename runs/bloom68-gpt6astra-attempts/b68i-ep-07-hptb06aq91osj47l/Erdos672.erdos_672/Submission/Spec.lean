import FormalConjecturesUtil
import Submission.ProgressionCore
import Submission.CoprimeTerms
import Submission.PrimeReduction
import Submission.PowerCores
import Submission.FactorialBound

/-!
# Erdős Problem 672

*Reference:* [erdosproblems.com/672](https://www.erdosproblems.com/672)
-/

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/-- The finite-set formulation is equivalent to the usual indexed product. -/
lemma Erdos672With_iff_indexed {k l : ℕ} :
    Erdos672With k l ↔
      ∀ n : ℕ, 0 < n → ∀ d : ℕ, 0 < d → n.Coprime d →
        ∀ q : ℕ, (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l := by
  constructor
  · intro h n hn d hd hcop q
    have hAP := ap_image_isAP (k := k) (n := n) hd
    simpa only [ap_product hd hAP] using
      h _ (ap_image_card hd) n hn d hd hcop hAP q
  · intro h s hs n hn d hd hcop hAP q
    rw [ap_product hd hAP]
    exact h n hn d hd hcop q

/-- A failure of the finite-set condition supplies actual positive primitive terms. -/
lemma not_Erdos672With_iff_indexed {k l : ℕ} :
    ¬ Erdos672With k l ↔
      ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ n.Coprime d ∧
        (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l := by
  classical
  constructor
  · intro h
    rw [Erdos672With_iff_indexed] at h
    push Not at h
    obtain ⟨n, hn, d, hd, hcop, q, hq⟩ := h
    exact ⟨n, d, q, hn, hd, hcop, hq⟩
  · rintro ⟨n, d, q, hn, hd, hcop, hq⟩ h
    exact (Erdos672With_iff_indexed.mp h n hn d hd hcop q) hq

/-- Excluding an exponent excludes every multiple of that exponent. -/
lemma Erdos672With_of_dvd {k l m : ℕ} (hm : m ∣ l)
    (h : Erdos672With k m) : Erdos672With k l := by
  obtain ⟨a, rfl⟩ := hm
  rw [Erdos672With_iff_indexed] at h ⊢
  intro n hn d hd hcop q
  have hq := h n hn d hd hcop (q ^ a)
  simpa only [← pow_mul, Nat.mul_comm a m] using hq

/-- Universal exclusion reduces to prime exponents, without excluding any of them here. -/
lemma Erdos672With_all_exponents_iff_prime (k : ℕ) :
    (∀ l : ℕ, 1 < l → Erdos672With k l) ↔
      ∀ p : ℕ, p.Prime → Erdos672With k p := by
  constructor
  · intro h p hp
    exact h p hp.one_lt
  · intro h l hl
    obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
    exact Erdos672With_of_dvd hpl (h p hp)

/-- An exact reformulation of the existence question; neither side is asserted. -/
lemma counterexample_iff_prime_indexed :
    (∃ k ≥ 4, ∃ l > 1, ¬ Erdos672With k l) ↔
      ∃ k ≥ 4, ∃ p : ℕ, p.Prime ∧
        ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ n.Coprime d ∧
          (∏ i ∈ Finset.range k, (n + i * d)) = q ^ p := by
  constructor
  · rintro ⟨k, hk, l, hl, hbad⟩
    obtain ⟨n, d, q, hn, hd, hcop, hq⟩ := not_Erdos672With_iff_indexed.mp hbad
    obtain ⟨p, r, hp, _, hpr⟩ := power_eq_has_prime_exponent hl hq
    exact ⟨k, hk, p, hp, n, d, r, hn, hd, hcop, hpr⟩
  · rintro ⟨k, hk, p, hp, n, d, q, hn, hd, hcop, hq⟩
    exact ⟨k, hk, p, hp.one_lt,
      not_Erdos672With_iff_indexed.mpr ⟨n, d, q, hn, hd, hcop, hq⟩⟩

/-- Euler's theorem settles length four for every even exponent. -/
lemma Erdos672With_four_even {l : ℕ} (hl : Even l) : Erdos672With 4 l := by
  intro s hs n hn d hd hcop hAP q
  rw [ap_product hd hAP]
  exact four_ap_product_ne_even_power hn hd hl q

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
