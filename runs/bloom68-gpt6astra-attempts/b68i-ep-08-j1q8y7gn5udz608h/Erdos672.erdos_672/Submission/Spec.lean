import FormalConjecturesUtil
import Submission.FourTermProduct
import Submission.ValuationStructure
import Submission.CoefficientSystem
import Submission.BoundaryObstructions

/-!
# Erdős Problem 672

*Reference:* [erdosproblems.com/672](https://www.erdosproblems.com/672)
-/

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/-- Euler's four-term obstruction rules out every even exponent. -/
theorem erdos672With_four_of_even {l : ℕ} (hl : Even l) : Erdos672With 4 l := by
  intro s _hcard n hn d hd _hcop h q
  exact FourTermProduct.ap_product_ne_even_power hn hd hl h q

/-- Nonexistence for an exponent implies nonexistence for its multiples. -/
theorem Erdos672With.of_dvd {k l m : ℕ} (h : Erdos672With k l) (hlm : l ∣ m) :
    Erdos672With k m := by
  obtain ⟨a, rfl⟩ := hlm
  intro s hcard n hn d hd hcop hap q
  simpa only [pow_mul, mul_comm l a] using h s hcard n hn d hd hcop hap (q ^ a)

/-- It suffices to handle prime exponents. -/
theorem erdos672With_of_prime_exponents {k : ℕ}
    (h : ∀ p : ℕ, p.Prime → Erdos672With k p) {l : ℕ} (hl : 1 < l) :
    Erdos672With k l := by
  obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
  exact (h p hp).of_dvd hpl

/-- The progression image has exactly the AP structure used in the specification. -/
theorem image_isAP (k n d : ℕ) (hd : 0 < d) :
    Set.IsAPOfLengthWith
      (((Finset.range k).image (fun i => n + i * d) : Finset ℕ) : Set ℕ) k n d := by
  have hinj : Function.Injective (fun i : ℕ => n + i * d) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  constructor
  · simp [Finset.card_image_of_injective _ hinj]
  · ext x
    simp

/-- Counterexamples are exactly the usual positive primitive indexed AP equations. -/
theorem not_erdos672With_iff_power (k l : ℕ) :
    (¬ Erdos672With k l) ↔
      ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ Nat.Coprime n d ∧
        Erdos672Valuation.apProd n d k = q ^ l := by
  classical
  simp only [Erdos672With, not_forall, ne_eq, not_not]
  constructor
  · rintro ⟨s, _hcard, n, hn, d, hd, hg, hap, q, hprod⟩
    refine ⟨n, d, q, hn, hd, hg, ?_⟩
    rw [FourTermProduct.ap_product hd hap] at hprod
    exact hprod
  · rintro ⟨n, d, q, hn, hd, hg, hprod⟩
    let s := (Finset.range k).image (fun i => n + i * d)
    have hap : Set.IsAPOfLengthWith (s : Set ℕ) k n d := image_isAP k n d hd
    refine ⟨s, ?_, n, hn, d, hd, hg, hap, q, ?_⟩
    · simpa using hap.card
    · rw [FourTermProduct.ap_product hd hap]
      exact hprod

/-- An exact finite-coefficient formulation; the roots and AP parameters remain unbounded. -/
theorem erdos672With_iff_not_coefficient_solution {k l : ℕ}
    (hk : 1 ≤ k) (hl : 0 < l) :
    Erdos672With k l ↔ ¬ Erdos672Valuation.PowerCoefficients.HasSolution k l := by
  classical
  rw [Erdos672Valuation.PowerCoefficients.hasSolution_iff_power hk hl]
  simpa only [not_not] using (not_congr (not_erdos672With_iff_power k l))

/-- The finite coefficient formulation may require pairwise coprime denominators. -/
theorem erdos672With_iff_not_refined_solution {k l : ℕ}
    (hk : 1 ≤ k) (hl : 0 < l) :
    Erdos672With k l ↔ ¬ Erdos672Valuation.PowerCoefficients.HasRefinedSolution k l :=
  (erdos672With_iff_not_coefficient_solution hk hl).trans
    (not_congr (Erdos672Valuation.PowerCoefficients.hasSolution_iff_refined k l))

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
