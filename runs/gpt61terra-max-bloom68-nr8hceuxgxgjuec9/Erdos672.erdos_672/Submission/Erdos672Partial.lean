import Submission.Erdos672KernelBounds
import Submission.ConcordantDescent
import Submission.Erdos672FactorialStep

/-!
# A partial interface for Erdős problem 672

For a positive primitive arithmetic progression of length `k ≥ 4`, the product
is not an even power if `k = 4`, if `4 * n ≥ (k - 1)^2 * d^2`, or if the
primorial of `k - 1` divides `d`.  We give the result both for the range
product and in the finset/set form used by `Erdos672.Erdos672With`.

The counterexample statements below concern *witnesses*: if the specification
fails, there must exist a witness in the complementary region.  The remaining
region, and odd exponents, are not settled here.  The assumption `2 ∣ l`
also includes `l = 0`; the witness bounds show that such an exponent cannot
actually occur in a counterexample.
-/

open scoped BigOperators

namespace Erdos672Partial

/-- A finite-set progression in the specification has exactly the usual
range product.  The AP predicate already supplies its cardinality, and
`d > 0` makes the indexing map injective. -/
theorem finset_product_eq_range {s : Finset ℕ} {k n d : ℕ}
    (hd : 0 < d) (hap : Set.IsAPOfLengthWith (s : Set ℕ) k n d) :
    (∏ i ∈ s, i) = ∏ i ∈ Finset.range k, (n + i * d) := by
  have heq : s = ExploreAP.ap k n d := ((ExploreAP.ap_spec_iff s k n d).mp hap).2
  rw [heq, ExploreAP.ap_prod k n d hd]

/-- The union of the length-four, global height, and primorial-step cases,
stated for the standard range product. -/
theorem range_ne_even_pow {k l n d : ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.gcd d = 1)
    (hregion : k = 4 ∨ (k - 1)^2 * d^2 ≤ 4 * n ∨ primorial (k - 1) ∣ d)
    (q : ℕ) : (∏ i ∈ Finset.range k, (n + i * d)) ≠ q^l := by
  by_cases hfour : k = 4
  · subst k
    exact (ExploreAP.erdos_formula_iff 4 l).mp
      (ConcordantDescent.erdos672_four_even l hl) n hn d hd hcop q
  · have hk5 : 5 ≤ k := by omega
    rcases hregion with hfour' | hheight | hprim
    · exact (hfour hfour').elim
    · exact Erdos672KernelBounds.no_even_power_above_height hn hd hcop hk5 hl hheight
    · exact Erdos672FactorialStep.ap_prod_ne_even_pow_of_primorial_dvd
        hk hd hcop hprim hl q

/-- The same partial result with the finset, cardinality, positivity,
coprimality, and set-AP hypotheses appearing in `Erdos672With`. -/
theorem finset_ne_even_pow {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ∣ l) :
    ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
      Set.IsAPOfLengthWith s k n d →
      (k = 4 ∨ (k - 1)^2 * d^2 ≤ 4 * n ∨ primorial (k - 1) ∣ d) →
      ∀ q, ∏ i ∈ s, i ≠ q^l := by
  intro s _ n hn d hd hcop hap hregion q
  rw [finset_product_eq_range hd hap]
  exact range_ne_even_pow hk hl hn hd hcop hregion q

/-- The length-four part is an unconditional instance of the actual
specification for every even exponent. -/
theorem erdos672With_four_even (l : ℕ) (hl : 2 ∣ l) : Erdos672.Erdos672With 4 l := by
  intro s hs n hn d hd hcop hap q
  exact finset_ne_even_pow (by decide) hl s hs n hn d hd hcop hap (Or.inl rfl) q

/-- For even `l`, the actual specification is equivalent to excluding powers
only in the as-yet-unsettled region.  The implication from `5 ≤ k` makes the
right-hand side vacuous at length four, which is already covered. -/
theorem erdos672With_even_iff_remaining_range {k l : ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) :
    Erdos672.Erdos672With k l ↔
      (5 ≤ k → ∀ n > 0, ∀ d > 0, n.gcd d = 1 →
        4 * n < (k - 1)^2 * d^2 → (¬ primorial (k - 1) ∣ d) →
        ∀ q, (∏ i ∈ Finset.range k, (n + i * d)) ≠ q^l) := by
  constructor
  · intro h _ n hn d hd hcop _ _ q
    exact (ExploreAP.erdos_formula_iff k l).mp h n hn d hd hcop q
  · intro h
    apply (ExploreAP.erdos_formula_iff k l).mpr
    intro n hn d hd hcop q
    by_cases hfour : k = 4
    · exact range_ne_even_pow hk hl hn hd hcop (Or.inl hfour) q
    · have hk5 : 5 ≤ k := by omega
      by_cases hheight : (k - 1)^2 * d^2 ≤ 4 * n
      · exact range_ne_even_pow hk hl hn hd hcop (Or.inr (Or.inl hheight)) q
      · by_cases hprim : primorial (k - 1) ∣ d
        · exact range_ne_even_pow hk hl hn hd hcop (Or.inr (Or.inr hprim)) q
        · exact h hk5 n hn d hd hcop (Nat.lt_of_not_ge hheight) hprim q

/-- A positive AP with positive difference and at least two terms has product
strictly greater than one. -/
theorem one_lt_range_product {k n d : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hd : 0 < d) :
    1 < ∏ i ∈ Finset.range k, (n + i * d) := by
  have hle : n + 1 * d ≤ ∏ i ∈ Finset.range k, (n + i * d) :=
    Finset.single_le_prod' (s := Finset.range k) (f := fun i => n + i * d)
      (by intro i _; omega) (Finset.mem_range.mpr (by omega))
  simp only [one_mul] at hle
  omega

/-- The convention `2 ∣ 0` poses no problem: exponent zero is in fact
excluded unconditionally for every progression of length at least two. -/
theorem erdos672With_zero {k : ℕ} (hk : 2 ≤ k) : Erdos672.Erdos672With k 0 := by
  intro s _ n hn d hd _ hap q
  rw [finset_product_eq_range hd hap, pow_zero]
  exact ne_of_gt (one_lt_range_product hk hn hd)

/-- Necessary conditions for a particular range-product witness.  In
particular, all three excluded regions must fail simultaneously. -/
theorem range_counterexample_necessary {k l n d q : ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.gcd d = 1)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q^l) :
    5 ≤ k ∧ 2 ≤ l ∧ 2 ≤ q ∧ 4 * n < (k - 1)^2 * d^2 ∧
      ¬ primorial (k - 1) ∣ d := by
  have hnotregion : ¬ (k = 4 ∨ (k - 1)^2 * d^2 ≤ 4 * n ∨
      primorial (k - 1) ∣ d) := by
    intro hregion
    exact range_ne_even_pow hk hl hn hd hcop hregion q hprod
  have hk5 : 5 ≤ k := by
    have hne : k ≠ 4 := fun h => hnotregion (Or.inl h)
    omega
  have hheight : 4 * n < (k - 1)^2 * d^2 := by
    by_contra h
    exact hnotregion (Or.inr (Or.inl (Nat.le_of_not_gt h)))
  have hnotprim : ¬ primorial (k - 1) ∣ d :=
    fun h => hnotregion (Or.inr (Or.inr h))
  have hpower : 1 < q^l := by
    rw [← hprod]
    exact one_lt_range_product (by omega) hn hd
  have hlpos : 0 < l := by
    by_contra h
    have hlzero : l = 0 := by omega
    simp [hlzero] at hpower
  have hq2 : 2 ≤ q := by
    by_contra h
    have hqle : q ≤ 1 := by omega
    have hle : q^l ≤ 1 := by simpa using Nat.pow_le_pow_left hqle l
    omega
  exact ⟨hk5, Nat.le_of_dvd hlpos hl, hq2, hheight, hnotprim⟩

/-- The same necessary conditions for a witness expressed with the actual
finset/set hypotheses.  The cardinality hypothesis is retained to match the
specification, although it also follows from the AP predicate. -/
theorem finset_counterexample_necessary {k l n d q : ℕ} {s : Finset ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) (_hs : s.card = k)
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1)
    (hap : Set.IsAPOfLengthWith (s : Set ℕ) k n d)
    (hprod : (∏ i ∈ s, i) = q^l) :
    5 ≤ k ∧ 2 ≤ l ∧ 2 ≤ q ∧ 4 * n < (k - 1)^2 * d^2 ∧
      ¬ primorial (k - 1) ∣ d := by
  apply range_counterexample_necessary hk hl hn hd hcop
  rwa [← finset_product_eq_range hd hap]

/-- The primorial-step condition says exactly that every prime below the
length divides the difference.  This includes the degenerate case `k = 0`. -/
theorem primorial_dvd_iff_primes_below {k d : ℕ} :
    primorial (k - 1) ∣ d ↔ ∀ p, p.Prime → p < k → p ∣ d := by
  constructor
  · intro h p hp hpk
    exact ((hp.dvd_primorial_iff).2 (by omega)).trans h
  · intro h
    unfold primorial
    apply Finset.prod_primes_dvd d
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hp
      have hbound := Finset.mem_range.mp hmem
      have hpos := hp.pos
      exact h p hp (by omega)

/-- Thus failure of the primorial condition is equivalent to a missing prime
below the length, not merely to a missing prime power. -/
theorem not_primorial_dvd_iff_exists_prime_below {k d : ℕ} :
    (¬ primorial (k - 1) ∣ d) ↔ ∃ p, p.Prime ∧ p < k ∧ ¬ p ∣ d := by
  classical
  constructor
  · intro hnot
    by_contra hnone
    apply hnot
    apply primorial_dvd_iff_primes_below.mpr
    intro p hp hpk
    by_contra hpd
    exact hnone ⟨p, hp, hpk, hpd⟩
  · rintro ⟨p, hp, hpk, hpd⟩ hprim
    exact hpd (primorial_dvd_iff_primes_below.mp hprim p hp hpk)

/-- A hypothetical even-power range witness has a prime below `k` that does
not divide the common difference. -/
theorem range_counterexample_missing_prime {k l n d q : ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.gcd d = 1)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q^l) :
    ∃ p, p.Prime ∧ p < k ∧ ¬ p ∣ d := by
  obtain ⟨_, _, _, _, hnotprim⟩ := range_counterexample_necessary hk hl hn hd hcop hprod
  exact not_primorial_dvd_iff_exists_prime_below.mp hnotprim

/-- More structurally, any such witness has two distinct terms with the same
squarefree core. -/
theorem range_counterexample_repeated_core {k l n d q : ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) (hn : 0 < n) (hd : 0 < d)
    (hcop : n.gcd d = 1)
    (hprod : (∏ i ∈ Finset.range k, (n + i * d)) = q^l) :
    ∃ i j, i < j ∧ j < k ∧
      Erdos672HeightPartial.squarefreeCore (n + i * d) =
        Erdos672HeightPartial.squarefreeCore (n + j * d) := by
  obtain ⟨hk5, _, _, _, _⟩ := range_counterexample_necessary hk hl hn hd hcop hprod
  obtain ⟨r, rfl⟩ := hl
  apply Erdos672KernelBounds.repeated_core_of_square_product (q := q^r) hn hcop hk5
  simpa only [← pow_mul, Nat.mul_comm] using hprod

/-- Precise range-witness characterization of failure of the actual spec for
an even exponent.  The height and primorial restrictions apply to the
*existential witness*, not to all progressions of this length. -/
theorem not_erdos672With_even_iff_range_witness {k l : ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) :
    ¬ Erdos672.Erdos672With k l ↔
      5 ≤ k ∧ 2 ≤ l ∧
        ∃ n d q : ℕ, 0 < n ∧ 0 < d ∧ n.gcd d = 1 ∧ 2 ≤ q ∧
          4 * n < (k - 1)^2 * d^2 ∧ ¬ primorial (k - 1) ∣ d ∧
          (∏ i ∈ Finset.range k, (n + i * d)) = q^l := by
  constructor
  · intro hspec
    obtain ⟨n, hn, d, hd, hcop, q, hprod⟩ :=
      (ExploreAP.not_erdos_formula_iff k l).mp hspec
    obtain ⟨hk5, hl2, hq2, hheight, hnotprim⟩ :=
      range_counterexample_necessary hk hl hn hd hcop hprod
    exact ⟨hk5, hl2, n, d, q, hn, hd, hcop, hq2, hheight, hnotprim, hprod⟩
  · rintro ⟨_, _, n, d, q, hn, hd, hcop, _, _, _, hprod⟩
    exact (ExploreAP.not_erdos_formula_iff k l).mpr ⟨n, hn, d, hd, hcop, q, hprod⟩

/-- The same exact witness characterization, stated directly using a finset
and `Set.IsAPOfLengthWith` as in `Erdos672With`. -/
theorem not_erdos672With_even_iff_finset_witness {k l : ℕ}
    (hk : 4 ≤ k) (hl : 2 ∣ l) :
    ¬ Erdos672.Erdos672With k l ↔
      5 ≤ k ∧ 2 ≤ l ∧
        ∃ (s : Finset ℕ) (n d q : ℕ), s.card = k ∧ 0 < n ∧ 0 < d ∧
          n.gcd d = 1 ∧ Set.IsAPOfLengthWith (s : Set ℕ) k n d ∧ 2 ≤ q ∧
          4 * n < (k - 1)^2 * d^2 ∧ ¬ primorial (k - 1) ∣ d ∧
          (∏ i ∈ s, i) = q^l := by
  constructor
  · intro hspec
    obtain ⟨hk5, hl2, n, d, q, hn, hd, hcop, hq2, hheight, hnotprim, hprod⟩ :=
      (not_erdos672With_even_iff_range_witness hk hl).mp hspec
    refine ⟨hk5, hl2, ExploreAP.ap k n d, n, d, q, ExploreAP.ap_card k n d hd,
      hn, hd, hcop, ExploreAP.ap_isAP k n d hd, hq2, hheight, hnotprim, ?_⟩
    simpa only [ExploreAP.ap_prod k n d hd] using hprod
  · rintro ⟨_, _, s, n, d, q, hs, hn, hd, hcop, hap, _, _, _, hprod⟩ hspec
    exact (hspec s hs n hn d hd hcop hap q) hprod

#print axioms finset_product_eq_range
#print axioms range_ne_even_pow
#print axioms finset_ne_even_pow
#print axioms erdos672With_four_even
#print axioms erdos672With_even_iff_remaining_range
#print axioms one_lt_range_product
#print axioms erdos672With_zero
#print axioms range_counterexample_necessary
#print axioms finset_counterexample_necessary
#print axioms primorial_dvd_iff_primes_below
#print axioms not_primorial_dvd_iff_exists_prime_below
#print axioms range_counterexample_missing_prime
#print axioms range_counterexample_repeated_core
#print axioms not_erdos672With_even_iff_range_witness
#print axioms not_erdos672With_even_iff_finset_witness

end Erdos672Partial
