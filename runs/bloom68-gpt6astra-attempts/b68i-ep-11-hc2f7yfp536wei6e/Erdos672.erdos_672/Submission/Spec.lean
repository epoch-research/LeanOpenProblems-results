import FormalConjecturesUtil
import Submission.FourTerm
import Submission.Harmonic

/-!
# Erdős Problem 672

*Reference:* [erdosproblems.com/672](https://www.erdosproblems.com/672)
-/

namespace Erdos672

/-- Erdős problem 672 conjectures that the below holds for any $k ≥ 4$ and $l > 1$. -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

/-- A finite progression with positive difference has the expected indexed product. -/
lemma product_of_isAP {s : Finset ℕ} {k n d : ℕ} (hd : 0 < d)
    (hs : Set.IsAPOfLengthWith s k n d) :
    (∏ x ∈ s, x) = ∏ i ∈ Finset.range k, (n + i * d) := by
  have hinj : Function.Injective (fun i : ℕ => n + i * d) := by
    intro i j h
    exact mul_right_cancel₀ (Nat.ne_of_gt hd) (Nat.add_left_cancel h)
  have hcoe : (((Finset.range k).image (fun i => n + i * d) : Finset ℕ) : Set ℕ) =
      {n + i • d | (i : ℕ) (_ : (i : ℕ∞) < (k : ℕ∞))} := by
    ext x
    simp
  have heq : s = (Finset.range k).image (fun i => n + i * d) :=
    Finset.coe_injective (hs.2.trans hcoe.symm)
  rw [heq]
  exact Finset.prod_image hinj.injOn

/-- The conjectured non-power property holds at length four for every even exponent. -/
theorem erdos672With_four_even {l : ℕ} (hl : Even l) : Erdos672With 4 l := by
  intro s _ n hn d hd _ hs q
  rw [product_of_isAP hd hs]
  exact FourTerm.prod_range_four_not_even_power hn hd hl q

/-- In particular, the four-term square case holds. -/
theorem erdos672With_four_square : Erdos672With 4 2 :=
  erdos672With_four_even (by decide)

/-- Excluding an exponent excludes every multiple of that exponent. -/
lemma erdos672With_of_dvd {k p l : ℕ} (hpl : p ∣ l)
    (h : Erdos672With k p) : Erdos672With k l := by
  obtain ⟨t, ht⟩ := hpl
  intro s hc n hn d hd hnd hs q heq
  apply h s hc n hn d hd hnd hs (q ^ t)
  calc
    (∏ i ∈ s, i) = q ^ l := heq
    _ = (q ^ t) ^ p := by rw [ht, Nat.mul_comm p t, pow_mul]

/-- For a fixed length, the remaining perfect-power problem reduces exactly
in the needed direction to prime exponents. -/
lemma erdos672With_of_prime_exponents {k l : ℕ} (hl : 1 < l)
    (h : ∀ p : ℕ, p.Prime → Erdos672With k p) : Erdos672With k l := by
  obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
  exact erdos672With_of_dvd hpl (h p hp)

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
