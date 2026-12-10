import Submission.FourSquaresAP
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-!
# Euler's four-term arithmetic-progression product theorem

The product of four positive rational numbers in arithmetic progression with
positive common difference is not a square.  Coprimality is not needed.

The proof uses a denominator-free polynomial bridge to
`FourSquaresAP.concordant_rat`, not a claim that the four original terms
are individually squares (or belong to a common squareclass).
-/

set_option autoImplicit false

namespace FourTermProduct

/-- A square four-term product supplies two simultaneous Pythagorean equations.
The bridge works even when some of `n`, `d`, and `q` vanish or are negative. -/
theorem product_to_concordant {n d q : ℚ}
    (h : n * (n + d) * (n + 2 * d) * (n + 3 * d) = q ^ 2) :
    (d * (2 * n + 3 * d)) ^ 2 + q ^ 2 = (n ^ 2 + 3 * n * d + 3 * d ^ 2) ^ 2 ∧
    (d * (2 * n + 3 * d)) ^ 2 + 4 * q ^ 2 =
      (2 * n ^ 2 + 6 * n * d + 3 * d ^ 2) ^ 2 := by
  constructor
  · linear_combination -h
  · linear_combination -4 * h

/-- The concordant obstruction applied to the explicit polynomial bridge. -/
theorem square_product_degenerate {n d q : ℚ}
    (h : n * (n + d) * (n + 2 * d) * (n + 3 * d) = q ^ 2) :
    d * (2 * n + 3 * d) = 0 ∨ q = 0 := by
  obtain ⟨hz, hw⟩ := product_to_concordant h
  exact FourSquaresAP.concordant_rat _ _ _ _ hz hw

/-- **Euler's four-term product theorem over `ℚ`.**  Neither coprimality nor
integrality is required.  The square root `q` is an arbitrary rational. -/
theorem product_ne_square_rat {n d : ℚ} (hn : 0 < n) (hd : 0 < d) (q : ℚ) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro h
  rcases square_product_degenerate h with hx | hq
  · exact (ne_of_gt (by positivity : 0 < d * (2 * n + 3 * d))) hx
  · have hp : 0 < n * (n + d) * (n + 2 * d) * (n + 3 * d) := by positivity
    rw [h, hq] at hp
    norm_num at hp

/-- The rational result in the standard `IsSquare` formulation. -/
theorem not_isSquare_rat {n d : ℚ} (hn : 0 < n) (hd : 0 < d) :
    ¬ IsSquare (n * (n + d) * (n + 2 * d) * (n + 3 * d)) := by
  rintro ⟨q, hq⟩
  exact product_ne_square_rat hn hd q (by simpa only [pow_two] using hq)

/-- The integer version, also without coprimality assumptions. -/
theorem product_ne_square_int {n d : ℤ} (hn : 0 < n) (hd : 0 < d) (q : ℤ) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro h
  apply product_ne_square_rat (n := (n : ℚ)) (d := (d : ℚ))
    (by exact_mod_cast hn) (by exact_mod_cast hd) (q : ℚ)
  exact_mod_cast h

/-- **Euler's four-term product theorem over `ℕ`.**  It applies to all
positive `n` and `d`, not just coprime ones. -/
theorem product_ne_square_nat {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (q : ℕ) :
    n * (n + d) * (n + 2 * d) * (n + 3 * d) ≠ q ^ 2 := by
  intro h
  apply product_ne_square_rat (n := (n : ℚ)) (d := (d : ℚ))
    (by exact_mod_cast hn) (by exact_mod_cast hd) (q : ℚ)
  exact_mod_cast h

/-- The natural-number result in the standard `IsSquare` formulation. -/
theorem not_isSquare_nat {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ¬ IsSquare (n * (n + d) * (n + 2 * d) * (n + 3 * d)) := by
  rintro ⟨q, hq⟩
  exact product_ne_square_nat hn hd q (by simpa only [pow_two] using hq)

/-- Convert the set-based AP definition to the indexed product.  Positive
step makes the indexing injective, so no multiplicities are lost. -/
theorem ap_product {s : Finset ℕ} {k n d : ℕ} (hd : 0 < d)
    (h : Set.IsAPOfLengthWith (s : Set ℕ) k n d) :
    (∏ i ∈ s, i) = ∏ j ∈ Finset.range k, (n + j * d) := by
  have hs : s = (Finset.range k).image (fun i => n + i * d) := by
    ext x
    change x ∈ (s : Set ℕ) ↔ _
    rw [h.eq]
    simp
  rw [hs, Finset.prod_image]
  intro i _hi j _hj hij
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)

/-- The finite-set consumer needs neither the redundant cardinality
hypothesis nor the coprimality hypothesis in `Erdos672With`. -/
theorem ap_product_ne_square {s : Finset ℕ} {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (h : Set.IsAPOfLengthWith (s : Set ℕ) 4 n d) (q : ℕ) :
    (∏ i ∈ s, i) ≠ q ^ 2 := by
  rw [ap_product (k := 4) hd h]
  simpa [Finset.prod_range_succ] using product_ne_square_nat hn hd q

/-- Every even exponent reduces to the square obstruction. -/
theorem ap_product_ne_even_power {s : Finset ℕ} {n d l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hl : Even l)
    (h : Set.IsAPOfLengthWith (s : Set ℕ) 4 n d) (q : ℕ) :
    (∏ i ∈ s, i) ≠ q ^ l := by
  obtain ⟨m, hm⟩ := hl
  have heq : q ^ l = (q ^ m) ^ 2 := by
    rw [hm, pow_add, pow_two]
  rw [heq]
  exact ap_product_ne_square hn hd h (q ^ m)

end FourTermProduct
