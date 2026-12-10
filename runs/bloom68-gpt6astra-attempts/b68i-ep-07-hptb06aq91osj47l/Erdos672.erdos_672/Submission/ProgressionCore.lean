import FormalConjecturesUtil
import Submission.FourSquares

/-!
# Elementary arithmetic-progression reductions

These reductions connect the finite-set formulation to indexed products and
supply the complete four-term obstruction for even exponents.
-/

namespace Erdos672

lemma ap_eq_image {s : Finset ℕ} {k n d : ℕ}
    (h : Set.IsAPOfLengthWith s k n d) :
    s = (Finset.range k).image (fun i => n + i * d) := by
  ext x
  change x ∈ (s : Set ℕ) ↔ _
  rw [h.eq]
  simp

lemma ap_product {s : Finset ℕ} {k n d : ℕ}
    (hd : 0 < d) (h : Set.IsAPOfLengthWith s k n d) :
    ∏ x ∈ s, x = ∏ i ∈ Finset.range k, (n + i * d) := by
  rw [ap_eq_image h, Finset.prod_image]
  intro i hi j hj hij
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)

lemma four_ap_product_ne_even_power {n d l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hl : Even l) (q : ℕ) :
    (∏ i ∈ Finset.range 4, (n + i * d)) ≠ q ^ l := by
  obtain ⟨m, rfl⟩ := hl
  intro h
  have hs : IsSquare (n * (n + d) * (n + 2 * d) * (n + 3 * d)) := by
    refine ⟨q ^ m, ?_⟩
    simpa [Finset.prod_range_succ, pow_add, mul_comm, mul_left_comm, mul_assoc] using h
  exact APFourSquares.not_isSquare_four_ap hn hd hs

/-- A constant squareclass on four indices in arithmetic progression is
incompatible with a nonconstant rational progression. -/
lemma no_constant_squareclass_core {n d c : ℚ} {j h : ℕ}
    (hd : d ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0)
    (hs : ∀ t : Fin 4, IsSquare ((n + (j + t.val * h : ℕ) * d) / c)) :
    False := by
  have hstep : (h : ℚ) * d / c ≠ 0 :=
    div_ne_zero (mul_ne_zero (by exact_mod_cast hh) hd) hc
  apply APFourSquares.no_four_rat_squares_in_ap
    (n := (n + (j : ℚ) * d) / c) hstep
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hs 0
  · convert hs 1 using 1
    norm_num
    ring
  · convert hs 2 using 1
    norm_num
    ring
  · convert hs 3 using 1
    norm_num
    ring

/-- The reciprocal indices 12, 6, 4, 3 give four squares in arithmetic
progression; thus a nonzero numerator cannot realize this core. -/
lemma no_reciprocal_square_core {N D : ℚ} (hN : N ≠ 0)
    (h₁₂ : IsSquare (D + N / 12)) (h₆ : IsSquare (D + N / 6))
    (h₄ : IsSquare (D + N / 4)) (h₃ : IsSquare (D + N / 3)) : False := by
  apply APFourSquares.no_four_rat_squares_in_ap
    (n := D + N / 12) (d := N / 12) (div_ne_zero hN (by norm_num))
  refine ⟨h₁₂, ?_, ?_, ?_⟩
  · convert h₆ using 1
    ring
  · convert h₄ using 1
    ring
  · convert h₃ using 1
    ring

/-- If every positive index has its own index as squareclass, the endpoint
cofactor pattern cannot occur in a positive progression of length at least 13. -/
lemma no_positive_endpoint_square_pattern {n d : ℚ} {k : ℕ}
    (hn : 0 < n) (hk : 13 ≤ k)
    (hs : ∀ i : ℕ, 0 < i → i < k → IsSquare ((n + i * d) / i)) : False := by
  apply no_reciprocal_square_core (N := n) (D := d) (ne_of_gt hn)
  · convert hs 12 (by norm_num) (by omega) using 1
    push_cast
    ring
  · convert hs 6 (by norm_num) (by omega) using 1
    push_cast
    ring
  · convert hs 4 (by norm_num) (by omega) using 1
    push_cast
    ring
  · convert hs 3 (by norm_num) (by omega) using 1
    push_cast
    ring

end Erdos672
