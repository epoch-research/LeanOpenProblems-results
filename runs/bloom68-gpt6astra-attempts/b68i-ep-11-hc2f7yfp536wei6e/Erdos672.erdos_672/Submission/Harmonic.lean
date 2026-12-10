import Submission.FourTerm

/-!
# A uniform harmonic obstruction for square-class patterns

The four indices 3, 4, 6, 12 have reciprocals in arithmetic progression.
This excludes the corresponding square-class pattern at either endpoint
of a positive progression. It does not classify all possible square classes.
-/

namespace Erdos672.FourTerm

/-- The endpoint square classes at offsets `3,4,6,12` cannot occur.
The slope `B` may be negative, so the theorem also applies at a right endpoint. -/
theorem no_harmonic_square_pattern {A B x₃ x₄ x₆ x₁₂ : ℤ}
    (hA : 0 < A) (h₁₂pos : 0 < A + 12 * B)
    (h₃ : A + 3 * B = 3 * x₃ ^ 2)
    (h₄ : A + 4 * B = x₄ ^ 2)
    (h₆ : A + 6 * B = 6 * x₆ ^ 2)
    (h₁₂ : A + 12 * B = 3 * x₁₂ ^ 2) : False := by
  apply four_term_not_square_int h₁₂pos hA (36 * x₃ * x₄ * x₆ * x₁₂)
  have h₂ : A + 12 * B + A = 12 * x₆ ^ 2 := by linear_combination 2 * h₆
  have h₃' : A + 12 * B + 2 * A = 3 * x₄ ^ 2 := by linear_combination 3 * h₄
  have h₄' : A + 12 * B + 3 * A = 12 * x₃ ^ 2 := by linear_combination 4 * h₃
  rw [h₂, h₃', h₄', h₁₂]
  ring

/-- A natural-number version of the left-endpoint harmonic obstruction. -/
theorem no_left_endpoint_square_pattern {n d x₃ x₄ x₆ x₁₂ : ℕ}
    (hn : 0 < n)
    (h₃ : n + 3 * d = 3 * x₃ ^ 2)
    (h₄ : n + 4 * d = x₄ ^ 2)
    (h₆ : n + 6 * d = 6 * x₆ ^ 2)
    (h₁₂ : n + 12 * d = 3 * x₁₂ ^ 2) : False := by
  apply no_harmonic_square_pattern (A := (n : ℤ)) (B := (d : ℤ))
    (x₃ := x₃) (x₄ := x₄) (x₆ := x₆) (x₁₂ := x₁₂)
  · exact_mod_cast hn
  · positivity
  · exact_mod_cast h₃
  · exact_mod_cast h₄
  · exact_mod_cast h₆
  · exact_mod_cast h₁₂

/-- A nonzero square multiplied by three is not a sum of two natural squares. -/
theorem three_times_square_not_sum_two_squares {x y z : ℕ} (hz : z ≠ 0) :
    x ^ 2 + y ^ 2 ≠ 3 * z ^ 2 := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have he := Nat.eq_sq_add_sq_iff.mp ⟨x, y, h.symm⟩ 3
    (Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_mul_right 3 (z ^ 2), by positivity⟩)
    (by norm_num)
  rw [padicValNat.mul (by norm_num) (pow_ne_zero 2 hz), padicValNat.pow,
    padicValNat.self (by norm_num : 1 < (3 : ℕ))] at he
  obtain ⟨r, hr⟩ := he
  omega

/-- The same obstruction with arbitrary signs on the integer roots. -/
theorem three_times_square_not_sum_two_squares_int {x y z : ℤ} (hz : z ≠ 0) :
    x ^ 2 + y ^ 2 ≠ 3 * z ^ 2 := by
  intro h
  apply three_times_square_not_sum_two_squares
    (x := x.natAbs) (y := y.natAbs) (z := z.natAbs)
    (Int.natAbs_ne_zero.mpr hz)
  have hh : (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 =
      3 * (z.natAbs : ℤ) ^ 2 := by simpa only [Int.natAbs_sq] using h
  exact_mod_cast hh

/-- A square at each of the offsets `-1,+1` and twice a square at offset
`+2` are impossible when the middle square term is positive. -/
theorem no_internal_square_pattern {A B x y z : ℤ}
    (hpos : 0 < A + B)
    (hneg : A - B = x ^ 2) (hposEq : A + B = y ^ 2)
    (h₂ : A + 2 * B = 2 * z ^ 2) : False := by
  have hy : y ≠ 0 := by
    intro hy
    rw [hy] at hposEq
    norm_num at hposEq
    omega
  apply three_times_square_not_sum_two_squares_int
    (x := x) (y := 2 * z) hy
  linear_combination 3 * hposEq - hneg - 2 * h₂

end Erdos672.FourTerm
