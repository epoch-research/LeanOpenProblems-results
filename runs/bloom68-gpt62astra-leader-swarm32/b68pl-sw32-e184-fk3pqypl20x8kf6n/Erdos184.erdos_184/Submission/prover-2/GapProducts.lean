import FormalConjecturesUtil

/-! # Floor and exponent comparisons for expander growth and attachment -/
namespace Erdos184.GapProducts


/-- A floor lower bound without subtraction: if the denominator is at most the
numerator, the floor loses at most a factor of 2. -/
theorem le_two_mul_div_mul {n d : ℕ} (hd : 0 < d) (h : d ≤ n) : n ≤ 2 * (n / d) * d := by
  have hpos : 1 ≤ n / d := by
    apply (Nat.le_div_iff_mul_le hd).mpr; simpa using h
  have hlt : n < (n / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  nlinarith

/-- Arithmetic for adjoining vertices to an expander: going from the `A`-denominator
expansion to denominator `A^C` leaves room for attachment threshold `n/A^a`.
This holds even outside the selected scale window. -/
theorem div_gap_mul (n A a C : ℕ) (hA : 8 ≤ A) (hC : a + 2 ≤ C) :
    2 * n * (n / A^C) ≤ (n/A) * (n/A^a) := by
  have hAp : 0 < A := by omega
  by_cases h : n < A^C
  · simp [Nat.div_eq_of_lt h]
  push Not at h
  have hA₁ : A ≤ n := by
    calc A = A^1 := (pow_one _).symm
         _ ≤ A^C := Nat.pow_le_pow_right hAp (by omega)
         _ ≤ _ := h
  have hA₂ : A^a ≤ n := (Nat.pow_le_pow_right hAp (by omega : a ≤ C)).trans h
  have hn₁ := le_two_mul_div_mul hAp hA₁
  have hn₂ := le_two_mul_div_mul (Nat.pow_pos hAp) hA₂
  have hpow : 8 * (A * A^a) ≤ A^C := by
    calc 8 * (A * A^a) ≤ A * (A * A^a) := Nat.mul_le_mul_right _ hA
         _ = A^(a+2) := by ring
         _ ≤ _ := Nat.pow_le_pow_right hAp hC
  have hdiv := (Nat.mul_le_mul_right (n/A^C) hpow).trans (Nat.mul_div_le n (A^C))
  have hpos : 0 < 4 * (A * A^a) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2*n*(n/A^C) * (4 * (A*A^a)) = n * (8 * (A*A^a) * (n/A^C)) := by ring
       _ ≤ n*n := Nat.mul_le_mul_left n hdiv
       _ ≤ (2*(n/A)*A) * (2*(n/A^a)*A^a) := Nat.mul_le_mul hn₁ hn₂
       _ = _ := by ring

/-- A denominator doubled after growth still fits the next scale, and the
strengthened attachment exponent still controls every exterior count. -/
theorem doubled_scale {n A a C r : ℕ} (hA : 2 ≤ A) (hC : 2 ≤ C)
    (htiny : (A^C)^r ≤ n) (hr : 0 < r) :
    n ≤ (2*A)*(n/A) ∧ (2*A)^r ≤ n ∧ n/(A^(2*(a+1))) ≤ n/((2*A)^a) := by
  have hApos : 0 < A := by omega
  have hsq : 2*A ≤ A^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hA
  have hpow : A^2 ≤ A^C := Nat.pow_le_pow_right hApos hC
  have hlo : A ≤ n := (Nat.le_self_pow (by omega : C ≠ 0) _).trans <|
    (Nat.le_self_pow hr.ne' _).trans htiny
  refine ⟨by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using le_two_mul_div_mul hApos hlo,
    (Nat.pow_le_pow_left (hsq.trans hpow) r).trans htiny, ?_⟩
  have htwo : (2*A)^a ≤ A^(2*(a+1)) := by
    calc (2*A)^a ≤ (A^2)^a := Nat.pow_le_pow_left hsq _
         _ = A^(2*a) := (pow_mul ..).symm
         _ ≤ _ := Nat.pow_le_pow_right hApos (by omega)
  exact Nat.div_le_div_left htwo (by positivity)

/-- Two further weaker forms of the one-step degree inequalities, as sometimes
needed for the cases in the expansion lemma. -/
theorem div_gap_rest (n A a C : ℕ) (hA : 8 ≤ A) (hC : a + 2 ≤ C) :
    2*(n / A^C) ≤ n/A^a ∧ n/A^C ≤ n/A := by
  have ha : 0 < A := by omega
  have hd : n/A^C ≤ n/A := by
    apply Nat.div_le_div_left _ ha
    exact Nat.le_self_pow (by omega) _
  refine ⟨?_, hd⟩
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  have h := div_gap_mul n A a C hA hC
  have ht : (2*(n/A^C))*n ≤ (n/A^a)*n := by
    have h' := h.trans <| Nat.mul_le_mul_right _ (Nat.div_le_self n A)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'
  exact Nat.le_of_mul_le_mul_right ht hn

end Erdos184.GapProducts
