import Mathlib

/-!
We use the sum and absolute difference after reducing the ratio `x/y`.
The largest reduced sum will serve as a scale that is unaffected by a
common factor in the original set of integers.
-/

namespace Erdos126

def normSum (x y : ℕ) : ℕ := (x + y) / Nat.gcd x y

def normDiff (x y : ℕ) : ℕ := Nat.dist x y / Nat.gcd x y

noncomputable def kernel (p j x y : ℕ) : ℝ :=
  (if p^j ∣ normDiff x y then 1 else 0) - (if p^j ∣ normSum x y then 1 else 0)

theorem normSum_mul_gcd (x y : ℕ) : normSum x y * x.gcd y = x + y :=
  Nat.div_mul_cancel <| Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

theorem normDiff_mul_gcd (x y : ℕ) : normDiff x y * x.gcd y = Nat.dist x y :=
  Nat.div_mul_cancel <| Nat.dvd_add (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))
    (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))

theorem normSum_comm (x y : ℕ) : normSum x y = normSum y x := by
  simp only [normSum, Nat.add_comm x y, Nat.gcd_comm x y]

theorem normSum_pos {x y : ℕ} (hx : 0 < x) : 0 < normSum x y := by
  by_contra! h
  have := normSum_mul_gcd x y
  simp [Nat.eq_zero_of_le_zero h] at this
  omega

theorem three_le_normSum {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    3 ≤ normSum x y := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have h₁ := Nat.div_pos (Nat.gcd_le_left y hx) hg
  have h₂ := Nat.div_pos (Nat.gcd_le_right x hy) hg
  have hne : x / x.gcd y ≠ y / x.gcd y := by
    intro h
    apply hxy
    simpa [Nat.div_mul_cancel (Nat.gcd_dvd_left x y), Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
      using congrArg (· * x.gcd y) h
  rw [normSum, Nat.add_div_of_dvd_left (Nat.gcd_dvd_right x y)]
  omega

theorem normDiff_pos {x y : ℕ} (h : x ≠ y) : 0 < normDiff x y := by
  have := Nat.dist_pos_of_ne h
  have he := normDiff_mul_gcd x y
  by_contra! hz
  simp [Nat.eq_zero_of_le_zero hz] at he
  omega

theorem normDiff_lt_normSum {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : normDiff x y < normSum x y := by
  apply Nat.lt_of_mul_lt_mul_right (a := x.gcd y)
  rw [normDiff_mul_gcd, normSum_mul_gcd, Nat.dist]
  omega

/-- The logarithm of a positive integer is the total weighted multiplicity
of its prime factors. -/
theorem sum_factor_log_eq {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    (∑ p ∈ S, (m.factorization p : ℝ) * Real.log p) = Real.log m := by
  have hp : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm
  have hr := congrArg (fun t : ℕ => Real.log (t : ℝ)) hp
  push_cast at hr
  rw [Real.log_prod] at hr
  · simp only [Real.log_pow] at hr
    rw [← hr]
    symm
    refine Finset.sum_subset hS fun p _ hpm => ?_
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpm
    simp [h0]
  · intro p hpm
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hpm).ne_zero)

theorem sum_factor_log_le {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ) :
    (∑ p ∈ S, (m.factorization p : ℝ) * Real.log p) ≤ Real.log m := by
  rw [← sum_factor_log_eq hm (Finset.subset_union_right : m.primeFactors ⊆ S ∪ m.primeFactors)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

end Erdos126
