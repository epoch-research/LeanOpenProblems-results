import Submission.Reductions

/-!
# Factorial overlap in a primitive arithmetic progression

The common prime factors of different progression terms are controlled by the index gaps.
Consequently the product divided by the least common multiple divides `(k - 1)!`.
This is a structural bound, not a resolution of Erdős problem 672.
-/

namespace Erdos672.Reduction

open Finset

/-- The product of the distances to the next index is a factorial. -/
theorem prod_dist_range (k : ℕ) :
    (∏ i ∈ range k, Nat.dist i k) = k.factorial := by
  calc
    _ = ∏ i ∈ range k, (k - i) := by
      apply prod_congr rfl
      intro i hi
      exact Nat.dist_eq_sub_of_le (Nat.le_of_lt (mem_range.mp hi))
    _ = k.descFactorial k := (Nat.descFactorial_eq_prod_range k k).symm
    _ = k.factorial := Nat.descFactorial_self k

/-- The product of the nonzero index gaps on either side of a pivot. -/
theorem prod_dist_erase_range {k r : ℕ} (hr : r < k) :
    (∏ i ∈ (range k).erase r, Nat.dist i r) =
      r.factorial * (k - 1 - r).factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hrk : r = k
    · subst r
      simp [range_add_one, prod_dist_range]
    · have hr' : r < k := by omega
      have hkr : k ≠ r := Ne.symm hrk
      rw [range_add_one, erase_insert_of_ne hkr, prod_insert]
      · rw [ih hr', Nat.dist_eq_sub_of_le_right (Nat.le_of_lt hr')]
        have he : k - r = (k - 1 - r) + 1 := by omega
        simp only [Nat.succ_sub_one]
        rw [he, Nat.factorial_succ]
        ac_rfl
      · simp

/-- If a term has at most the pivot's valuation, its valuation is bounded by the gap. -/
theorem factorization_ap_le_dist {n d i r p : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hir : i ≠ r)
    (hle : (n + i * d).factorization p ≤ (n + r * d).factorization p) :
    (n + i * d).factorization p ≤ (Nat.dist i r).factorization p := by
  have hi0 : n + i * d ≠ 0 := by omega
  have hr0 : n + r * d ≠ 0 := by omega
  have hg0 : (n + i * d).gcd (n + r * d) ≠ 0 := by
    intro h
    exact hi0 (Nat.gcd_eq_zero_iff.mp h).1
  have hgap0 : Nat.dist i r ≠ 0 := fun h => hir (Nat.eq_of_dist_eq_zero h)
  have hdvd : (n + i * d).gcd (n + r * d) ∣ Nat.dist i r := by
    rcases le_total i r with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact gcd_ap_terms_dvd_sub hnd h
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.gcd_comm]
      exact gcd_ap_terms_dvd_sub hnd h
  have hv := (Nat.factorization_le_iff_dvd hg0 hgap0).mpr hdvd p
  simpa only [Nat.factorization_gcd hi0 hr0, Finsupp.inf_apply, inf_of_le_left hle] using hv

/-- After deleting a term of maximal valuation, the remaining valuation fits in a factorial. -/
theorem sum_factorization_erase_le_factorial {n d k r p : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) (hr : r < k)
    (hmax : ∀ i ∈ range k,
      (n + i * d).factorization p ≤ (n + r * d).factorization p) :
    (∑ i ∈ (range k).erase r, (n + i * d).factorization p) ≤
      (k - 1).factorial.factorization p := by
  have hgap : ∀ i ∈ (range k).erase r, Nat.dist i r ≠ 0 := by
    intro i hi hzero
    exact (mem_erase.mp hi).1 (Nat.eq_of_dist_eq_zero hzero)
  have hfac : r.factorial * (k - 1 - r).factorial ∣ (k - 1).factorial := by
    have he : r + (k - 1 - r) = k - 1 := by omega
    simpa only [he] using Nat.factorial_mul_factorial_dvd_factorial_add r (k - 1 - r)
  calc
    _ ≤ ∑ i ∈ (range k).erase r, (Nat.dist i r).factorization p := by
      apply sum_le_sum
      intro i hi
      exact factorization_ap_le_dist hn hnd (mem_erase.mp hi).1
        (hmax i (mem_erase.mp hi).2)
    _ = (∏ i ∈ (range k).erase r, Nat.dist i r).factorization p :=
      (Nat.factorization_prod_apply hgap).symm
    _ = (r.factorial * (k - 1 - r).factorial).factorization p := by
      rw [prod_dist_erase_range hr]
    _ ≤ (k - 1).factorial.factorization p :=
      (Nat.factorization_le_iff_dvd
        (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _)).mpr hfac p

/-- The product of a primitive positive AP divides its lcm times `(k - 1)!`. -/
theorem ap_prod_dvd_lcm_mul_factorial (k : ℕ) {n d : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) :
    (∏ i ∈ range k, (n + i * d)) ∣
      (range k).lcm (fun i => n + i * d) * (k - 1).factorial := by
  by_cases hk : k = 0
  · subst k
    simp
  have hT : ∀ i : ℕ, n + i * d ≠ 0 := by intro i; omega
  have hP : (∏ i ∈ range k, (n + i * d)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hT i)
  have hL : (range k).lcm (fun i => n + i * d) ≠ 0 :=
    lcm_ne_zero_iff.mpr (fun i _ => hT i)
  apply (Nat.factorization_le_iff_dvd hP (mul_ne_zero hL (Nat.factorial_ne_zero _))).mp
  intro p
  obtain ⟨r, hr, hmax⟩ := exists_max_image (range k)
    (fun i => (n + i * d).factorization p)
    ⟨0, mem_range.mpr (Nat.pos_of_ne_zero hk)⟩
  have hoff := sum_factorization_erase_le_factorial hn hnd (mem_range.mp hr) hmax
  have hpivot : (n + r * d).factorization p ≤
      ((range k).lcm (fun i => n + i * d)).factorization p :=
    (Nat.factorization_le_iff_dvd (hT r) hL).mpr (dvd_lcm hr) p
  rw [Nat.factorization_mul hL (Nat.factorial_ne_zero _), Finsupp.add_apply,
    Nat.factorization_prod_apply (fun i _ => hT i),
    ← sum_erase_add (range k) (fun i => (n + i * d).factorization p) hr]
  calc
    _ ≤ (k - 1).factorial.factorization p +
        ((range k).lcm (fun i => n + i * d)).factorization p := add_le_add hoff hpivot
    _ = _ := Nat.add_comm _ _

/-- The overlap quotient of a primitive positive AP divides `(k - 1)!`. -/
theorem ap_prod_div_lcm_dvd_factorial (k : ℕ) {n d : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1) :
    (∏ i ∈ range k, (n + i * d)) /
        (range k).lcm (fun i => n + i * d) ∣ (k - 1).factorial := by
  have hL : 0 < (range k).lcm (fun i => n + i * d) := by
    apply Nat.pos_of_ne_zero
    exact lcm_ne_zero_iff.mpr (fun i _ => by omega)
  exact (Nat.div_dvd_iff_dvd_mul (lcm_dvd_prod _ _) hL).mpr
    (ap_prod_dvd_lcm_mul_factorial k hn hnd)

end Erdos672.Reduction
