import Submission.HeightBase

/-! Total weight and positive weight for a pair of positive integers. -/

namespace Erdos126Aux

/-- The logarithmic factorization sum can be taken over any superset of the support. -/
private lemma log_eq_factor_sum {n : ℕ} {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  apply Finset.sum_subset hs
  intro p _ hp
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [hz]

private lemma partial_factor_sum_le (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  calc
    _ ≤ ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = _ := (log_eq_factor_sum Finset.subset_union_right).symm

theorem sum_weight_nonneg {S : Finset ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hsub : x ≠ y → (x+y).primeFactors ⊆ S) : 0 ≤ ∑ p ∈ S, weight p x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hd : Nat.dist x y ≤ x + y := by unfold Nat.dist; omega
  have hlog : Real.log (Nat.dist x y : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.dist_pos_of_ne hxy) (by exact_mod_cast hd)
  simp only [weight, if_neg hxy, sub_mul, Finset.sum_sub_distrib]
  rw [← log_eq_factor_sum (hsub hxy)]
  exact sub_nonneg.mpr ((partial_factor_sum_le _ _).trans hlog)

/-- Removing the common factors of the sum and distance leaves exactly the positive weights. -/
private lemma positive_weight_sum {S : Finset ℕ} {x y : ℕ} (hxy : x ≠ y)
    (hs : (x + y).primeFactors ⊆ S) :
    ∑ p ∈ S, max (weight p x y) 0 = Real.log (((x + y) / (x + y).gcd (Nat.dist x y) : ℕ) : ℝ) := by
  have ha : x + y ≠ 0 := by omega
  have hb := (Nat.dist_pos_of_ne hxy).ne'
  have hd := Nat.gcd_dvd_left (x + y) (Nat.dist x y)
  rw [log_eq_factor_sum ((Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) ha).trans hs)]
  apply Finset.sum_congr rfl
  intro p _
  rw [weight, if_neg hxy, Nat.factorization_div hd, Finsupp.tsub_apply,
    Nat.factorization_gcd ha hb, Finsupp.inf_apply, Nat.cast_sub inf_le_left, Nat.cast_min,
    sub_inf, sub_self, sup_comm, max_mul_of_nonneg _ _ (Real.log_natCast_nonneg p), zero_mul]

private lemma height_add_one_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    height x y + 1 ≤ 2 * ((x + y) / (x + y).gcd (Nat.dist x y)) := by
  wlog hxy : x ≤ y generalizing x y with ih
  · simpa only [height_comm y x, Nat.add_comm y x, Nat.dist_comm y x] using
      ih (x := y) (y := x) hy hx (le_of_not_ge hxy)
  rw [height, max_eq_right hxy, Nat.dist_eq_sub_of_le hxy]
  let d := (x + y).gcd (y - x)
  let q := (x + y) / d
  have hs : d ∣ x + y := Nat.gcd_dvd_left _ _
  have ht : d ∣ y - x := Nat.gcd_dvd_right _ _
  have hg := Nat.gcd_pos_of_pos_left y hx
  -- A common divisor of the sum and difference divides both doubled inputs.
  have hsmall : d ∣ 2 * x := by
    rw [show 2 * x = (x + y) - (y - x) by omega]
    exact Nat.dvd_sub hs ht
  have hlarge : d ∣ 2 * y := by
    rw [show 2 * y = (x + y) + (y - x) by omega]
    exact Nat.dvd_add hs ht
  have hbound : d ≤ 2 * x.gcd y := by
    apply Nat.le_of_dvd (by omega)
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hsmall hlarge
  change y / x.gcd y + 1 ≤ 2 * q
  refine Nat.le_of_mul_le_mul_right ?_ hg
  calc
    _ = y + x.gcd y := by rw [add_mul, one_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
    _ ≤ x + y := by have := Nat.le_of_dvd hx (Nat.gcd_dvd_left x y); omega
    _ = q * d := (Nat.div_mul_cancel hs).symm
    _ ≤ q * (2 * x.gcd y) := Nat.mul_le_mul_left q hbound
    _ = (2 * q) * x.gcd y := by ac_rfl

theorem log_height_le {S : Finset ℕ} {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hsub : x ≠ y → (x+y).primeFactors ⊆ S) :
    Real.log (height x y : ℝ) ≤ 2 * ∑ p ∈ S, max (weight p x y) 0 := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [height, Nat.div_self hx]
  let q := (x + y) / (x + y).gcd (Nat.dist x y)
  have hh : 0 < height x y := Nat.div_pos
    ((Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)).trans (le_max_left x y)) (Nat.gcd_pos_of_pos_left y hx)
  have hbound : (height x y : ℝ) + 1 ≤ 2 * (q : ℝ) := by exact_mod_cast height_add_one_le hx hy
  calc
    _ ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log (by exact_mod_cast hh)
      (by nlinarith [sq_nonneg ((q : ℝ) - 1)])
    _ = 2 * Real.log (q : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
    _ = _ := by rw [positive_weight_sum hxy (hsub hxy)]

end Erdos126Aux
