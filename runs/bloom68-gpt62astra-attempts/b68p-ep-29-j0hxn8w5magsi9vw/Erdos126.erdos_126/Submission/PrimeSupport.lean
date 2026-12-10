import Submission.Ratios

/-! Prime-factor contributions to the logarithmic weights of the ratios `(x - y) / (x + y)`. -/

namespace Erdos126.Aux

/-- The contribution of `p` to `log n`. -/
private noncomputable def logPart (n p : ℕ) : ℝ :=
  (n.factorization p : ℝ) * Real.log p

private theorem logPart_nonneg (n p : ℕ) : 0 ≤ logPart n p :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

private theorem logPart_eq_zero {n p : ℕ} (hp : p ∉ n.primeFactors) : logPart n p = 0 := by
  have h : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [logPart, h]

private theorem sum_logPart_eq {n : ℕ} {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    ∑ p ∈ S, logPart n p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  change (∑ p ∈ S, logPart n p) = ∑ p ∈ n.primeFactors, logPart n p
  exact (Finset.sum_subset hs (fun _ _ hp ↦ logPart_eq_zero hp)).symm

private theorem sum_logPart_le (n : ℕ) (S : Finset ℕ) : ∑ p ∈ S, logPart n p ≤ Real.log n :=
  calc
    _ ≤ ∑ p ∈ S ∪ n.primeFactors, logPart n p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun p _ _ ↦ logPart_nonneg n p)
    _ = _ := sum_logPart_eq Finset.subset_union_right

private theorem ratio_den_dvd (x y : ℕ) : (ratio x y).den ∣ x + y := by
  have hr : ratio x y = Rat.divInt ((x : ℤ) - y) (x + y : ℕ) := by
    simp [ratio, Rat.divInt_eq_div]
  rw [hr]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

private theorem sum_den_logPart {S : Finset ℕ} {x y : ℕ} (hne : x + y ≠ 0)
    (hsupp : (x + y).primeFactors ⊆ S) :
    ∑ p ∈ S, logPart (ratio x y).den p = height x y :=
  sum_logPart_eq ((Nat.primeFactors_mono (ratio_den_dvd x y) hne).trans hsupp)

private theorem weight_eq_sub {p x y : ℕ} (hp : Nat.Prime p) (hq : ratio x y ≠ 0) :
    weight p x y = logPart (ratio x y).den p - logPart (ratio x y).num.natAbs p := by
  rw [weight, padicNorm.eq_zpow_of_nonzero hq, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  simp only [padicValRat, padicValInt, neg_sub, Int.cast_sub, Int.cast_natCast, logPart,
    Nat.factorization_def _ hp, sub_mul]

/-- In lowest terms, a prime in the denominator cannot also occur in the numerator. -/
private theorem max_weight_eq {p x y : ℕ} (hp : Nat.Prime p) (hq : ratio x y ≠ 0) :
    max (weight p x y) 0 = logPart (ratio x y).den p := by
  rw [weight_eq_sub hp hq]
  by_cases hd : p ∈ (ratio x y).den.primeFactors
  · have hn : p ∉ (ratio x y).num.natAbs.primeFactors :=
      Finset.disjoint_left.mp (ratio x y).reduced.symm.disjoint_primeFactors hd
    rw [logPart_eq_zero hn, sub_zero, max_eq_left (logPart_nonneg _ _)]
  · rw [logPart_eq_zero hd, zero_sub, max_eq_right (neg_nonpos.mpr (logPart_nonneg _ _))]

private theorem log_num_lt_log_den {q : ℚ} (hq : q ≠ 0) (hsmall : |q| < 1) :
    Real.log (q.num.natAbs : ℝ) < Real.log (q.den : ℝ) := by
  have hn : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
  have hlt : q.num.natAbs < q.den := by
    simpa only [Rat.num_abs_eq_abs_num, Rat.den_abs_eq_den, Int.abs_eq_natAbs, Int.ofNat_lt]
      using Rat.num_lt_denom_iff.mpr hsmall
  exact Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast hlt)

theorem global_pos {S : Finset ℕ} {x y : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hsupp : (x + y).primeFactors ⊆ S) :
    0 < ∑ p ∈ S, weight p x y := by
  have hq := ratio_ne_zero hx hxy
  rw [Finset.sum_congr rfl (fun p hp ↦ weight_eq_sub (hS p hp) hq), Finset.sum_sub_distrib,
    sum_den_logPart (add_pos hx hy).ne' hsupp, sub_pos]
  exact (sum_logPart_le (ratio x y).num.natAbs S).trans_lt
    (log_num_lt_log_den hq (ratio_abs_lt_one hx hy))

theorem height_le_sum {S : Finset ℕ} {x y : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hsupp : (x + y).primeFactors ⊆ S) :
    height x y ≤ ∑ p ∈ S, max (weight p x y) 0 := by
  have hq := ratio_ne_zero hx hxy
  rw [Finset.sum_congr rfl (fun p hp ↦ max_weight_eq (hS p hp) hq),
    sum_den_logPart (add_pos hx hy).ne' hsupp]

theorem weight_le_height {p : ℕ} (hp : Nat.Prime p) (x y : ℕ) : weight p x y ≤ height x y := by
  by_cases hq : ratio x y = 0
  · simp [weight, height, hq]
  calc
    weight p x y ≤ max (weight p x y) 0 := le_max_left _ _
    _ = logPart (ratio x y).den p := max_weight_eq hp hq
    _ ≤ height x y := by
      simpa only [Finset.sum_singleton, height] using sum_logPart_le (ratio x y).den {p}

end Erdos126.Aux
