import Submission.ESU

/-! The real difference of the local signed valuations has negative sum, since
all primes of the larger of the two normalized integers are in the support. -/

namespace E126

private theorem sum_vp_log_of_subset (S : Finset ℕ) (n : ℕ) (hS : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (vp p n : ℝ) * L p = Real.log (n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (n.factorization.sum_of_support_subset hS (fun p (v : ℕ) ↦ (v : ℝ) * L p)
    (by simp)).symm

private theorem sum_vp_log_le (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, (vp p n : ℝ) * L p ≤ Real.log (n : ℝ) := by
  rw [← sum_vp_log_of_subset (S ∪ n.primeFactors) n Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun p _ _ ↦ mul_nonneg (by positivity) (Real.log_natCast_nonneg p))

theorem sum_wp_log (S : Finset ℕ) {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b)
    (hS : (plus a b).primeFactors ⊆ S) :
    ∑ p ∈ S, (wp p a b : ℝ) * L p = Real.log (plus a b : ℝ) :=
  sum_vp_log_of_subset S _ hS

theorem wp_log_le {p a b : ℕ} (_hp : p.Prime) (_ha : 0 < a) (_hb : 0 < b) :
    (wp p a b : ℝ) * L p ≤ Real.log (plus a b : ℝ) := by
  simpa only [Finset.sum_singleton, wp] using sum_vp_log_le {p} (plus a b)

theorem wm_log_le {p a b : ℕ} (_hp : p.Prime) (_ha : 0 < a) (_hb : 0 < b) (_hab : a ≠ b) :
    (wm p a b : ℝ) * L p ≤ Real.log (minus a b : ℝ) := by
  simpa only [Finset.sum_singleton, wm] using sum_vp_log_le {p} (minus a b)

theorem sum_W_neg (A S : Finset ℕ)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (plus a b).primeFactors ⊆ S)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hpa : 0 < a) (hpb : 0 < b) (hne : a ≠ b) :
    (∑ p ∈ S, W p a b) < 0 := by
  have H₁ : ∑ p ∈ S, (wm p a b : ℝ) * L p ≤ Real.log (minus a b : ℝ) :=
    sum_vp_log_le S _
  have H₂ := sum_wp_log S hpa hpb (hS a ha b hb hne)
  have H₃ : Real.log (minus a b : ℝ) < Real.log (plus a b : ℝ) :=
    Real.log_lt_log (Nat.cast_pos.mpr (minus_pos hpa hpb hne)) (Nat.cast_lt.mpr (minus_lt_plus hpa hpb))
  simpa only [W, sub_mul, Finset.sum_sub_distrib, sub_neg] using show
    (∑ p ∈ S, (wm p a b : ℝ) * L p) < ∑ p ∈ S, (wp p a b : ℝ) * L p by linarith

end E126
