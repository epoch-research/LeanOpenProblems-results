import Submission.Defs

/-! # Logarithmic weights of prime factors -/

namespace Erdos126.Smooth

private theorem sum_weight_eq_log {P : Finset ℕ} {n : ℕ} (hP : n.primeFactors ⊆ P) :
    (∑ p ∈ P, (n.factorization p : ℝ) * Real.log (p : ℝ)) = Real.log (n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (Finsupp.sum_of_support_subset n.factorization hP
    (fun p k ↦ (k : ℝ) * Real.log (p : ℝ)) (by simp)).symm

theorem weighted_sub_le {P : Finset ℕ} {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hds : d ≤ s) (hP : s.primeFactors ⊆ P) :
    (∑ p ∈ P, ((d.factorization p : ℝ) - (s.factorization p : ℝ)) * Real.log (p : ℝ)) ≤ 0 := by
  have hdP : (∑ p ∈ P, (d.factorization p : ℝ) * Real.log (p : ℝ)) ≤ Real.log d := calc
    _ ≤ ∑ p ∈ P ∪ d.primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = Real.log d := sum_weight_eq_log Finset.subset_union_right
  simp only [sub_mul, Finset.sum_sub_distrib, sub_nonpos, sum_weight_eq_log hP]
  exact hdP.trans ((Real.log_le_log_iff (by exact_mod_cast hd) (by exact_mod_cast hs)).2
    (by exact_mod_cast hds))

theorem deep_prime {P : Finset ℕ} {s : ℕ} {t : ℝ} (hs : 0 < s)
    (hP : s.primeFactors ⊆ P) (ht : 0 < t) (hlog : t ≤ Real.log (s : ℝ) - Real.log 2) :
    ∃ p ∈ P, t ≤ (P.card : ℝ) * (((s.factorization p - eps p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
  have hne : P.Nonempty := by
    refine Finset.Nonempty.mono hP (Nat.nonempty_primeFactors.mpr ?_)
    have h2s : (2 : ℝ) < s :=
      (Real.log_lt_log_iff (by norm_num) (by exact_mod_cast hs)).mp (by linarith)
    exact_mod_cast (show (1 : ℝ) < s by linarith)
  let w (p : ℕ) : ℝ := ((s.factorization p - eps p : ℕ) : ℝ) * Real.log (p : ℝ)
  have hpoint (p : ℕ) : (s.factorization p : ℝ) * Real.log p ≤
      w p + (if p = 2 then Real.log 2 else 0) := by
    have hk : (s.factorization p : ℝ) ≤ ((s.factorization p - eps p : ℕ) : ℝ) + (eps p : ℝ) := by
      exact_mod_cast (le_tsub_add : s.factorization p ≤ s.factorization p - eps p + eps p)
    calc
      _ ≤ (((s.factorization p - eps p : ℕ) : ℝ) + (eps p : ℝ)) * Real.log p :=
        mul_le_mul_of_nonneg_right hk (Real.log_natCast_nonneg p)
      _ = _ := by by_cases hp : p = 2 <;> simp [w, eps, hp, add_mul]
  have hcost : (∑ p ∈ P, if p = 2 then Real.log 2 else 0) ≤ Real.log 2 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> first | exact le_rfl | exact Real.log_nonneg (by norm_num)
  have hweight : Real.log s ≤ (∑ p ∈ P, w p) + Real.log 2 := calc
    _ = ∑ p ∈ P, (s.factorization p : ℝ) * Real.log p := (sum_weight_eq_log hP).symm
    _ ≤ ∑ p ∈ P, (w p + (if p = 2 then Real.log 2 else 0)) :=
      Finset.sum_le_sum fun p _ ↦ hpoint p
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl hcost
  obtain ⟨p, hp, hmax⟩ := P.exists_max_image w hne
  refine ⟨p, hp, (show t ≤ ∑ q ∈ P, w q by linarith).trans ?_⟩
  simpa only [nsmul_eq_mul] using P.sum_le_card_nsmul w (w p) hmax

theorem depth_le {p v H : ℕ} (hp : p.Prime) (hv : 0 < v) (hle : v ≤ 2 * H) :
    v.factorization p ≤ Nat.log p (2 * H) :=
  Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hv.ne').trans hle)

theorem depth_weight_le {p H : ℕ} (hp : p.Prime) (hH : 2 ≤ H) :
    ((Nat.log p (2 * H) : ℕ) : ℝ) * Real.log (p : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have hpow : p ^ Nat.log p (2 * H) ≤ H ^ 2 :=
    (Nat.pow_log_le_self p (by omega : 2 * H ≠ 0)).trans
      (by simpa only [sq] using Nat.mul_le_mul_right H hH)
  calc
    _ = Real.log ((p : ℝ) ^ Nat.log p (2 * H)) := (Real.log_pow _ _).symm
    _ ≤ Real.log ((H : ℝ) ^ 2) :=
      Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast hpow)
    _ = _ := by simp [Real.log_pow]

end Erdos126.Smooth
