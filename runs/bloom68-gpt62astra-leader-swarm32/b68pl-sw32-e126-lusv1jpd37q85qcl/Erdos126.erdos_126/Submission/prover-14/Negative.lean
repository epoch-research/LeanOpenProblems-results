import Submission.DiffBounds
import Submission.FactorWeights

namespace Erdos126

theorem sum_kern_lt_zero_of_subset {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hS : (nsum a b).primeFactors ⊆ S) :
    (∑ p ∈ S, kern p a b) < 0 := by
  simp only [kern, sub_mul, Finset.sum_sub_distrib, sum_factor_log_eq S (nsum a b) hS,
    sub_neg]
  refine (sum_factor_log_le S (ndiff a b)).trans_lt (Real.log_lt_log ?_ ?_)
  · exact_mod_cast (ndiff_pos_of_ne ha hab)
  · exact_mod_cast (ndiff_lt_nsum ha hb)

theorem sum_kern_le_zero_of_subset {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hS : (nsum a b).primeFactors ⊆ S) :
    (∑ p ∈ S, kern p a b) ≤ 0 :=
  (sum_kern_lt_zero_of_subset ha hb hab hS).le

end Erdos126
