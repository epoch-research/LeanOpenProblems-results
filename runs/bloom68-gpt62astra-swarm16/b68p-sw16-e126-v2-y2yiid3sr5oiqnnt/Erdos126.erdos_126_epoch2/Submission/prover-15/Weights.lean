import Submission.PolyBase

/-! # Logarithmic prime power weights and valuation cutoffs -/

namespace Erdos126.Poly
open Finset

lemma wt_nonneg (p n : ℕ) : 0 ≤ wt p n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

lemma sum_wt_eq (S : Finset ℕ) (n : ℕ) (_hn : 0 < n) (h : n.primeFactors ⊆ S) :
    ∑ p ∈ S, wt p n = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  change ∑ p ∈ S, wt p n = ∑ p ∈ n.primeFactors, wt p n
  apply (Finset.sum_subset h ?_).symm
  intro p hp hpn
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpn
  simp [wt, hz]

lemma sum_wt_le (S : Finset ℕ) (n : ℕ) (hn : 0 < n) : ∑ p ∈ S, wt p n ≤ Real.log n := by
  rw [← sum_wt_eq (S ∪ n.primeFactors) n hn (by simp)]
  apply Finset.sum_le_sum_of_subset_of_nonneg (by simp)
  exact fun p _ _ => wt_nonneg p n

lemma factor_le_cut (p M n : ℕ) (hp : p.Prime) (hn : 0 < n) (hm : n ≤ 2*M) :
    n.factorization p ≤ cut p M := by
  exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn
    ((hp.pow_dvd_iff_le_factorization hn.ne').2 (le_refl (n.factorization p)))).trans hm)

lemma dvdlevel_eq (p M n : ℕ) (hp : p.Prime) (hn : 0 < n) (hm : n ≤ 2*M) :
    (∑ i ∈ Finset.range (cut p M), if p^(i+1) ∣ n then (1:ℝ) else 0) * Real.log p = wt p n := by
  have hcut := factor_le_cut p M n hp hn hm
  have hfilter : (range (cut p M)).filter (fun i => p^(i+1) ∣ n) = range (n.factorization p) := by
    ext i
    simp only [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hn.ne']
    omega
  simp only [Finset.sum_boole, hfilter, card_range, wt]

lemma cut_mul_log_le (p M : ℕ) (hp : p.Prime) (hm : 0 < M) :
    (cut p M : ℝ) * Real.log p ≤ ht M := by
  have hpow : p ^ (cut p M) ≤ 2*M := Nat.pow_log_le_self p (by positivity)
  have hreal : (p : ℝ) ^ cut p M ≤ (2*M : ℕ) := by exact_mod_cast hpow
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  simpa [Real.log_pow, ht] using Real.log_le_log (pow_pos hp0 _) hreal
end Erdos126.Poly
