import Submission.PolyBase

/-! # Valuation bounds at the cutoff `log_p(2M)`

For positive `n ≤ 2M` the sum of the divisibility indicators over the
chosen finite range counts all valuations of `n` at `p`.
-/

namespace Erdos126.Poly

open Finset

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
