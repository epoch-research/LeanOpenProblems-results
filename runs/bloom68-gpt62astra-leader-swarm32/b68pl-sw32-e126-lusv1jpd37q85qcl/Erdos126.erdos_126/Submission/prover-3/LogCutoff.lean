import FormalConjecturesUtil
/-! Prime-power cutoff. -/
namespace Erdos126
theorem fact_le_cutoff {p n M : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n ≤ M) :
    n.factorization p ≤ Nat.log p M :=
  Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hn.ne').trans h)
theorem cutoff_weight_le {p M : ℕ} (hp : p.Prime) (hM : 0 < M) :
    (Nat.log p M : ℝ) * Real.log p ≤ Real.log M := by
  rw [← Real.log_pow]
  apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _)
  exact_mod_cast Nat.pow_log_le_self p hM.ne'
theorem cutoff_level_count {p n M : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n ≤ M) :
    ((Finset.range (Nat.log p M)).filter (fun t => p^(t+1) ∣ n)).card = n.factorization p := by
  suffices (Finset.range (Nat.log p M)).filter (fun t => p^(t+1) ∣ n) = Finset.range (n.factorization p) by rw [this, Finset.card_range]
  ext t
  simp [hp.pow_dvd_iff_le_factorization hn.ne']
  have := fact_le_cutoff hp hn h
  omega
theorem cutoff_level_sum {p n M : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n ≤ M) :
    (∑ t ∈ Finset.range (Nat.log p M), if p^(t+1) ∣ n then (1 : ℝ) else 0) = n.factorization p := by
  classical
  simpa [Finset.sum_boole] using congrArg (fun k : ℕ => (k : ℝ)) (cutoff_level_count hp hn h)
end Erdos126
