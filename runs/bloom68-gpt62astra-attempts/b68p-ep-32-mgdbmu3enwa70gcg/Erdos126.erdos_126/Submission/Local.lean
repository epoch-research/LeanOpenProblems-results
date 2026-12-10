import Submission.Labels

/-! # Local kernel estimates

Counting prime-power levels gives an exact off-diagonal identity and a lower
bound for pairs whose tags are both opposite to a fixed tag through level `k`.
-/

namespace Erdos126

/-- A valuation `v ≤ L` contributes exactly `v` positive levels up to `L`. -/
private theorem sum_levels {v L : ℕ} (hv : v ≤ L) :
    (∑ i ∈ Finset.range L, if i + 1 ≤ v then (1 : ℝ) else 0) = v := by
  have hf : (Finset.range L).filter (fun i => i + 1 ≤ v) = Finset.range v := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_boole, hf, Finset.card_range]

theorem kern_offDiag {H p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hH : redSum a b ≤ H) :
    kern H p a b = ((redGap a b).factorization p : ℝ) - ((redSum a b).factorization p : ℝ) := by
  have bound {n : ℕ} (hn : 0 < n) (hnH : n ≤ H) : n.factorization p ≤ Nat.log p H :=
    Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hn.ne').trans hnH)
  have hgs := redGap_le a b
  have hG := bound (redGap_pos hab) (hgs.trans hH)
  have hS := bound ((redGap_pos hab).trans_le hgs) hH
  simp_rw [kern, kern1, tag_eq_iff hp (Nat.succ_pos _) ha hb hab,
    tag_opp_iff hp (Nat.succ_pos _) ha hb, Finset.sum_sub_distrib, sum_levels hG, sum_levels hS]

theorem kern_class {H p k e a b : ℕ} (hp : p.Prime) (he : 0 < e) (ha : 0 < a) (hb : 0 < b)
    (hk0 : delta p < k) (hkH : k ≤ Nat.log p H)
    (hka : k ≤ (redSum e a).factorization p) (hkb : k ≤ (redSum e b).factorization p) :
    ((k - delta p : ℕ) : ℝ) ≤ kern H p a b := by
  have same {j : ℕ} (hj : 0 < j) (hjk : j ≤ k) : tag p j a = tag p j b := by
    have hea := (tag_opp_iff hp hj he ha).2 (hjk.trans hka)
    have heb := (tag_opp_iff hp hj he hb).2 (hjk.trans hkb)
    simpa using congrArg flipTag (hea.symm.trans heb)
  -- If a higher opposite level existed, the tags would already be opposite at
  -- `delta p + 1`. There they are equal, but no tag can be its own opposite.
  have opp_bound : (redSum a b).factorization p ≤ delta p := by
    by_contra! ht
    have hj := Nat.succ_pos (delta p)
    have hop := (tag_opp_iff hp hj ha hb).2 ht
    have hself := (tag_opp_iff hp hj hb hb).1 ((same hj hk0).symm.trans hop)
    simp [redSum_self hb, delta] at hself
  -- Count all opposite levels exactly, and retain the first `k` equal levels.
  simp_rw [kern, kern1, tag_opp_iff hp (Nat.succ_pos _) ha hb, Finset.sum_sub_distrib,
    sum_levels (opp_bound.trans (hk0.le.trans hkH)), Nat.cast_sub hk0.le]
  refine sub_le_sub ?_ (Nat.cast_le.mpr opp_bound)
  rw [← sum_levels hkH]
  apply Finset.sum_le_sum
  intro i _
  by_cases hjk : i + 1 ≤ k
  · simp [hjk, same (Nat.succ_pos i) hjk]
  · rw [if_neg hjk]
    exact ite_nonneg zero_le_one le_rfl

theorem kern_diag_le (H p a : ℕ) : kern H p a a ≤ (Nat.log p H : ℝ) := by
  calc
    kern H p a a ≤ ∑ _i ∈ Finset.range (Nat.log p H), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [kern1, if_true, sub_le_self_iff]
      exact ite_nonneg zero_le_one le_rfl
    _ = _ := by simp

end Erdos126
