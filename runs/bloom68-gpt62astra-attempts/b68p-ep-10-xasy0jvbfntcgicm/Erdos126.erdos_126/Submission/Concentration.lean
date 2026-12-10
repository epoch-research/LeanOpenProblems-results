import Submission.Levels

/-! # Negative energy between two neighbours at a common sum level -/

namespace Erdos126

/-- Doubling a `p`-unit reaches at most level `delta p`. -/
private theorem not_dvd_double_unit {p u : ℕ} (hp : p.Prime) (hu : p.Coprime u) :
    ¬ p ^ (delta p + 1) ∣ 2 * u := by
  intro h
  have htwo : p ^ (delta p + 1) ∣ 2 := (hu.pow_left _).dvd_mul_right.mp h
  by_cases hp2 : p = 2
  · subst p
    norm_num [delta] at htwo
  · apply hp2
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by simpa [delta, hp2] using htwo)

/-- Two sufficiently strong sum neighbours of `a` have negative mutual energy. -/
theorem energy_neighbours {p a b c : ℕ} {W : ℝ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hbc : b ≠ c) (hW : 0 < W)
    (hbW : W ≤ (((rsum a b).factorization p : ℝ) - (delta p : ℝ)) * Real.log p)
    (hcW : W ≤ (((rsum a c).factorization p : ℝ) - (delta p : ℝ)) * Real.log p) :
    energy p b c ≤ -W := by
  let k := min ((rsum a b).factorization p) ((rsum a c).factorization p)
  have hkW : W ≤ ((k : ℝ) - (delta p : ℝ)) * Real.log p := by
    rcases le_total ((rsum a b).factorization p) ((rsum a c).factorization p) with h | h
    · simpa only [k, min_eq_left h] using hbW
    · simpa only [k, min_eq_right h] using hcW
  have hlog := Real.log_natCast_nonneg p
  have hδ : delta p < k := by
    exact_mod_cast sub_pos.mp (pos_of_mul_pos_left (hW.trans_le hkW) hlog)
  have hk : 0 < k := (Nat.zero_le _).trans_lt hδ
  obtain ⟨hab, huab⟩ := (sum_level_iff hp hk ha hb).mp (min_le_left _ _)
  obtain ⟨hac, huac⟩ := (sum_level_iff hp hk ha hc).mp (min_le_right _ _)
  -- Both units are opposite the unit of a, so their distance vanishes modulo p^k.
  have hd : k ≤ (rdiff b c).factorization p := by
    refine (diff_level_iff hp hk hb hc hbc).mpr ⟨hab.symm.trans hac, ?_⟩
    rw [← Nat.dist_add_add_left (ordCompl[p] a) (ordCompl[p] b) (ordCompl[p] c), Nat.dist]
    exact Nat.dvd_add (Nat.dvd_sub huab huac) (Nat.dvd_sub huac huab)
  have hs : (rsum b c).factorization p ≤ delta p := by
    by_contra! h
    have hubc := ((sum_level_iff hp (Nat.succ_pos (delta p)) hb hc).mp (Nat.succ_le_of_lt h)).2
    have hq : p ^ (delta p + 1) ∣ p ^ k := Nat.pow_dvd_pow p (Nat.succ_le_of_lt hδ)
    -- Adding the ab and bc sums and canceling the ac sum leaves twice the unit of b.
    apply not_dvd_double_unit hp (Nat.coprime_ordCompl hp hb.ne')
    apply (Nat.dvd_add_right (hq.trans huac)).mp
    simpa only [two_mul, add_assoc, add_comm, add_left_comm] using Nat.dvd_add (hq.trans huab) hubc
  calc
    energy p b c ≤ ((delta p : ℝ) - k) * Real.log p :=
      mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast hs) (by exact_mod_cast hd)) hlog
    _ = -(((k : ℝ) - (delta p : ℝ)) * Real.log p) := by ring
    _ ≤ -W := neg_le_neg hkW

end Erdos126
