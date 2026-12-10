import FormalConjecturesUtil

/-! An opposite residue class gives a positive valuation surplus between its members. -/

namespace Erdos126

/-- For two members of the same deep residue class `-a` modulo `p^k`, their
absolute difference is divisible by `p^k`, whereas their sum has exactly the
same valuation as `2a`. -/
theorem bucket_boost31 {p k a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : b ≠ c) (hk : (2*a).factorization p < k)
    (h₁ : p^k ∣ a + b) (h₂ : p^k ∣ a + c) :
    k ≤ (Nat.dist b c).factorization p ∧ (b+c).factorization p = (2*a).factorization p := by
  constructor
  · apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp
    rcases le_total b c with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₂ h₁
    · rw [Nat.dist_eq_sub_of_le_right h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₁ h₂
  · have ha' : 2*a ≠ 0 := by positivity
    have hbc' : b+c ≠ 0 := by positivity
    have hsum : p^k ∣ 2*a + (b+c) := by
      simpa only [show 2*a + (b+c) = (a+b)+(a+c) by ring] using dvd_add h₁ h₂
    have hiff (j : ℕ) (hj : j ≤ k) : j ≤ (b+c).factorization p ↔ j ≤ (2*a).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hbc', ← hp.pow_dvd_iff_le_factorization ha']
      have hd := (pow_dvd_pow p hj).trans hsum
      exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hd, fun h => (Nat.dvd_add_iff_right h).mpr hd⟩
    have hlo := (hiff _ hk.le).2 le_rfl
    have hhi := (hiff ((2*a).factorization p + 1) hk).not.mpr (Nat.not_succ_le_self _)
    omega

/-- Raw signed logarithmic gain of any off-diagonal pair in the same bucket. -/
theorem bucket_boost_log31 {p k a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : b ≠ c) (hk : (2*a).factorization p < k)
    (h₁ : p^k ∣ a + b) (h₂ : p^k ∣ a + c) :
    (k - (2*a).factorization p : ℕ) * Real.log p ≤
      (((Nat.dist b c).factorization p : ℝ) - (b+c).factorization p) * Real.log p := by
  obtain ⟨hd, hs⟩ := bucket_boost31 hp ha hb hne hk h₁ h₂
  rw [hs, Nat.cast_sub hk.le]
  gcongr

/-- Pairwise form: two vertices with the same large opposition witness against
an anchor have a positive logarithmic surplus against one another. -/
theorem opp_trans31 {p a b c : ℕ} {T : ℝ}
    (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ c)
    (hT : 0 < T)
    (h₁ : T ≤ ((a+b).factorization p - (2*a).factorization p : ℕ) * Real.log p)
    (h₂ : T ≤ ((a+c).factorization p - (2*a).factorization p : ℕ) * Real.log p) :
    T ≤ (((Nat.dist b c).factorization p : ℝ) - (b+c).factorization p) * Real.log p := by
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  have hk' : T ≤ (k - (2*a).factorization p : ℕ) * Real.log p := by
    dsimp only [k]
    rcases le_total ((a+b).factorization p) ((a+c).factorization p) with h|h
    · simpa only [min_eq_left h] using h₁
    · simpa only [min_eq_right h] using h₂
  have hk : (2*a).factorization p < k := by
    by_contra! h
    simp only [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul] at hk'
    exact (not_lt_of_ge hk') hT
  refine hk'.trans (bucket_boost_log31 hp ha hb hne hk ?_ ?_)
  · exact (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _)
  · exact (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _)

end Erdos126
