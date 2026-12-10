import FormalConjecturesUtil

/-! An opposite residue class gives a positive valuation surplus between its members. -/
namespace Erdos126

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

theorem bucket_boost_log31 {p k a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : b ≠ c) (hk : (2*a).factorization p < k)
    (h₁ : p^k ∣ a + b) (h₂ : p^k ∣ a + c) :
    (k - (2*a).factorization p : ℕ) * Real.log p ≤
      (((Nat.dist b c).factorization p : ℝ) - (b+c).factorization p) * Real.log p := by
  obtain ⟨hd, hs⟩ := bucket_boost31 hp ha hb hne hk h₁ h₂
  rw [hs, Nat.cast_sub hk.le]
  gcongr
end Erdos126
