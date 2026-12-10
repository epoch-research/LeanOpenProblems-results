import FormalConjecturesUtil

/-! # A local prime-valuation bound for Erdős problem 126 -/

namespace Erdos126

/-- Two sums with the same summand and positive valuation excess force at least that
excess in the valuation of the distance relative to that of the sum. -/
theorem classcap_local {a b c p : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) (hp : p.Prime) {t : ℝ} (ht : 0 < t)
    (hb' : t ≤ max 0 (((a+b).factorization p : ℝ) * Real.log p -
      ((2*a).factorization p : ℝ) * Real.log p))
    (hc' : t ≤ max 0 (((a+c).factorization p : ℝ) * Real.log p -
      ((2*a).factorization p : ℝ) * Real.log p)) :
    t ≤ (((Nat.dist b c).factorization p : ℝ) - ((b+c).factorization p : ℝ)) * Real.log p := by
  let k := min ((a + b).factorization p) ((a + c).factorization p)
  let r := (2 * a).factorization p
  have htk : t ≤ ((k : ℝ) - r) * Real.log p := by
    rcases le_total ((a + b).factorization p) ((a + c).factorization p) with h | h
    · simpa only [k, min_eq_left h, r, sub_mul] using (le_max_iff.mp hb').resolve_left ht.not_ge
    · simpa only [k, min_eq_right h, r, sub_mul] using (le_max_iff.mp hc').resolve_left ht.not_ge
  have hlog := Real.log_natCast_nonneg p
  have hrk : r < k := by
    exact_mod_cast sub_pos.mp (pos_of_mul_pos_left (ht.trans_le htk) hlog)
  have hkb : p ^ k ∣ a + b := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _)
  have hkc : p ^ k ∣ a + c := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _)
  have hdist : k ≤ (Nat.dist b c).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hbc).ne').1
    rw [← Nat.dist_add_add_left a b c, Nat.dist]
    exact dvd_add (Nat.dvd_sub hkb hkc) (Nat.dvd_sub hkc hkb)
  have hsum : p ^ k ∣ 2 * a + (b + c) := by
    rw [show 2 * a + (b + c) = (a + b) + (a + c) by omega]
    exact dvd_add hkb hkc
  -- At levels r and r+1 the two summands of 2*a + (b+c) have the same divisibility.
  have hval : (b + c).factorization p = r := by
    have h2a : 2 * a ≠ 0 := by omega
    have hs0 : b + c ≠ 0 := by omega
    apply le_antisymm
    · by_contra! h
      have hd : p ^ (r + 1) ∣ b + c := (hp.pow_dvd_iff_le_factorization hs0).2 h
      have hd' : p ^ (r + 1) ∣ 2 * a :=
        (Nat.dvd_add_left hd).1 ((pow_dvd_pow p hrk).trans hsum)
      exact Nat.pow_succ_factorization_not_dvd h2a hp hd'
    · have hd : p ^ r ∣ 2 * a := (hp.pow_dvd_iff_le_factorization h2a).2 le_rfl
      exact (hp.pow_dvd_iff_le_factorization hs0).1
        ((Nat.dvd_add_right hd).1 ((pow_dvd_pow p hrk.le).trans hsum))
  rw [hval]
  exact htk.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hdist) _) hlog)

end Erdos126
