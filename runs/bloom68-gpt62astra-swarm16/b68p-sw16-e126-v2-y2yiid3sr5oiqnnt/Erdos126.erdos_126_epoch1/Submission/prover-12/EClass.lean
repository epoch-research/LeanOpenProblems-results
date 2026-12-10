import Submission.EVal

/-! Two points that are both close to the negative of the same anchor at a prime
are close to one another there, and cannot at the same time be nearly antipodal. -/

namespace E126

private theorem unitPart_ne_neg {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    let d : ℕ := if p = 2 then 1 else 0
    (unitPart p a : ZMod (p^(d+1))) ≠ -(unitPart p a : ZMod (p^(d+1))) := by
  dsimp only
  let d : ℕ := if p = 2 then 1 else 0
  intro h
  have hz : ((2 * unitPart p a : ℕ) : ZMod (p^(d+1))) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, two_mul, Nat.cast_add] using eq_neg_iff_add_eq_zero.mp h
  have hd := (ZMod.natCast_eq_zero_iff _ _).1 hz
  have hcop : Nat.Coprime (p^(d + 1)) (unitPart p a) :=
    Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 (not_dvd_unitPart hp ha))
  have hdiv : p^(d+1) ∣ 2 := hcop.dvd_of_dvd_mul_right hd
  by_cases htwo : p = 2
  · subst p; norm_num [d] at hdiv
  · simp only [d, if_neg htwo, zero_add, pow_one] at hdiv
    exact (Nat.dvd_prime Nat.prime_two).1 hdiv |>.elim (fun h' => hp.ne_one h') htwo

/-- A common antipodal cluster at a prime gives a uniformly positive kernel
between its distinct members. -/
theorem W_ge_of_near {p a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : a ≠ b) {t : ℝ} (ht : 0 < t)
    (h1 : t ≤ ((wp p a c : ℝ) - (if p=2 then 1 else 0)) * L p)
    (h2 : t ≤ ((wp p b c : ℝ) - (if p=2 then 1 else 0)) * L p) : t ≤ W p a b := by
  let d : ℕ := if p = 2 then 1 else 0
  have hdR : (d : ℝ) = (if p=2 then 1 else 0) := by split_ifs <;> simp [d, *]
  rw [← hdR] at h1 h2
  have hL : 0 < L p := Real.log_pos (by exact_mod_cast hp.one_lt)
  let k := min (wp p a c) (wp p b c)
  have hkt : t ≤ ((k:ℝ) - (d:ℝ)) * L p := by
    rcases le_total (wp p a c) (wp p b c) with h|h
    · simpa [k, min_eq_left h] using h1
    · simpa [k, min_eq_right h] using h2
  have hdkr : (d : ℝ) < k := sub_pos.mp (pos_of_mul_pos_left (ht.trans_le hkt) hL.le)
  have hdk : d < k := by exact_mod_cast hdkr
  have hkp : 0 < k := Nat.zero_le d |>.trans_lt hdk
  have h₁ := (wp_iff hp ha hc hkp).1 (min_le_left (wp p a c) (wp p b c))
  have h₂ := (wp_iff hp hb hc hkp).1 (min_le_right (wp p a c) (wp p b c))
  have hkm : k ≤ wm p a b := (wm_iff hp ha hb hab hkp).2
    ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  have hpd : wp p a b ≤ d := by
    by_contra! hlt
    have hneg := ((wp_iff hp ha hb (Nat.succ_pos d)).1 hlt).2
    have heq := ((wm_iff hp ha hb hab (Nat.succ_pos d)).1 (le_trans hdk hkm)).2
    exact unitPart_ne_neg hp ha (hneg.trans (congrArg Neg.neg heq.symm))
  exact hkt.trans (mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast hkm)
    (by exact_mod_cast hpd)) hL.le)

end E126
