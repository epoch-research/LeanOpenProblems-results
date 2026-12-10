import Submission.Defs

/-! ## Local tests for divisibility of primitive pair sums and differences -/

namespace Erdos126

noncomputable def residueKey (p e a : ℕ) : ℕ × ZMod (p ^ e) :=
  (a.factorization p, ((a / p ^ a.factorization p : ℕ) : ZMod (p ^ e)))

def oppKey {k : ℕ} (x : ℕ × ZMod k) : ℕ × ZMod k := (x.1, - x.2)

/-- When `x` and `y` are the coprime reduced vertices, a congruence up to a unit
forces both vertices to be prime to `p`. Restoring the common factor `g` adds
the same valuation and multiplies both residues by the same unit. -/
private theorem reduced_cast_iff_key {p e g x y : ℕ} (hp : p.Prime) (he : 0 < e)
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.Coprime y) (u : (ZMod (p ^ e))ˣ) :
    (x : ZMod (p ^ e)) = u * (y : ZMod (p ^ e)) ↔
      (residueKey p e (x * g)).1 = (residueKey p e (y * g)).1 ∧
      (residueKey p e (x * g)).2 = u * (residueKey p e (y * g)).2 := by
  have hgUnit : IsUnit ((ordCompl[p] g : ℕ) : ZMod (p ^ e)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).2 (Nat.not_dvd_ordCompl hp hg)
  change _ ↔ (x * g).factorization p = (y * g).factorization p ∧
    ((ordCompl[p] (x * g) : ℕ) : ZMod (p ^ e)) = ↑u * ↑(ordCompl[p] (y * g))
  rw [Nat.ordCompl_mul x g p, Nat.ordCompl_mul y g p]
  simp only [Nat.cast_mul, ← mul_assoc, hgUnit.mul_left_inj,
    Nat.factorization_mul hx hg, Nat.factorization_mul hy hg, Finsupp.add_apply, Nat.add_left_inj]
  have hz : x.factorization p = 0 ∨ y.factorization p = 0 := by
    by_cases hpx : p ∣ x
    · exact Or.inr (Nat.factorization_eq_zero_of_not_dvd
        (fun hpy => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpx hpy hxy))
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hpx)
  have unit_iff (n : ℕ) (hn : n ≠ 0) : n.factorization p = 0 ↔ IsUnit (n : ZMod (p ^ e)) := by
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp he, hp.dvd_iff_one_le_factorization hn]
    omega
  constructor
  · intro h
    have hz' : x.factorization p = 0 ↔ y.factorization p = 0 := by
      rw [unit_iff x hx, unit_iff y hy, h, Units.isUnit_units_mul]
    obtain ⟨hx₀, hy₀⟩ : x.factorization p = 0 ∧ y.factorization p = 0 := by omega
    simpa [hx₀, hy₀] using h
  · rintro ⟨hw, h⟩
    obtain ⟨hx₀, hy₀⟩ : x.factorization p = 0 ∧ y.factorization p = 0 := by omega
    simpa [hx₀, hy₀] using h

private theorem dvd_dist_iff_cast_eq (n x y : ℕ) :
    n ∣ Nat.dist x y ↔ (x : ZMod n) = y := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h, ZMod.natCast_eq_natCast_iff]
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff]
    exact eq_comm

theorem sum_level_iff {a b p e : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hp : p.Prime) (he : 0 < e) :
    e ≤ (primSum a b).factorization p ↔ residueKey p e a = oppKey (residueKey p e b) := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hx := Nat.pos_of_mul_pos_right ha
  have hy := Nat.pos_of_mul_pos_right hb
  have hsum : primSum (x * g) (y * g) = x + y := by
    rw [primSum, ← Nat.add_mul, Nat.gcd_mul_right, hxy.gcd_eq_one, one_mul, Nat.mul_div_cancel _ hg]
  rw [hsum, ← hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hx y).ne',
    ← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg]
  simpa only [Prod.ext_iff, oppKey, Units.val_neg, Units.val_one, neg_one_mul] using
    reduced_cast_iff_key hp he hg.ne' hx.ne' hy.ne' hxy (-1)

theorem diff_level_iff {a b p e : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hp : p.Prime) (he : 0 < e) :
    e ≤ (primDiff a b).factorization p ↔ residueKey p e a = residueKey p e b := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hne : x ≠ y := fun h => hab (congrArg (· * g) h)
  have hdiff : primDiff (x * g) (y * g) = Nat.dist x y := by
    rw [primDiff, Nat.dist_mul_right, Nat.gcd_mul_right, hxy.gcd_eq_one, one_mul,
      Nat.mul_div_cancel _ hg]
  rw [hdiff, ← hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne', dvd_dist_iff_cast_eq]
  simpa only [Prod.ext_iff, Units.val_one, one_mul] using
    reduced_cast_iff_key hp he hg.ne' (left_ne_zero_of_mul ha.ne') (left_ne_zero_of_mul hb.ne') hxy 1

/-- Above the valuation of `2`, a unit cannot be its own negative. Thus the
primitive sum and difference of a pair cannot both reach that level. -/
private theorem sum_le_two_of_diff_gt {b c p : ℕ} (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c)
    (hp : p.Prime) (hd : (2 : ℕ).factorization p < (primDiff b c).factorization p) :
    (primSum b c).factorization p ≤ (2 : ℕ).factorization p := by
  by_contra! hs
  let k := (2 : ℕ).factorization p + 1
  have hk : 0 < k := Nat.succ_pos _
  have hsame := (diff_level_iff hb hc hbc hp hk).1 hd
  have hopp := (sum_level_iff hb hc hbc hp hk).1 hs
  have hneg : (residueKey p k c).2 = -(residueKey p k c).2 :=
    congrArg Prod.snd (hsame.symm.trans hopp)
  have hunit : IsUnit (residueKey p k c).2 :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).2 (Nat.not_dvd_ordCompl hp hc.ne')
  have htwo : (2 : ZMod (p ^ k)) = 0 := by
    apply hunit.mul_right_cancel
    rw [zero_mul, two_mul, add_eq_zero_iff_eq_neg]
    exact hneg
  have hdvd := (ZMod.natCast_eq_zero_iff 2 (p ^ k)).1 (by simpa only [Nat.cast_ofNat] using htwo)
  exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization (by decide : 2 ≠ 0)).1 hdvd)

theorem star_pair {a b c p : ℕ} {t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hp : p.Prime) (ht : 0 < t)
    (hb' : t ≤ mass p a b) (hc' : t ≤ mass p a c) : score p b c ≤ -t := by
  let q := (2 : ℕ).factorization p
  let e := min ((primSum a b).factorization p) ((primSum a c).factorization p)
  have ht' : t ≤ ((e - q : ℕ) : ℝ) * Real.log p := by
    rcases le_total ((primSum a b).factorization p) ((primSum a c).factorization p) with h | h
    · simpa only [mass, e, q, min_eq_left h] using hb'
    · simpa only [mass, e, q, min_eq_right h] using hc'
  have hqe : q < e := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul] at ht'
    exact ht.not_ge ht'
  have he : 0 < e := lt_of_le_of_lt (Nat.zero_le q) hqe
  have hbKey := (sum_level_iff ha hb hab hp he).1 (min_le_left _ _)
  have hcKey := (sum_level_iff ha hc hac hp he).1 (min_le_right _ _)
  have hd : e ≤ (primDiff b c).factorization p := (diff_level_iff hb hc hbc hp he).2 (by
    simpa only [oppKey, neg_neg] using congrArg oppKey (hbKey.symm.trans hcKey))
  have hs : (primSum b c).factorization p ≤ q := sum_le_two_of_diff_gt hb hc hbc hp (hqe.trans_le hd)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [Nat.cast_sub hqe.le] at ht'
  calc
    score p b c ≤ ((q : ℝ) - (e : ℝ)) * Real.log p :=
      mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast hs) (by exact_mod_cast hd)) hlog
    _ = -(((e : ℝ) - (q : ℝ)) * Real.log p) := by rw [← neg_mul, neg_sub]
    _ ≤ -t := neg_le_neg ht'

end Erdos126
