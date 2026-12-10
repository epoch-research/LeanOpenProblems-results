import Submission.Defs

namespace Erdos126

/-- Compare valuations and compare unit residues up to the multiplier `s`. -/
private def TagRel {p e : ℕ} (s : ZMod (p ^ e)) (a b : ℕ) : Prop :=
  (tag p e a).1 = (tag p e b).1 ∧ (tag p e a).2 = s * (tag p e b).2

private theorem tag_snd_isUnit {p e x : ℕ} (hp : p.Prime) (he : 0 < e) (hx : x ≠ 0) :
    IsUnit (tag p e x).2 :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).2 (Nat.not_dvd_ordCompl hp hx)

/-- A common factor adds the same valuation and scales both residues by a unit. -/
private theorem tagRel_mul_left {p e g a b : ℕ} (hp : p.Prime) (he : 0 < e)
    (hg : g ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (s : ZMod (p ^ e)) :
    TagRel s (g * a) (g * b) ↔ TagRel s a b := by
  have hu : IsUnit ((ordCompl[p] g : ℕ) : ZMod (p ^ e)) := tag_snd_isUnit hp he hg
  simp only [TagRel, tag, Nat.ordCompl_mul, Nat.cast_mul]
  simp only [Nat.factorization_mul hg ha, Nat.factorization_mul hg hb, Finsupp.add_apply,
    Nat.add_left_cancel_iff]
  rw [mul_left_comm s, hu.mul_right_inj]

/-- In a coprime pair, if the residues agree up to a unit then both valuations vanish. -/
private theorem cast_eq_iff_tagRel_of_coprime {p e a b : ℕ} (hp : p.Prime) (he : 0 < e)
    (hc : a.Coprime b) (s : ZMod (p ^ e)) (hs : IsUnit s) :
    (a : ZMod (p ^ e)) = s * b ↔ TagRel s a b := by
  have hd : ¬ p ∣ a ∨ ¬ p ∣ b := by
    by_cases ha : p ∣ a
    · exact Or.inr (hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left ha))
    · exact Or.inl ha
  constructor
  · intro h
    have hu : IsUnit (a : ZMod (p ^ e)) ↔ IsUnit (b : ZMod (p ^ e)) := by
      rw [h, hs.mul_left_iff]
    simp only [ZMod.isUnit_natCast_iff_not_dvd_pow hp he] at hu
    have ha : ¬ p ∣ a := hd.elim id hu.mpr
    have hb : ¬ p ∣ b := hu.mp ha
    simpa [TagRel, tag, Nat.factorization_eq_zero_of_not_dvd ha,
      Nat.factorization_eq_zero_of_not_dvd hb] using h
  · rintro ⟨hv, h⟩
    change a.factorization p = b.factorization p at hv
    have ha : a.factorization p = 0 := hd.elim Nat.factorization_eq_zero_of_not_dvd
      (fun hb => hv.trans (Nat.factorization_eq_zero_of_not_dvd hb))
    simpa [tag, ha, hv.symm.trans ha] using h

private theorem reduced_cast_eq_iff_tagRel {p e x y : ℕ} (hp : p.Prime) (he : 0 < e)
    (hx : 0 < x) (hy : 0 < y) (s : ZMod (p ^ e)) (hs : IsUnit s) :
    ((x / x.gcd y : ℕ) : ZMod (p ^ e)) = s * (y / x.gcd y : ℕ) ↔ TagRel s x y := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have ha := Nat.div_gcd_pos_of_pos_left y hx
  have hb := Nat.div_gcd_pos_of_pos_right x hy
  refine (cast_eq_iff_tagRel_of_coprime hp he (Nat.coprime_div_gcd_div_gcd hg) s hs).trans ?_
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left x y),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)] using
    (tagRel_mul_left hp he hg.ne' ha.ne' hb.ne' s).symm

theorem rs_level {p e x y : ℕ} (hp : p.Prime) (he : 0 < e) (hx : 0 < x) (hy : 0 < y) :
    e ≤ (rs x y).factorization p ↔ tag p e x = opp (tag p e y) := by
  have hpos : 0 < rs x y := Nat.add_pos_left (Nat.div_gcd_pos_of_pos_left y hx) _
  rw [← hp.pow_dvd_iff_le_factorization hpos.ne', ← ZMod.natCast_eq_zero_iff,
    rs, Nat.cast_add, add_eq_zero_iff_eq_neg]
  simpa only [TagRel, neg_one_mul, Prod.ext_iff, opp] using
    (reduced_cast_eq_iff_tagRel hp he hx hy (-1) isUnit_neg_one)

private theorem dvd_dist_iff_cast_eq {q a b : ℕ} :
    q ∣ Nat.dist a b ↔ (a : ZMod q) = (b : ZMod q) := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff]
    exact eq_comm

theorem rd_level {p e x y : ℕ} (hp : p.Prime) (he : 0 < e) (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) : e ≤ (rd x y).factorization p ↔ tag p e x = tag p e y := by
  have hd : rd x y ≠ 0 := by
    intro hz
    apply hne
    have h := congrArg (· * x.gcd y) (Nat.eq_of_dist_eq_zero hz)
    simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left x y),
      Nat.div_mul_cancel (Nat.gcd_dvd_right x y)] using h
  rw [← hp.pow_dvd_iff_le_factorization hd, rd, dvd_dist_iff_cast_eq]
  simpa only [TagRel, one_mul, Prod.ext_iff] using
    (reduced_cast_eq_iff_tagRel hp he hx hy 1 isUnit_one)

/-- A tag can be its own opposite only if `p ^ k` divides `2`, since its residue is a unit. -/
private theorem le_delta_of_tag_eq_opp {p k x : ℕ} (hp : p.Prime) (hk : 0 < k) (hx : x ≠ 0)
    (h : tag p k x = opp (tag p k x)) : k ≤ delta p := by
  have hn : (tag p k x).2 = -(tag p k x).2 := congrArg Prod.snd h
  have hz : (2 : ZMod (p ^ k)) = 0 := by
    apply (tag_snd_isUnit hp hk hx).mul_left_inj.mp
    simpa only [two_mul, zero_mul] using eq_neg_iff_add_eq_zero.mp hn
  have hd : p ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp (by simpa only [Nat.cast_ofNat] using hz)
  simpa only [Nat.prime_two.factorization, Finsupp.single_apply, delta, eq_comm (a := 2) (b := p)]
    using (hp.pow_dvd_iff_le_factorization (by decide : 2 ≠ 0)).mp hd

theorem cluster_gap {p e x y : ℕ} (hp : p.Prime) (he : delta p < e) (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) (htg : tag p e x = tag p e y) :
    gap p x y ≤ -(((e : ℝ) - (delta p : ℝ)) * Real.log p) := by
  have hd := (rd_level hp (lt_of_le_of_lt (Nat.zero_le _) he) hx hy hne).mpr htg
  have hs : (rs x y).factorization p ≤ delta p := by
    by_contra! h
    have hk : 0 < delta p + 1 := Nat.zero_lt_succ _
    have ht := (rd_level hp hk hx hy hne).mp ((Nat.succ_le_of_lt he).trans hd)
    have ho := (rs_level hp hk hx hy).mp (Nat.succ_le_of_lt h)
    exact (Nat.lt_succ_self _).not_ge (le_delta_of_tag_eq_opp hp hk hy.ne' (ht.symm.trans ho))
  unfold gap mass
  rw [← sub_mul, ← neg_mul, neg_sub]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr hs) (Nat.cast_le.mpr hd))
    (Real.log_natCast_nonneg p)

end Erdos126
