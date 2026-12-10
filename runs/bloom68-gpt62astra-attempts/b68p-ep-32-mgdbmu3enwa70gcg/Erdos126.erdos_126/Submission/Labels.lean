import Submission.Base

/-! # Tags and gcd-reduced congruences

A common factor acts on the two tag coordinates by adding its valuation and
multiplying by its unit part, respectively. After cancelling the gcd, comparison
of the tags up to a unit multiplier becomes a congruence of the reduced operands.
The multipliers `-1` and `1` detect the reduced sum and gap.
-/

namespace Erdos126

/-- A common factor shifts the valuation and scales the unit part of the tag. -/
private theorem tag_mul {p j x g : ℕ} (hx : x ≠ 0) (hg : g ≠ 0) :
    tag p j (x * g) = ((tag p j x).1 + (tag p j g).1, (tag p j x).2 * (tag p j g).2) := by
  unfold tag
  rw [Nat.ordCompl_mul, Nat.cast_mul, Nat.factorization_mul hx hg, Finsupp.add_apply]

/-- For coprime operands, a tag relation with unit multiplier `u` is just the
corresponding congruence. Indeed, in that congruence the two residues are units
simultaneously, and coprimality rules out divisibility of both operands by `p`. -/
private theorem tag_eq_scaled_iff_of_coprime {p j x y : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hxy : x.Coprime y) {u : ZMod (p ^ j)} (hu : IsUnit u) :
    tag p j x = ((tag p j y).1, u * (tag p j y).2) ↔ (x : ZMod (p ^ j)) = u * y := by
  constructor
  · intro h
    have hv : x.factorization p = y.factorization p := congrArg Prod.fst h
    have hr : ((ordCompl[p] x : ℕ) : ZMod (p ^ j)) = u * ((ordCompl[p] y : ℕ) : ZMod (p ^ j)) :=
      congrArg Prod.snd h
    calc
      (x : ZMod (p ^ j)) = ((ordProj[p] x * ordCompl[p] x : ℕ) : ZMod (p ^ j)) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]
      _ = u * y := by
        rw [Nat.cast_mul, hr, hv, mul_left_comm _ u, ← Nat.cast_mul,
          Nat.ordProj_mul_ordCompl_eq_self]
  · intro h
    have hdiv : p ∣ x ↔ p ∣ y := by
      apply not_iff_not.mp
      simp only [← ZMod.isUnit_natCast_iff_not_dvd_pow hp hj, h, IsUnit.mul_iff, hu, true_and]
    have hx : ¬ p ∣ x := fun hx => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hx (hdiv.mp hx) hxy
    have hy : ¬ p ∣ y := mt hdiv.mpr hx
    simpa [tag, Nat.factorization_eq_zero_of_not_dvd hx,
      Nat.factorization_eq_zero_of_not_dvd hy] using h

/-- Cancelling the gcd preserves a tag relation: its `ordCompl` is a unit, so
it cancels in the second coordinate just as its valuation cancels in the first. -/
private theorem tag_eq_scaled_iff_reduced {p j a b : ℕ} (hp : p.Prime) (hj : 0 < j)
    (ha : 0 < a) (hb : 0 < b) {u : ZMod (p ^ j)} (hu : IsUnit u) :
    tag p j a = ((tag p j b).1, u * (tag p j b).2) ↔
      ((a / a.gcd b : ℕ) : ZMod (p ^ j)) = u * ((b / a.gcd b : ℕ) : ZMod (p ^ j)) := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hg' : IsUnit (tag p j g).2 :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hj).2 (Nat.not_dvd_ordCompl hp hg.ne')
  rw [Nat.gcd_mul_right, hxy.gcd_eq_one, one_mul, Nat.mul_div_cancel x hg, Nat.mul_div_cancel y hg,
    ← tag_eq_scaled_iff_of_coprime hp hj hxy hu, tag_mul (left_ne_zero_of_mul ha.ne') hg.ne',
    tag_mul (left_ne_zero_of_mul hb.ne') hg.ne']
  simp only [Prod.ext_iff, add_left_inj, ← mul_assoc, hg'.mul_left_inj]

private theorem natCast_eq_iff_dvd_dist (m x y : ℕ) : (x : ZMod m) = y ↔ m ∣ Nat.dist x y := by
  rcases le_total x y with h | h
  · rw [ZMod.natCast_eq_natCast_iff, Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.dist_eq_sub_of_le_right h, Nat.modEq_iff_dvd' h]

theorem tag_opp_iff {p j a b : ℕ} (hp : p.Prime) (hj : 0 < j) (ha : 0 < a) (hb : 0 < b) :
    tag p j a = flipTag (tag p j b) ↔ j ≤ (redSum a b).factorization p := by
  have h := tag_eq_scaled_iff_reduced hp hj ha hb (u := -1) isUnit_neg_one
  simp only [neg_one_mul, eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
  have hs : redSum a b ≠ 0 := (Nat.add_pos_left (Nat.div_gcd_pos_of_pos_left b ha) _).ne'
  exact h.trans (hp.pow_dvd_iff_le_factorization hs)

theorem tag_eq_iff {p j a b : ℕ} (hp : p.Prime) (hj : 0 < j) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    tag p j a = tag p j b ↔ j ≤ (redGap a b).factorization p := by
  have h := tag_eq_scaled_iff_reduced hp hj ha hb (u := 1) isUnit_one
  simp only [one_mul, natCast_eq_iff_dvd_dist] at h
  exact h.trans (hp.pow_dvd_iff_le_factorization (redGap_pos hab).ne')

end Erdos126
