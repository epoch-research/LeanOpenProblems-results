import Submission.ECore

/-! Residue tests for the valuations of a reduced sum or reduced difference. -/

namespace E126

/-- The `p`-free part of `a`. -/
def unitPart (p a : ℕ) : ℕ := a / p ^ vp p a

theorem not_dvd_unitPart {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : ¬ p ∣ unitPart p a :=
  Nat.not_dvd_ordCompl hp ha.ne'

private theorem pow_mul_unitPart (p a : ℕ) : p ^ vp p a * unitPart p a = a :=
  Nat.ordProj_mul_ordCompl_eq_self a p

private theorem vp_divg_bound {p a b c i : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : a.gcd b ∣ c) (hi : 0 < i) :
    i ≤ vp p (c / a.gcd b) ↔ p ^ (min (vp p a) (vp p b) + i) ∣ c := by
  rw [hp.pow_dvd_iff_le_factorization hc.ne']
  unfold vp
  rw [Nat.factorization_div hd, Nat.factorization_gcd ha.ne' hb.ne', Finsupp.tsub_apply,
    Finsupp.inf_apply]
  change i ≤ c.factorization p - min (a.factorization p) (b.factorization p) ↔ _
  omega

private theorem vp_eq_of_agree {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (h : p ^ (min (vp p a) (vp p b) + 1) ∣ a ↔ p ^ (min (vp p a) (vp p b) + 1) ∣ b) :
    vp p a = vp p b := by
  rw [hp.pow_dvd_iff_le_factorization ha.ne', hp.pow_dvd_iff_le_factorization hb.ne'] at h
  unfold vp at *
  omega

private theorem dvd_dist_iff {q a b : ℕ} : q ∣ Nat.dist a b ↔ Nat.ModEq q a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]
    exact Nat.ModEq.comm

theorem wp_iff {p a b i : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hi : 0 < i) :
    i ≤ wp p a b ↔ vp p a = vp p b ∧
      (unitPart p a : ZMod (p ^ i)) = -(unitPart p b : ZMod (p ^ i)) := by
  unfold wp plus
  rw [vp_divg_bound hp ha hb (add_pos ha hb) (dvd_add (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _)) hi]
  have hnorm (heq : vp p a = vp p b) :
      p ^ (min (vp p a) (vp p b) + i) ∣ a + b ↔
      (unitPart p a : ZMod (p^i)) = -(unitPart p b : ZMod (p^i)) := by
    have hsum : a + b = p ^ vp p a * (unitPart p a + unitPart p b) := by
      rw [Nat.mul_add, pow_mul_unitPart, heq, pow_mul_unitPart]
    rw [← heq, min_self, pow_add, hsum, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _),
      eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    let q := p ^ (min (vp p a) (vp p b) + 1)
    have hq : q ∣ a + b := (Nat.pow_dvd_pow _ (Nat.add_le_add_left hi _)).trans h
    have heq := vp_eq_of_agree hp ha hb (show q ∣ a ↔ q ∣ b from
      ⟨fun hqa => (Nat.dvd_add_right hqa).mp hq, fun hqb => (Nat.dvd_add_left hqb).mp hq⟩)
    exact ⟨heq, (hnorm heq).1 h⟩
  · rintro ⟨heq, h⟩
    exact (hnorm heq).2 h

theorem wm_iff {p a b i : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hi : 0 < i) : i ≤ wm p a b ↔ vp p a = vp p b ∧
      (unitPart p a : ZMod (p ^ i)) = (unitPart p b : ZMod (p ^ i)) := by
  have hd : a.gcd b ∣ a.dist b := by
    exact dvd_add (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  unfold wm minus
  rw [vp_divg_bound hp ha hb (Nat.dist_pos_of_ne hab) hd hi]
  have hnorm (heq : vp p a = vp p b) :
      p ^ (min (vp p a) (vp p b) + i) ∣ a.dist b ↔
      (unitPart p a : ZMod (p ^ i)) = (unitPart p b : ZMod (p ^ i)) := by
    have hdist : a.dist b = p ^ vp p a * Nat.dist (unitPart p a) (unitPart p b) := by
      rw [← Nat.dist_mul_left, pow_mul_unitPart, heq, pow_mul_unitPart]
    rw [← heq, min_self, pow_add, hdist, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _),
      dvd_dist_iff, ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    let q := p ^ (min (vp p a) (vp p b) + 1)
    have hq : q ∣ a.dist b := (Nat.pow_dvd_pow _ (Nat.add_le_add_left hi _)).trans h
    have heq := vp_eq_of_agree hp ha hb ((dvd_dist_iff.1 hq).dvd_iff (dvd_refl q))
    exact ⟨heq, (hnorm heq).1 h⟩
  · rintro ⟨heq, h⟩
    exact (hnorm heq).2 h

end E126
