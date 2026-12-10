import Submission.ECore

/-! Residue tests for the valuations of a reduced sum or reduced difference. -/

namespace E126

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
private theorem wm_dvd_dist_iff {k a b : ℕ} : k ∣ Nat.dist a b ↔ a ≡ b [MOD k] := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private theorem wm_vp_eq_of_mod {p a b i : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hi : 0 < i) (h : a ≡ b [MOD p ^ (min (vp p a) (vp p b) + i)]) : vp p a = vp p b := by
  rcases lt_trichotomy (vp p a) (vp p b) with hlt | he | hlt
  · rw [min_eq_left hlt.le] at h
    have h' := h.of_dvd (pow_dvd_pow p (show vp p a + 1 ≤ vp p a + i by omega))
    have hb' : p ^ (vp p a + 1) ∣ b := (hp.pow_dvd_iff_le_factorization hb.ne').2 hlt
    have ha' := Nat.modEq_zero_iff_dvd.1 (h'.trans hb'.modEq_zero_nat)
    have hbad : vp p a + 1 ≤ vp p a := (hp.pow_dvd_iff_le_factorization ha.ne').1 ha'
    omega
  · exact he
  · rw [min_eq_right hlt.le] at h
    have h' := h.of_dvd (pow_dvd_pow p (show vp p b + 1 ≤ vp p b + i by omega))
    have ha' : p ^ (vp p b + 1) ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').2 hlt
    have hb' := Nat.modEq_zero_iff_dvd.1 (h'.symm.trans ha'.modEq_zero_nat)
    have hbad : vp p b + 1 ≤ vp p b := (hp.pow_dvd_iff_le_factorization hb.ne').1 hb'
    omega

private theorem wm_mod_unit_iff {p a b i : ℕ} (hp : p.Prime) (h : vp p a = vp p b) :
    a ≡ b [MOD p ^ (min (vp p a) (vp p b) + i)] ↔
    (unitPart p a : ZMod (p ^ i)) = (unitPart p b : ZMod (p ^ i)) := by
  rw [ZMod.natCast_eq_natCast_iff, ← h, min_self, pow_add]
  have ha : p ^ vp p a * unitPart p a = a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hb : p ^ vp p a * unitPart p b = b := by rw [h]; exact Nat.ordProj_mul_ordCompl_eq_self b p
  calc a ≡ b [MOD p ^ vp p a * p ^ i] ↔
        p ^ vp p a * unitPart p a ≡ p ^ vp p a * unitPart p b [MOD p ^ vp p a * p ^ i] := by rw [ha,hb]
    _ ↔ _ := Nat.ModEq.mul_left_cancel_iff' (pow_ne_zero _ hp.ne_zero)

theorem wm_iff {p a b i : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hi : 0 < i) : i ≤ wm p a b ↔ vp p a = vp p b ∧
      ((unitPart p a : ZMod (p^i)) = (unitPart p b : ZMod (p^i))) := by
  have hg : Nat.gcd a b ∣ Nat.dist a b :=
    wm_dvd_dist_iff.2 ((Nat.gcd_dvd_left a b).modEq_zero_nat.trans (Nat.gcd_dvd_right a b).zero_modEq_nat)
  have hnat : wm p a b = vp p (Nat.dist a b) - min (vp p a) (vp p b) := by
    simp only [wm, vp, minus, Nat.factorization_div hg, Nat.factorization_gcd ha.ne' hb.ne']
    rfl
  have hdist : Nat.dist a b ≠ 0 := (Nat.dist_pos_of_ne hab).ne'
  have hle : i ≤ wm p a b ↔ min (vp p a) (vp p b) + i ≤ vp p (Nat.dist a b) := by
    rw [hnat]; omega
  have hv : ∀ k : ℕ, (k ≤ vp p (Nat.dist a b)) ↔ p^k ∣ Nat.dist a b :=
    fun k => (hp.pow_dvd_iff_le_factorization hdist).symm
  rw [hle, hv, wm_dvd_dist_iff]
  constructor
  · intro h
    have heq := wm_vp_eq_of_mod hp ha hb hi h
    exact ⟨heq, (wm_mod_unit_iff hp heq).1 h⟩
  · rintro ⟨heq,h⟩
    exact (wm_mod_unit_iff hp heq).2 h

end E126
