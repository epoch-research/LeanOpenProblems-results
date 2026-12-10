import Submission.Basic

/-! Prime-power divisibility for the normalized pairs. -/

namespace Erdos126

private theorem nsum_as_add (a b : ℕ) : nsum a b = a / a.gcd b + b / a.gcd b :=
  Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)

private theorem ndiff_as_dist {a b : ℕ} (ha : 0 < a) :
    ndiff a b = Nat.dist (a / a.gcd b) (b / a.gcd b) := by
  refine Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_left _ ha) ?_
  rw [← Nat.dist_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

private theorem dvd_dist_iff_zmod {m u v : ℕ} :
    m ∣ Nat.dist u v ↔ (u : ZMod m) = (v : ZMod m) := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total u v with h | h
  · exact (Nat.dist_eq_sub_of_le h) ▸ (Nat.modEq_iff_dvd' h).symm
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private theorem dvd_plus_iff_zmod {m u v : ℕ} :
    m ∣ u + v ↔ (u : ZMod m) = -(v : ZMod m) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, eq_neg_iff_add_eq_zero]

private theorem factor_eq_of_dvd_iff {a b p : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (h : p ∣ a / a.gcd b ↔ p ∣ b / a.gcd b) :
    a.factorization p = b.factorization p := by
  have h0 : ¬ p ∣ a / a.gcd b := by
    intro ha'; exact hp.not_dvd_one ((Nat.gcd_div_gcd_div_gcd_of_pos_left ha) ▸ Nat.dvd_gcd ha' (h.mp ha'))
  have h1 : ¬ p ∣ b / a.gcd b := fun hb' => h0 (h.mpr hb')
  have v0 := Nat.factorization_eq_zero_of_not_dvd h0
  have v1 := Nat.factorization_eq_zero_of_not_dvd h1
  simp only [Nat.factorization_div (Nat.gcd_dvd_left _ _), Nat.factorization_div (Nat.gcd_dvd_right _ _),
    Nat.factorization_gcd ha.ne' hb.ne', Finsupp.tsub_apply, Finsupp.inf_apply] at v0 v1
  omega

private theorem punit_factor_gcd {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a.factorization p = b.factorization p) :
    punit p a = punit p (a.gcd b) * (a / a.gcd b) ∧
      punit p b = punit p (a.gcd b) * (b / a.gcd b) := by
  have hu : (a / a.gcd b).factorization p = 0 := by
    simp [Nat.factorization_div (Nat.gcd_dvd_left a b), Nat.factorization_gcd ha.ne' hb.ne', h]
  have hv : (b / a.gcd b).factorization p = 0 := by
    simp [Nat.factorization_div (Nat.gcd_dvd_right a b), Nat.factorization_gcd ha.ne' hb.ne', h]
  have hm (g w : ℕ) (hw : w.factorization p = 0) : punit p (g*w) = punit p g * w := by
    simpa only [punit, hw, pow_zero, Nat.div_one] using Nat.ordCompl_mul g w p
  exact ⟨(congrArg (punit p) (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b))).symm.trans
          (hm _ _ hu),
         (congrArg (punit p) (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))).symm.trans
          (hm _ _ hv)⟩

theorem dvd_nsum_iff_residue {a b p j : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hj : 0 < j) : p^j ∣ nsum a b ↔ a.factorization p = b.factorization p ∧
      (punit p a : ZMod (p^j)) = -(punit p b : ZMod (p^j)) := by
  have hval (hd : p^j ∣ nsum a b) : a.factorization p = b.factorization p := by
    rw [nsum_as_add] at hd
    have hm := Nat.dvd_of_pow_dvd hj hd
    apply factor_eq_of_dvd_iff hp ha hb
    exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hm, fun h => (Nat.dvd_add_iff_left h).mpr hm⟩
  by_cases h : a.factorization p = b.factorization p
  · rcases punit_factor_gcd ha hb h with ⟨h₁,h₂⟩
    rw [and_iff_right h, ← dvd_plus_iff_zmod, h₁, h₂, ← Nat.mul_add, ← nsum_as_add]
    exact (Nat.Coprime.dvd_mul_left ((Nat.coprime_ordCompl hp (Nat.gcd_pos_of_pos_left _ ha).ne').pow_left j)).symm
  · exact iff_of_false (fun hd => h (hval hd)) (fun H => h H.1)

theorem dvd_ndiff_iff_residue {a b p j : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hj : 0 < j) : p^j ∣ ndiff a b ↔ a.factorization p = b.factorization p ∧
      (punit p a : ZMod (p^j)) = (punit p b : ZMod (p^j)) := by
  have hval (hd : p^j ∣ ndiff a b) : a.factorization p = b.factorization p := by
    rw [ndiff_as_dist ha] at hd
    have hm := Nat.dvd_of_pow_dvd hj hd
    have h' := dvd_dist_iff_zmod.mp hm
    have hm' := (ZMod.natCast_eq_natCast_iff _ _ _).mp h'
    exact factor_eq_of_dvd_iff hp ha hb (hm'.dvd_iff dvd_rfl)
  by_cases h : a.factorization p = b.factorization p
  · rcases punit_factor_gcd ha hb h with ⟨h₁,h₂⟩
    rw [and_iff_right h, ← dvd_dist_iff_zmod, h₁, h₂, Nat.dist_mul_left, ← ndiff_as_dist ha]
    exact (Nat.Coprime.dvd_mul_left ((Nat.coprime_ordCompl hp (Nat.gcd_pos_of_pos_left _ ha).ne').pow_left j)).symm
  · exact iff_of_false (fun hd => h (hval hd)) (fun H => h H.1)

end Erdos126
