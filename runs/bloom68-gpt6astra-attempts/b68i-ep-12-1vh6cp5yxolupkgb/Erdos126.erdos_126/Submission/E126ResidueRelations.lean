import Submission.E126ResidueArithmetic

/-! Nested signed prime-unit residue classes, including one-sided classes. -/
namespace E126Architecture
open Nat Finset Erdos126Baseline

/-- The sign is chosen once at modulus `p` (or `4`), not at each level. -/
def signedPrimeUnit (p a : ℕ) : ℤ :=
  if primeColor p a then -((ordCompl[p] a : ℕ) : ℤ) else ((ordCompl[p] a : ℕ) : ℤ)

def primeResidueRel (p h a b : ℕ) : Prop :=
  a.factorization p = b.factorization p ∧
    Int.ModEq (residueModulus p h : ℕ) (signedPrimeUnit p a) (signedPrimeUnit p b)

lemma primeResidueRel_equivalence (p h : ℕ) : Equivalence (primeResidueRel p h) := by
  refine ⟨fun a => ⟨rfl, Int.ModEq.refl _⟩, ?_, ?_⟩
  · rintro a b ⟨he, hr⟩; exact ⟨he.symm, hr.symm⟩
  · rintro a b c ⟨he, hr⟩ ⟨he', hr'⟩; exact ⟨he.trans he', hr.trans hr'⟩

lemma primeResidueRel_mono (p : ℕ) {h h' a b : ℕ} (hh : h ≤ h')
    (hr : primeResidueRel p h' a b) : primeResidueRel p h a b := by
  refine ⟨hr.1, hr.2.of_dvd ?_⟩
  exact_mod_cast residueModulus_mono p hh

lemma signedPrimeUnit_modEq_of_ne {p a b m : ℕ} (hne : primeColor p a ≠ primeColor p b) :
    Int.ModEq (m : ℤ) (signedPrimeUnit p a) (signedPrimeUnit p b) ↔
      m ∣ ordCompl[p] a + ordCompl[p] b := by
  cases ha : primeColor p a <;> cases hb : primeColor p b
  all_goals simp only [ha, hb, ne_eq] at hne
  all_goals try contradiction
  all_goals rw [Int.modEq_iff_dvd]
  · simpa only [signedPrimeUnit, ha, hb, Bool.false_eq_true,
      if_false, if_true, sub_eq_add_neg, ← neg_add, Int.dvd_neg, Nat.cast_add, add_comm] using
      (Int.natCast_dvd_natCast (m := m) (n := ordCompl[p] a + ordCompl[p] b))
  · simpa [signedPrimeUnit, ha, hb, sub_eq_add_neg, add_comm] using
      (Int.natCast_dvd_natCast (m := m) (n := ordCompl[p] a + ordCompl[p] b))

lemma signedPrimeUnit_modEq_of_eq {p a b m : ℕ} (heq : primeColor p a = primeColor p b)
    (hr : Int.ModEq (m : ℤ) (signedPrimeUnit p a) (signedPrimeUnit p b)) :
    m ∣ (((ordCompl[p] a : ℕ) : ℤ) - (ordCompl[p] b : ℕ)).natAbs := by
  apply Int.natCast_dvd.mp
  have hd := hr.symm.dvd
  cases ha : primeColor p a
  · have hb : primeColor p b = false := heq.symm.trans ha
    simpa [signedPrimeUnit, ha, hb] using hd
  · have hb : primeColor p b = true := heq.symm.trans ha
    simp only [signedPrimeUnit, ha, hb, if_true] at hd
    have he : -((ordCompl[p] a : ℕ) : ℤ) - -((ordCompl[p] b : ℕ) : ℤ) =
        -(((ordCompl[p] a : ℕ) : ℤ) - (ordCompl[p] b : ℕ)) := by ring
    rw [he] at hd
    exact dvd_neg.mp hd

/-- Exact arithmetic threshold identity, valid also on the diagonal. -/
lemma primeResidueRel_threshold {a b p h : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p.Prime) (hh : 0 < h) :
    h ≤ (flat (natRatioSum a b)).factorization p ↔
      primeResidueRel p h a b ∧ primeColor p a ≠ primeColor p b := by
  rw [flat_factorization_threshold (natRatioSum_pos ha hb) hp hh, residueModulus,
    pow_dvd_natRatioSum_iff ha hb hp (show 0 < residueExponent p h from
      lt_of_lt_of_le hh (Nat.le_add_right _ _))]
  constructor
  · rintro ⟨he, hd⟩
    have hc := primeColor_ne_of_dvd_ordCompl_sum hp ha.ne' hb.ne'
      ((colorModulus_dvd_residueModulus p hh).trans hd)
    exact ⟨⟨he, (signedPrimeUnit_modEq_of_ne hc).mpr hd⟩, hc⟩
  · rintro ⟨⟨he, hr⟩, hc⟩
    exact ⟨he, (signedPrimeUnit_modEq_of_ne hc).mp hr⟩

lemma primeResidueRel_level_le {a b p h : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hp : p.Prime) (hh : 0 < h) (hr : primeResidueRel p h a b) :
    h ≤ (flat (natRatioSum a b)).factorization p +
      (flat (natRatioDiff a b)).factorization p := by
  by_cases hc : primeColor p a = primeColor p b
  · have hd := pow_dvd_natRatioDiff_of_eq ha hb hp hr.1 (signedPrimeUnit_modEq_of_eq hc hr.2)
    have hle := (flat_factorization_threshold (natRatioDiff_pos ha hb hab) hp hh).mpr hd
    omega
  · have hle := (primeResidueRel_threshold ha hb hp hh).mpr ⟨hr, hc⟩
    omega

lemma commonLevelCount_le_of_levels {I : Type*} {H e : ℕ} {r : ℕ → I → I → Prop}
    {i j : I} (h : ∀ k, 0 < k → k ≤ H → r k i j → k ≤ e) :
    commonLevelCount H r i j ≤ e := by
  classical
  unfold commonLevelCount
  have hs : ((range (H+1)).filter (fun k => 0 < k ∧ r k i j)) ⊆ Icc 1 e := by
    intro k hk
    obtain ⟨hk, hk0, hkr⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨hk0, h k hk0 (by have := mem_range.mp hk; omega) hkr⟩
  exact (card_le_card hs).trans (by simp)

lemma primeResidueRel_common_count_le {a b p H : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hp : p.Prime) :
    commonLevelCount H (primeResidueRel p) a b ≤
      (flat (natRatioSum a b)).factorization p + (flat (natRatioDiff a b)).factorization p := by
  apply commonLevelCount_le_of_levels
  intro h hh _ hr
  exact primeResidueRel_level_le ha hb hab hp hh hr

end E126Architecture
