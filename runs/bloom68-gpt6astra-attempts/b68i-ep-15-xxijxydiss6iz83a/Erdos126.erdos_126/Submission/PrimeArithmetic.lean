import Submission.BasicBounds

/-! Elementary valuation identities needed by the signed prime kernels.
These are independent of the finite vertex set and of the tree construction. -/

namespace Erdos126Kernel.PrimeArithmetic

noncomputable section

/-- The initial unit valuation at two. -/
def extra (p : ℕ) : ℕ := if p = 2 then 1 else 0

/-- The part of a sum valuation not recorded by the residue trees. -/
def baseline (p a b : ℕ) : ℕ :=
  min (a.factorization p) (b.factorization p) +
    if p = 2 ∧ a.factorization p = b.factorization p then 1 else 0

lemma factorization_two (p : ℕ) : (2 : ℕ).factorization p = extra p := by
  rw [Nat.prime_two.factorization]
  simp [Finsupp.single_apply, extra, eq_comm]

lemma baseline_of_eq {p a b : ℕ} (h : a.factorization p = b.factorization p) :
    baseline p a b = a.factorization p + extra p := by
  simp [baseline, ← h, extra]

lemma baseline_of_ne {p a b : ℕ} (h : a.factorization p ≠ b.factorization p) :
    baseline p a b = min (a.factorization p) (b.factorization p) := by
  simp [baseline, h]

lemma natAbs_sub_eq_dist (a b : ℕ) : ( (a : ℤ) - b).natAbs = Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.dist_eq_sub_of_le_right h]

lemma dvd_dist_iff_modEq (m a b : ℕ) : m ∣ Nat.dist a b ↔ a ≡ b [MOD m] := by
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd, natAbs_sub_eq_dist, Nat.dist_comm]

lemma min_le_add {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    min (a.factorization p) (b.factorization p) ≤ (a + b).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (by omega : a + b ≠ 0)).mp
  exact Nat.dvd_add
    ((hp.pow_dvd_iff_le_factorization ha).mpr (min_le_left _ _))
    ((hp.pow_dvd_iff_le_factorization hb).mpr (min_le_right _ _))

lemma min_le_dist {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) :
    min (a.factorization p) (b.factorization p) ≤ (Nat.dist a b).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hab).ne').mp
  have hda := (hp.pow_dvd_iff_le_factorization ha).mpr (min_le_left (a.factorization p) (b.factorization p))
  have hdb := (hp.pow_dvd_iff_le_factorization hb).mpr (min_le_right (a.factorization p) (b.factorization p))
  exact Nat.dvd_add (Nat.dvd_sub hda hdb) (Nat.dvd_sub hdb hda)

lemma add_le_of_lt {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.factorization p < b.factorization p) :
    (a + b).factorization p ≤ a.factorization p := by
  have hbdiv : p ^ (a.factorization p + 1) ∣ b :=
    (hp.pow_dvd_iff_le_factorization hb).mpr (by omega)
  have hnot : ¬p ^ (a.factorization p + 1) ∣ a + b := by
    intro h
    exact Nat.pow_succ_factorization_not_dvd ha hp
      ((Nat.dvd_add_iff_left hbdiv).mpr h)
  have hlt' : ¬a.factorization p + 1 ≤ (a + b).factorization p := by
    simpa only [hp.pow_dvd_iff_le_factorization (by omega : a + b ≠ 0)] using hnot
  omega

lemma dist_le_of_lt {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.factorization p < b.factorization p) :
    (Nat.dist a b).factorization p ≤ a.factorization p := by
  have hab : a ≠ b := by rintro rfl; omega
  have hbdiv : p ^ (a.factorization p + 1) ∣ b :=
    (hp.pow_dvd_iff_le_factorization hb).mpr (by omega)
  have hnot : ¬p ^ (a.factorization p + 1) ∣ Nat.dist a b := by
    intro h
    have hm := (dvd_dist_iff_modEq _ a b).mp h
    exact Nat.pow_succ_factorization_not_dvd ha hp
      (Nat.modEq_zero_iff_dvd.mp (hm.trans hbdiv.modEq_zero_nat))
  have hlt' : ¬a.factorization p + 1 ≤ (Nat.dist a b).factorization p := by
    simpa only [hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hab).ne'] using hnot
  omega

lemma add_of_ne {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a.factorization p ≠ b.factorization p) :
    (a + b).factorization p = min (a.factorization p) (b.factorization p) := by
  apply le_antisymm _ (min_le_add hp ha hb)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le]
    exact add_le_of_lt hp ha hb h
  · rw [min_eq_right h.le, Nat.add_comm]
    exact add_le_of_lt hp hb ha h

lemma dist_of_ne {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a.factorization p ≠ b.factorization p) :
    (Nat.dist a b).factorization p = min (a.factorization p) (b.factorization p) := by
  have hab : a ≠ b := by rintro rfl; exact hne rfl
  apply le_antisymm _ (min_le_dist hp ha hb hab)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le]
    exact dist_le_of_lt hp ha hb h
  · rw [min_eq_right h.le, Nat.dist_comm]
    exact dist_le_of_lt hp hb ha h

lemma add_of_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : a.factorization p = b.factorization p) :
    (a + b).factorization p = a.factorization p +
      (ordCompl[p] a + ordCompl[p] b).factorization p := by
  have hb' : p ^ a.factorization p * ordCompl[p] b = b := by
    rw [heq]
    exact Nat.ordProj_mul_ordCompl_eq_self b p
  have hsum : a + b = p ^ a.factorization p * (ordCompl[p] a + ordCompl[p] b) := by
    rw [mul_add, Nat.ordProj_mul_ordCompl_eq_self, hb']
  have hu : ordCompl[p] a + ordCompl[p] b ≠ 0 :=
    (add_pos (Nat.ordCompl_pos p ha) (Nat.ordCompl_pos p hb)).ne'
  rw [hsum, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu,
    Finsupp.add_apply, Nat.factorization_pow_self hp]

lemma dist_of_eq {p a b : ℕ} (hp : p.Prime) (_ha : a ≠ 0) (_hb : b ≠ 0)
    (hab : a ≠ b) (heq : a.factorization p = b.factorization p) :
    (Nat.dist a b).factorization p = a.factorization p +
      (Nat.dist (ordCompl[p] a) (ordCompl[p] b)).factorization p := by
  have hb' : p ^ a.factorization p * ordCompl[p] b = b := by
    rw [heq]
    exact Nat.ordProj_mul_ordCompl_eq_self b p
  have hd : Nat.dist a b = p ^ a.factorization p * Nat.dist (ordCompl[p] a) (ordCompl[p] b) := by
    rw [← Nat.dist_mul_left, Nat.ordProj_mul_ordCompl_eq_self, hb']
  have hu : Nat.dist (ordCompl[p] a) (ordCompl[p] b) ≠ 0 := by
    intro h
    have : Nat.dist a b = 0 := by rw [hd, h, mul_zero]
    exact hab (Nat.eq_of_dist_eq_zero this)
  rw [hd, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu,
    Finsupp.add_apply, Nat.factorization_pow_self hp]

lemma unit_add_extra_le {p u v : ℕ} (hp : p.Prime) (_hu : u ≠ 0) (_hv : v ≠ 0)
    (hpu : ¬p ∣ u) (hpv : ¬p ∣ v) : extra p ≤ (u + v).factorization p := by
  by_cases hp2 : p = 2
  · subst p
    simp only [extra]
    apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega : u + v ≠ 0)).mp
    apply Nat.dvd_of_mod_eq_zero
    have hu' := mt Nat.dvd_of_mod_eq_zero hpu
    have hv' := mt Nat.dvd_of_mod_eq_zero hpv
    omega
  · simp [extra, hp2]

lemma unit_dist_extra_le {p u v : ℕ} (hp : p.Prime) (huv : u ≠ v)
    (hpu : ¬p ∣ u) (hpv : ¬p ∣ v) : extra p ≤ (Nat.dist u v).factorization p := by
  by_cases hp2 : p = 2
  · subst p
    simp only [extra]
    apply (Nat.prime_two.dvd_iff_one_le_factorization (Nat.dist_pos_of_ne huv).ne').mp
    apply (dvd_dist_iff_modEq _ _ _).mpr
    have hu' := mt Nat.dvd_of_mod_eq_zero hpu
    have hv' := mt Nat.dvd_of_mod_eq_zero hpv
    change u % 2 = v % 2
    omega
  · simp [extra, hp2]

lemma baseline_le_add {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    baseline p a b ≤ (a + b).factorization p := by
  by_cases h : a.factorization p = b.factorization p
  · rw [baseline_of_eq h, add_of_eq hp ha hb h]
    exact Nat.add_le_add_left (unit_add_extra_le hp (Nat.ordCompl_pos p ha).ne'
      (Nat.ordCompl_pos p hb).ne' (Nat.not_dvd_ordCompl hp ha) (Nat.not_dvd_ordCompl hp hb)) _
  · rw [baseline_of_ne h]
    exact min_le_add hp ha hb

lemma baseline_le_dist {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : baseline p a b ≤ (Nat.dist a b).factorization p := by
  by_cases h : a.factorization p = b.factorization p
  · have hu : ordCompl[p] a ≠ ordCompl[p] b := by
      intro h'
      apply hab
      calc
        a = p ^ a.factorization p * ordCompl[p] a := (Nat.ordProj_mul_ordCompl_eq_self a p).symm
        _ = p ^ b.factorization p * ordCompl[p] b := by rw [h', h]
        _ = b := Nat.ordProj_mul_ordCompl_eq_self b p
    rw [baseline_of_eq h, dist_of_eq hp ha hb hab h]
    exact Nat.add_le_add_left (unit_dist_extra_le hp hu
      (Nat.not_dvd_ordCompl hp ha) (Nat.not_dvd_ordCompl hp hb)) _
  · rw [baseline_of_ne h]
    exact min_le_dist hp ha hb hab

lemma add_eq_baseline_of_same_bit {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hbit : BasicBounds.primeBit p a = BasicBounds.primeBit p b) :
    (a + b).factorization p = baseline p a b := by
  apply le_antisymm _ (baseline_le_add hp ha hb)
  by_cases h : a.factorization p = b.factorization p
  · have hle := BasicBounds.factorization_add_le_of_same_bit hp ha hb hbit
    rw [factorization_two, ← h, min_self] at hle
    rwa [baseline_of_eq h]
  · rw [baseline_of_ne h, add_of_ne hp ha hb h]

lemma dist_eq_baseline_of_opposite_bit {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hbit : BasicBounds.primeBit p a ≠ BasicBounds.primeBit p b) :
    (Nat.dist a b).factorization p = baseline p a b := by
  have hab : a ≠ b := by rintro rfl; exact hbit rfl
  apply le_antisymm _ (baseline_le_dist hp ha hb hab)
  by_cases h : a.factorization p = b.factorization p
  · rw [baseline_of_eq h, dist_of_eq hp ha hb hab h]
    apply Nat.add_le_add_left
    have hu : ordCompl[p] a ≠ ordCompl[p] b := by
      intro h'
      apply hbit
      simp only [BasicBounds.primeBit, h']
    have hnot : ¬p ^ (extra p + 1) ∣ Nat.dist (ordCompl[p] a) (ordCompl[p] b) := by
      intro hd
      have hm := (dvd_dist_iff_modEq _ _ _).mp hd
      apply hbit
      by_cases hp2 : p = 2
      · subst p
        norm_num [extra, Nat.ModEq] at hm
        simp [BasicBounds.primeBit, hm]
      · simp only [extra, if_neg hp2, zero_add, pow_one] at hm
        change ordCompl[p] a % p = ordCompl[p] b % p at hm
        simp only [BasicBounds.primeBit, if_neg hp2, hm]
    have hh : ¬extra p + 1 ≤ (Nat.dist (ordCompl[p] a) (ordCompl[p] b)).factorization p := by
      simpa only [hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hu).ne'] using hnot
    omega
  · rw [baseline_of_ne h, dist_of_ne hp ha hb h]

end
end Erdos126Kernel.PrimeArithmetic
