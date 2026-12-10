import Submission.Kernel

/-! # Constancy of residue levels on a p-adically concentrated class -/

namespace Erdos126

lemma sameVal_of_near {p x y m : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 0 < m)
    (hne : min (x.factorization p) (y.factorization p) + m ≤ (y+x).factorization p) :
    x.factorization p = y.factorization p := by
  have hs : y + x ≠ 0 := by omega
  rcases lt_trichotomy (x.factorization p) (y.factorization p) with h|h|h
  · rw [min_eq_left h.le] at hne
    have hs' : p^(x.factorization p+1) ∣ y+x :=
      (hp.pow_dvd_iff_le_factorization hs).mpr (by omega)
    have hy' : p^(x.factorization p+1) ∣ y :=
      (hp.pow_dvd_iff_le_factorization hy).mpr (by omega)
    have hx' := (hp.pow_dvd_iff_le_factorization hx).mp ((Nat.dvd_add_right hy').mp hs')
    omega
  · exact h
  · rw [min_eq_right h.le] at hne
    have hs' : p^(y.factorization p+1) ∣ y+x :=
      (hp.pow_dvd_iff_le_factorization hs).mpr (by omega)
    have hx' : p^(y.factorization p+1) ∣ x :=
      (hp.pow_dvd_iff_le_factorization hx).mpr (by omega)
    have hy' := (hp.pow_dvd_iff_le_factorization hy).mp ((Nat.dvd_add_left hx').mp hs')
    omega

lemma level_one_of_near {p x y z m k : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hk : (if p = 2 then 1 else 0) < k) (hkm : k ≤ m)
    (hxy : min (x.factorization p) (y.factorization p) + m ≤ (y+x).factorization p)
    (hxz : min (x.factorization p) (z.factorization p) + m ≤ (z+x).factorization p) :
    level p k y z = 1 := by
  have hm : 0 < m := by omega
  have he := sameVal_of_near hp hx hy hm hxy
  have hf := sameVal_of_near hp hx hz hm hxz
  have hef := he.symm.trans hf
  rw [← he, min_self] at hxy
  rw [← hf, min_self] at hxz
  let q := p^(y.factorization p + k)
  have hys : q ∣ y + x := (hp.pow_dvd_iff_le_factorization (show y+x ≠ 0 by omega)).mpr (by omega)
  have hzs : q ∣ z + x := (hp.pow_dvd_iff_le_factorization (show z+x ≠ 0 by omega)).mpr (by omega)
  have heq : y ≡ z [MOD q] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl x)
    ((Nat.modEq_zero_iff_dvd.mpr hys).trans (Nat.modEq_zero_iff_dvd.mpr hzs).symm)
  have hnd : ¬q ∣ y + z := by
    intro h
    have hdouble : q ∣ y+y := Nat.modEq_zero_iff_dvd.mp
      (((Nat.ModEq.refl y).add heq).trans (Nat.modEq_zero_iff_dvd.mpr h))
    have ht := (hp.pow_dvd_iff_le_factorization (show y+y ≠ 0 by omega)).mp hdouble
    have h2 : (2:ℕ).factorization p = if p = 2 then 1 else 0 := by
      rw [Nat.prime_two.factorization]
      by_cases he2 : p=2 <;> simp [he2]
    rw [← two_mul, Nat.factorization_mul (by decide) hy, Finsupp.add_apply, h2] at ht
    omega
  rw [level, if_pos hef, if_pos heq, if_neg hnd, sub_zero]

end Erdos126
