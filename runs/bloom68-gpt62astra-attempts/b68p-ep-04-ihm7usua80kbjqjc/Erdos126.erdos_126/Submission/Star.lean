import Submission.RatioDefs

/-! # Prime-power valuation bound for a star of signed ratios -/

namespace Erdos126.Aux

/-- A prime power in the reduced denominator gives a negative valuation bound. -/
private theorem val_le_neg_of_dvd_den {p k : ℕ} {q : ℚ} (hp : p.Prime) (hk : 0 < k)
    (h : p ^ k ∣ q.den) : padicValRat p q ≤ -(k : ℤ) := by
  have hd : p ∣ q.den := (dvd_pow_self p hk.ne').trans h
  have hn : ¬ p ∣ q.num.natAbs := hp.coprime_iff_not_dvd.mp (q.reduced.symm.of_dvd_left hd)
  have hden := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one q.den_ne_zero).mp h
  rw [padicValRat_def, padicValInt, padicValNat.eq_zero_of_not_dvd hn]
  omega

/-- Two star edges with valuation at most `-k` force valuation at least `k`
on the edge joining their leaves. -/
private theorem leaf_val {p k a b c : ℕ} (hp : p.Prime) (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c)
    (hbden : p ^ k ∣ (r a b).den) (hcden : p ^ k ∣ (r a c).den) :
    (k : ℤ) ≤ padicValRat p |r b c| := by
  let : Fact p.Prime := ⟨hp⟩
  let u := r a b
  let v := r a c
  have hU : padicValRat p u ≤ -(k : ℤ) := val_le_neg_of_dvd_den hp hk hbden
  have hV : padicValRat p v ≤ -(k : ℤ) := val_le_neg_of_dvd_den hp hk hcden
  have hu : u ≠ 0 := by
    intro h
    rw [h, padicValRat.zero] at hU
    omega
  have hv : v ≠ 0 := by
    intro h
    rw [h, padicValRat.zero] at hV
    omega
  have hmul := padicValRat.mul (p := p) hu hv
  have hneg : padicValRat p (u * v) < 0 := by omega
  have hd : 1 - u * v ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, padicValRat.one] at hneg
    exact lt_irrefl _ hneg
  have hd' : (1 : ℚ) + -(u * v) ≠ 0 := by simpa only [sub_eq_add_neg] using hd
  have hdval : padicValRat p (1 - u * v) = padicValRat p (u * v) := by
    have h := padicValRat.add_eq_min (p := p) hd' one_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero hu hv)) (by simpa using hneg.ne')
    simpa only [sub_eq_add_neg, padicValRat.one, padicValRat.neg, min_eq_right hneg.le] using h
  have hid : r b c * (1 - u * v) = v - u := r_identity ha hb hc
  have hn : v + -u ≠ 0 := by
    rw [← sub_eq_add_neg, ← hid]
    exact mul_ne_zero (r_ne_zero hbc) hd
  have hmin := padicValRat.min_le_padicValRat_add (p := p) hn
  rw [padicValRat.neg, ← sub_eq_add_neg, ← hid, padicValRat.mul (r_ne_zero hbc) hd,
    hdval, hmul] at hmin
  have hleaf : (k : ℤ) ≤ padicValRat p (r b c) := by omega
  rcases abs_choice (r b c) with h | h <;> simpa only [h, padicValRat.neg] using hleaf

/-- Valuations of nonzero factors add, so a uniform bound `t` contributes once
per element of the finset. -/
private theorem val_prod_ge {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (t : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0 ∧ (t : ℤ) ≤ padicValRat p (f i)) :
    (∏ i ∈ s, f i) ≠ 0 ∧ ((t * s.card : ℕ) : ℤ) ≤ padicValRat p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hfa, hva⟩ := hf a (Finset.mem_insert_self ..)
    obtain ⟨hfs, hvs⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_succ, Nat.cast_add,
      padicValRat.mul hfa hfs]
    exact ⟨mul_ne_zero hfa hfs, by omega⟩

/-- The certificate for `m` leaves of a common-prime star bounds the prime
power raised to the number of other leaves. -/
theorem star_power {m L p k a : ℕ} (x : Fin m → ℕ) (hx : Function.Injective x)
    (hpos : ∀ i, 0 < x i) (ha : 0 < a) (hp : p.Prime) (hk : 0 < k)
    (hstar : ∀ i, p ^ k ∣ (r a (x i)).den)
    (hcert : ∃ I : ℕ, 0 < I ∧ I ≤ L ^ m ∧ (I : ℚ) = (L : ℚ) ^ m *
      ∏ i : Fin m, ∏ j ∈ (Finset.univ.erase i), |r (x i) (x j)|)
    (hm : 0 < m) : (p ^ k) ^ (m - 1) ≤ L := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨I, hI, hbound, hEq⟩ := hcert
  let row (i : Fin m) := ∏ j ∈ Finset.univ.erase i, |r (x i) (x j)|
  have hrow (i : Fin m) : row i ≠ 0 ∧ ((k * (m - 1) : ℕ) : ℤ) ≤ padicValRat p (row i) := by
    have hleaf (j : Fin m) (hj : j ∈ Finset.univ.erase i) :
        |r (x i) (x j)| ≠ 0 ∧ (k : ℤ) ≤ padicValRat p |r (x i) (x j)| := by
      have hne := hx.ne (Finset.ne_of_mem_erase hj).symm
      exact ⟨abs_ne_zero.mpr (r_ne_zero hne),
        leaf_val hp hk ha (hpos i) (hpos j) hne (hstar i) (hstar j)⟩
    simpa only [row, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] using
      val_prod_ge (Finset.univ.erase i) (fun j => |r (x i) (x j)|) k hleaf
  obtain ⟨hne, hval⟩ := val_prod_ge Finset.univ row (k * (m - 1)) (fun i _ => hrow i)
  rw [Finset.card_fin] at hval
  have hLpow : (L : ℚ) ^ m ≠ 0 := by exact_mod_cast (hI.trans_le hbound).ne'
  change (I : ℚ) = (L : ℚ) ^ m * ∏ i, row i at hEq
  have hvalI : ((k * (m - 1) * m : ℕ) : ℤ) ≤ (padicValNat p I : ℤ) := by
    rw [← padicValRat.of_nat, hEq, padicValRat.mul hLpow hne]
    refine le_add_of_nonneg_of_le ?_ hval
    rw [← Nat.cast_pow]
    exact zero_le_padicValRat_of_nat _
  have hdvd : p ^ (k * (m - 1) * m) ∣ I :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hI.ne').mpr (by exact_mod_cast hvalI)
  apply (Nat.pow_le_pow_iff_left hm.ne').mp
  simpa only [pow_mul] using (Nat.le_of_dvd hI hdvd).trans hbound

end Erdos126.Aux
