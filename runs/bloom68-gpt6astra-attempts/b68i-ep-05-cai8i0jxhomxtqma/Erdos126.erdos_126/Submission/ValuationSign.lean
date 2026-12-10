import Submission.ValuationKernel
import Submission.PrimeSignBound

/-!
# A common switching sign for the valuation kernel

The signs are the leading-unit signs from `PrimeSignBound`. After removing the
common gcd, a strict comparison of the sum and difference valuations forces
congruent or opposite units. At the prime two, strict comparison forces
divisibility by four on the larger-valuation side.
-/

namespace SumSupport.Valuation

open PrimeSignBound

lemma two_dvd_dist_iff (a b : ℕ) : 2 ∣ Nat.dist a b ↔ 2 ∣ a + b := by
  simp only [Nat.dvd_iff_mod_eq_zero, Nat.dist]
  omega

lemma not_dvd_summands_of_dvd_dist {p x y : ℕ} (hp : p.Prime)
    (hxy : x.Coprime y) (hd : p ∣ Nat.dist x y) : ¬ p ∣ x ∧ ¬ p ∣ y := by
  have heq : p ∣ x ↔ p ∣ y :=
    ((dvd_dist_iff_modEq p x y).mp hd).dvd_iff dvd_rfl
  constructor
  · intro hx
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hx (heq.mp hx) hxy
  · intro hy
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (heq.mpr hy) hy hxy

lemma primeSign_eq_of_odd_prime_dvd_dist {p x y g : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hg : g ≠ 0) (hxy : x.Coprime y) (hd : p ∣ Nat.dist x y) :
    primeSign p (x * g) = primeSign p (y * g) := by
  obtain ⟨hx, hy⟩ := not_dvd_summands_of_dvd_dist hp hxy hd
  have heq : (x * g.divMaxPow p) % p = (y * g.divMaxPow p) % p :=
    ((dvd_dist_iff_modEq p x y).mp hd).mul_right _
  simp only [primeSign, if_neg hp2, divMaxPow_mul_of_not_dvd hp hg hx,
    divMaxPow_mul_of_not_dvd hp hg hy, heq]

lemma primeSign_eq_of_four_dvd_dist {x y g : ℕ} (hg : g ≠ 0)
    (hxy : x.Coprime y) (hd : 4 ∣ Nat.dist x y) :
    primeSign 2 (x * g) = primeSign 2 (y * g) := by
  have htwo : 2 ∣ Nat.dist x y := dvd_trans (by norm_num : 2 ∣ 4) hd
  obtain ⟨hx, hy⟩ := not_dvd_summands_of_dvd_dist Nat.prime_two hxy htwo
  have heq : (x * g.divMaxPow 2) % 4 = (y * g.divMaxPow 2) % 4 :=
    ((dvd_dist_iff_modEq 4 x y).mp hd).mul_right _
  simp [primeSign, divMaxPow_mul_of_not_dvd Nat.prime_two hg hx,
    divMaxPow_mul_of_not_dvd Nat.prime_two hg hy, heq]

lemma four_dvd_add_of_val_lt {x y : ℕ} (hxy : x ≠ y)
    (hv : padicValNat 2 (Nat.dist x y) < padicValNat 2 (x + y)) : 4 ∣ x + y := by
  have hsum : x + y ≠ 0 := by omega
  have hdist : Nat.dist x y ≠ 0 := (Nat.dist_pos_of_ne hxy).ne'
  have hval : 2 ≤ padicValNat 2 (x + y) := by
    have htwo : 2 ∣ x + y := dvd_of_one_le_padicValNat (by omega)
    have htwo' : 2 ∣ Nat.dist x y := (two_dvd_dist_iff x y).mpr htwo
    have hlow : 1 ≤ padicValNat 2 (Nat.dist x y) :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide) hdist).mp (by simpa using htwo')
    omega
  exact (padicValNat_dvd_iff_le_of_ne_one (by decide) hsum).mpr hval

lemma four_dvd_dist_of_val_lt {x y : ℕ} (hxy : x ≠ y)
    (hv : padicValNat 2 (x + y) < padicValNat 2 (Nat.dist x y)) : 4 ∣ Nat.dist x y := by
  have hsum : x + y ≠ 0 := by omega
  have hdist : Nat.dist x y ≠ 0 := (Nat.dist_pos_of_ne hxy).ne'
  have hval : 2 ≤ padicValNat 2 (Nat.dist x y) := by
    have htwo : 2 ∣ Nat.dist x y := dvd_of_one_le_padicValNat (by omega)
    have htwo' : 2 ∣ x + y := (two_dvd_dist_iff x y).mp htwo
    have hlow : 1 ≤ padicValNat 2 (x + y) :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide) hsum).mp (by simpa using htwo')
    omega
  exact (padicValNat_dvd_iff_le_of_ne_one (by decide) hdist).mpr hval

lemma primeSign_ne_of_dist_val_lt {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hv : padicValNat p (Nat.dist a b) < padicValNat p (a + b)) :
    primeSign p a ≠ primeSign p b := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hx : 0 < x := by nlinarith
  have hy : 0 < y := by nlinarith
  have hne : x ≠ y := by
    intro h
    exact hab (congrArg (fun z => z * g) h)
  rw [Nat.dist_mul_right, ← add_mul,
    padicValNat.mul (Nat.dist_pos_of_ne hne).ne' hg.ne',
    padicValNat.mul (by omega : x + y ≠ 0) hg.ne'] at hv
  have hv' : padicValNat p (Nat.dist x y) < padicValNat p (x + y) := by omega
  by_cases hp2 : p = 2
  · subst p
    exact primeSign_ne_of_four_dvd hg.ne' hxy (four_dvd_add_of_val_lt hne hv')
  · exact primeSign_ne_of_odd_prime_dvd hp hp2 hg.ne' hxy
      (dvd_of_one_le_padicValNat (by omega))

lemma primeSign_eq_of_add_val_lt {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hv : padicValNat p (a + b) < padicValNat p (Nat.dist a b)) :
    primeSign p a = primeSign p b := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hx : 0 < x := by nlinarith
  have hy : 0 < y := by nlinarith
  have hne : x ≠ y := by
    intro h
    exact hab (congrArg (fun z => z * g) h)
  rw [Nat.dist_mul_right, ← add_mul,
    padicValNat.mul (Nat.dist_pos_of_ne hne).ne' hg.ne',
    padicValNat.mul (by omega : x + y ≠ 0) hg.ne'] at hv
  have hv' : padicValNat p (x + y) < padicValNat p (Nat.dist x y) := by omega
  by_cases hp2 : p = 2
  · subst p
    exact primeSign_eq_of_four_dvd_dist hg.ne' hxy (four_dvd_dist_of_val_lt hne hv')
  · exact primeSign_eq_of_odd_prime_dvd_dist hp hp2 hg.ne' hxy
      (dvd_of_one_le_padicValNat (by omega))

/-- Monotonicity of the finite threshold count in the untruncated valuation. -/
lemma count_mono {p K m n : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hn : n ≠ 0)
    (hv : padicValNat p m ≤ padicValNat p n) : count p K m ≤ count p K n := by
  simp only [count, padicValNat_dvd_iff_le_of_ne_one hp.ne_one hm,
    padicValNat_dvd_iff_le_of_ne_one hp.ne_one hn]
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> norm_num
  omega

/-- The real sign associated with the binary leading-unit color. -/
noncomputable def sign (p a : ℕ) : ℝ := if primeSign p a then 1 else -1

lemma sign_mem (p a : ℕ) : sign p a = -1 ∨ sign p a = 1 := by
  unfold sign
  split_ifs <;> simp

lemma sign_mul_sign (p a b : ℕ) :
    sign p a * sign p b = if primeSign p a = primeSign p b then 1 else -1 := by
  unfold sign
  cases primeSign p a <;> cases primeSign p b <;> norm_num

/-- One sign vector simultaneously switches the prime kernel at every integer cutoff. -/
lemma kernel_switch {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (K : ℕ) :
    sign p a * sign p b * kernel p K a b = |kernel p K a b| := by
  by_cases hab : a = b
  · subst b
    rw [sign_mul_sign, if_pos rfl, one_mul, abs_of_nonneg (kernel_diag_nonneg p K a)]
  have hd : Nat.dist a b ≠ 0 := (Nat.dist_pos_of_ne hab).ne'
  have hs : a + b ≠ 0 := by omega
  rcases lt_trichotomy (padicValNat p (Nat.dist a b)) (padicValNat p (a + b)) with
    hv | hv | hv
  · rw [sign_mul_sign, if_neg (primeSign_ne_of_dist_val_lt hp ha hb hab hv)]
    have hcount := count_mono (K := K) hp hd hs hv.le
    have hnonpos : kernel p K a b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.log_natCast_nonneg _) (sub_nonpos.mpr hcount)
    rw [abs_of_nonpos hnonpos]
    ring
  · have hcount : count p K (Nat.dist a b) = count p K (a + b) :=
      le_antisymm (count_mono hp hd hs hv.le) (count_mono hp hs hd hv.ge)
    simp only [kernel, hcount, sub_self, mul_zero, abs_zero]
  · rw [sign_mul_sign, if_pos (primeSign_eq_of_add_val_lt hp ha hb hab hv), one_mul]
    have hcount := count_mono (K := K) hp hs hd hv.le
    have hnonneg : 0 ≤ kernel p K a b :=
      mul_nonneg (Real.log_natCast_nonneg _) (sub_nonneg.mpr hcount)
    exact (abs_of_nonneg hnonneg).symm

end SumSupport.Valuation
