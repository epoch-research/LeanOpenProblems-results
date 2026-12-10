import Submission.Defs

/-! # Local tests at a prime power for reduced sums and differences -/

namespace Erdos126.Smooth

private theorem gcd_mul_num (x y : ℕ) : x.gcd y * num x y = x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)

private theorem gcd_mul_num_swap (x y : ℕ) : x.gcd y * num y x = y := by
  rw [Nat.gcd_comm x y, gcd_mul_num]

private theorem num_pos {x y : ℕ} (hx : 0 < x) : 0 < num x y :=
  Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) (Nat.gcd_pos_of_pos_left y hx)

private theorem rsum_ne_zero {x y : ℕ} (hx : 0 < x) : rsum x y ≠ 0 :=
  (Nat.add_pos_left (num_pos hx) _).ne'

private theorem rdiff_ne_zero {x y : ℕ} (hne : x ≠ y) : rdiff x y ≠ 0 := by
  have hnum : num x y ≠ num y x := by
    intro he
    apply hne
    calc
      x = x.gcd y * num x y := (gcd_mul_num x y).symm
      _ = x.gcd y * num y x := by rw [he]
      _ = y := gcd_mul_num_swap x y
  unfold rdiff
  omega

private theorem lab_mul {p j g a : ℕ} (hg : g ≠ 0) (ha : a ≠ 0) :
    lab p j (g * a) = (g.factorization p + a.factorization p,
      (unitPart p g : ZMod (p ^ j)) * (unitPart p a : ZMod (p ^ j))) := by
  unfold lab unitPart
  rw [Nat.ordCompl_mul, Nat.cast_mul, Nat.factorization_mul hg ha, Finsupp.add_apply]

/-- After cancellation of the common stripped unit of `g`, the reduced residues themselves
can be compared. If exactly one of `a,b` is divisible by `p`, both tests fail: the
valuations differ, and only one residue is a unit. -/
private theorem lab_tests_of_coprime {p j g a b : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hg : g ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b) :
    (lab p j (g * a) = lab p j (g * b) ↔ (a : ZMod (p ^ j)) = b) ∧
    (lab p j (g * a) = opp (lab p j (g * b)) ↔ (a : ZMod (p ^ j)) = -(b : ZMod (p ^ j))) := by
  have hu : IsUnit (unitPart p g : ZMod (p ^ j)) :=
    (ZMod.isUnit_iff_coprime _ _).2 ((Nat.coprime_ordCompl hp hg).symm.pow_right j)
  simp only [lab_mul hg ha, lab_mul hg hb, opp, Prod.mk.injEq, Nat.add_left_cancel_iff,
    ← mul_neg, hu.mul_right_inj]
  by_cases h : p ∣ a ↔ p ∣ b
  · have hna : ¬p ∣ a := fun hd => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hd (h.mp hd))
    have hnb : ¬p ∣ b := fun hd => hna (h.mpr hd)
    simp [unitPart, Nat.factorization_eq_zero_of_not_dvd hna,
      Nat.factorization_eq_zero_of_not_dvd hnb]
  · have hv : a.factorization p ≠ b.factorization p := by
      intro he
      apply h
      rw [hp.dvd_iff_one_le_factorization ha, hp.dvd_iff_one_le_factorization hb, he]
    have hnu : ¬(IsUnit (a : ZMod (p ^ j)) ↔ IsUnit (b : ZMod (p ^ j))) := by
      intro he
      apply h
      simpa only [ZMod.isUnit_natCast_iff_not_dvd_pow hp hj, not_not] using he.not
    have heq : (a : ZMod (p ^ j)) ≠ b := fun he => hnu (he ▸ Iff.rfl)
    have hopp : (a : ZMod (p ^ j)) ≠ -(b : ZMod (p ^ j)) := fun he =>
      hnu (by rw [he, IsUnit.neg_iff])
    simp [hv, heq, hopp]

private theorem cast_eq_iff_dvd_gap (a b m : ℕ) :
    (a : ZMod m) = b ↔ m ∣ max a b - min a b := by
  rw [← ZMod.natCast_eq_zero_iff]
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_left hab, Nat.cast_sub hab, sub_eq_zero, eq_comm]
  · rw [max_eq_left hba, min_eq_right hba, Nat.cast_sub hba, sub_eq_zero]

private theorem cast_eq_neg_iff_dvd_add (a b m : ℕ) :
    (a : ZMod m) = -(b : ZMod m) ↔ m ∣ a + b := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg]

private theorem lab_tests {p j x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) (hj : 1 ≤ j) :
    (lab p j x = lab p j y ↔ p ^ j ∣ rdiff x y) ∧
    (lab p j x = opp (lab p j y) ↔ p ^ j ∣ rsum x y) := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hc : (num x y).Coprime (num y x) := by
    simpa only [num, Nat.gcd_comm y x] using Nat.coprime_div_gcd_div_gcd hg
  have tests := lab_tests_of_coprime hp hj hg.ne' (num_pos hx).ne' (num_pos hy).ne' hc
  rw [gcd_mul_num, gcd_mul_num_swap] at tests
  exact ⟨tests.1.trans (cast_eq_iff_dvd_gap ..), tests.2.trans (cast_eq_neg_iff_dvd_add ..)⟩

private theorem sum_layer_indicators {t L : ℕ} (ht : t ≤ L) :
    (∑ j ∈ Finset.Icc 1 L, if j ≤ t then (1 : ℝ) else 0) = t := by
  have hset : (Finset.Icc 1 L).filter (fun j => j ≤ t) = Finset.Icc 1 t := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  simp [Finset.sum_boole, hset]

/-- Summing the layer tests counts each valuation once for every power it contains. -/
theorem sum_ker_eq {p x y L : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (hs : (rsum x y).factorization p ≤ L) (hd : (rdiff x y).factorization p ≤ L) :
    (∑ j ∈ Finset.Icc 1 L, ker p j x y) =
      ((rdiff x y).factorization p : ℝ) - ((rsum x y).factorization p : ℝ) := by
  calc
    (∑ j ∈ Finset.Icc 1 L, ker p j x y) = ∑ j ∈ Finset.Icc 1 L,
        ((if j ≤ (rdiff x y).factorization p then (1 : ℝ) else 0) -
         (if j ≤ (rsum x y).factorization p then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨heq, hopp⟩ := lab_tests hp hx hy (Finset.mem_Icc.mp hj).1
      simp only [ker, heq, hopp, hp.pow_dvd_iff_le_factorization (rdiff_ne_zero hne),
        hp.pow_dvd_iff_le_factorization (rsum_ne_zero (y := y) hx)]
    _ = _ := by rw [Finset.sum_sub_distrib, sum_layer_indicators hd, sum_layer_indicators hs]

/-- Divisibility of the reduced sum forces opposite labels. -/
theorem lab_opp_of_le {p j a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hj : 1 ≤ j)
    (hle : j ≤ (rsum a b).factorization p) : lab p j b = opp (lab p j a) := by
  apply (lab_tests hp hb ha hj).2.mpr
  rw [show rsum b a = rsum a b from Nat.add_comm ..,
    hp.pow_dvd_iff_le_factorization (rsum_ne_zero ha)]
  exact hle

/-- On the diagonal the reduced sum is `2`, whose valuation is exactly `eps p`. -/
theorem lab_ne_opp_self {p j x : ℕ} (hp : p.Prime) (hx : 0 < x) (hj : eps p < j) :
    lab p j x ≠ opp (lab p j x) := by
  intro he
  have hd := (lab_tests hp hx hx (by omega : 1 ≤ j)).2.mp he
  have h₂ : p ^ j ∣ 2 := by simpa [rsum, num, Nat.div_self hx] using hd
  have hle := (hp.pow_dvd_iff_le_factorization (by decide : 2 ≠ 0)).mp h₂
  apply hj.not_ge
  simpa [Nat.prime_two.factorization, Finsupp.single_apply, eps, eq_comm] using hle

end Erdos126.Smooth
