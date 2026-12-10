import FormalConjecturesUtil

/-!
# Local essential-prime transfer through a rational Möbius identity

Negative valuations on two spokes force a positive valuation on the leaf difference/sum
ratio. This treats the prime two without a separate parity argument.
-/

set_option autoImplicit false

namespace Erdos126Local

/-- The p-adic transfer underlying the essential-star determinant tail. -/
lemma mobius_transfer {p : ℕ} [Fact p.Prime] {u v : ℚ} {e : ℤ}
    (he : 0 < e) (hu : padicValRat p u ≤ -e) (hv : padicValRat p v ≤ -e)
    (huv : u ≠ v) :
    e ≤ padicValRat p ((v - u) / (1 - u * v)) := by
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
    omega
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hv
    omega
  have hprod : padicValRat p (u * v) = padicValRat p u + padicValRat p v :=
    padicValRat.mul hu0 hv0
  have huv1 : u * v ≠ 1 := by
    intro h
    rw [h, padicValRat.one] at hprod
    omega
  have hd : 1 - u * v ≠ 0 := sub_ne_zero.mpr huv1.symm
  have hn : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hvalden : padicValRat p (1 - u * v) =
      padicValRat p u + padicValRat p v := by
    have hz : -(u * v) + 1 ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using hd
    have hh := padicValRat.add_eq_of_lt (p := p) hz
      (neg_ne_zero.mpr (mul_ne_zero hu0 hv0)) (one_ne_zero : (1 : ℚ) ≠ 0)
      (by rw [padicValRat.neg, hprod, padicValRat.one]; omega)
    simpa [sub_eq_add_neg, add_comm, hprod] using hh
  have hvalnum : min (padicValRat p v) (padicValRat p u) ≤ padicValRat p (v - u) := by
    have hh := padicValRat.min_le_padicValRat_add (p := p)
      (q := v) (r := -u) (by simpa [sub_eq_add_neg] using hn)
    simpa [sub_eq_add_neg] using hh
  rw [padicValRat.div hn hd, hvalden]
  omega

/-- Application to positive rational vertices, with no dyadic exception. -/
lemma star_transfer {p : ℕ} [Fact p.Prime] {b x y : ℚ} {e : ℤ}
    (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (he : 0 < e)
    (hbx : padicValRat p ((b - x) / (b + x)) ≤ -e)
    (hby : padicValRat p ((b - y) / (b + y)) ≤ -e) :
    e ≤ padicValRat p ((x - y) / (x + y)) := by
  let u : ℚ := (b - x) / (b + x)
  let v : ℚ := (b - y) / (b + y)
  have hbx0 : b + x ≠ 0 := (add_pos hb hx).ne'
  have hby0 : b + y ≠ 0 := (add_pos hb hy).ne'
  have hxy0 : x + y ≠ 0 := (add_pos hx hy).ne'
  have hnum : v - u = 2 * b * (x - y) / ((b + x) * (b + y)) := by
    dsimp [u, v]
    field_simp
    ring
  have hden : 1 - u * v = 2 * b * (x + y) / ((b + x) * (b + y)) := by
    dsimp [u, v]
    field_simp
    ring
  have hnu : v - u ≠ 0 := by
    rw [hnum]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb.ne')
      (sub_ne_zero.mpr hxy)) (mul_ne_zero hbx0 hby0)
  have huv : u ≠ v := (sub_ne_zero.mp hnu).symm
  have hident : (v - u) / (1 - u * v) = (x - y) / (x + y) := by
    rw [hnum, hden]
    field_simp
  rw [← hident]
  exact mobius_transfer he hbx hby huv

/-- A denominator prime has zero numerator valuation. -/
lemma val_eq_neg_den_of_den_pos {p : ℕ} [hp : Fact p.Prime] {u : ℚ}
    (hden : 0 < padicValNat p u.den) :
    padicValRat p u = -(padicValNat p u.den : ℤ) := by
  have hpd : p ∣ u.den := (dvd_iff_padicValNat_ne_zero u.den_ne_zero).mpr (by omega)
  have hpn : ¬ p ∣ u.num.natAbs := by
    intro h
    apply hp.out.not_dvd_one
    have hh : p ∣ Nat.gcd u.num.natAbs u.den := Nat.dvd_gcd h hpd
    rwa [u.reduced.gcd_eq_one] at hh
  have hv := padicValNat.eq_zero_of_not_dvd hpn
  simp only [padicValRat, padicValInt, hv, Nat.cast_zero, zero_sub]

/-- A rational with nonnegative valuation has p-free reduced denominator. -/
lemma not_dvd_den_of_nonneg {p : ℕ} [hp : Fact p.Prime] {u : ℚ}
    (hu : 0 ≤ padicValRat p u) : ¬ p ∣ u.den := by
  intro h
  have hd := one_le_padicValNat_of_dvd u.den_ne_zero h
  have hv := val_eq_neg_den_of_den_pos (p := p) (by omega : 0 < padicValNat p u.den)
  omega

/-- The reduced denominator of the real difference/sum ratio is the essential part. -/
lemma ratio_den_eq (a b : ℕ) (hab : a + b ≠ 0) :
    (((a : ℚ) - b) / ((a : ℚ) + b)).den =
      (a + b) / Nat.gcd (a + b) (Nat.dist a b) := by
  have hdist : ((a : ℤ) - b).natAbs = Nat.dist a b := by
    rcases le_total a b with h | h
    · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.dist_eq_sub_of_le h]
    · rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.dist_eq_sub_of_le_right h]
  have hr : ((a : ℚ) - b) / ((a : ℚ) + b) =
      Rat.divInt ((a : ℤ) - b) ((a + b : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  have habZ : ((a + b : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hab
  rw [hr, Rat.den_divInt, if_neg habZ]
  simp only [Int.gcd, Int.natAbs_natCast, hdist]

/-- Essential exponents on two spokes transfer to their leaf ratio and erase p
from its essential denominator. -/
theorem essential_star_transfer {p b x y e : ℕ} (hp : p.Prime)
    (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (he : 0 < e)
    (hex : e ≤ padicValNat p ((b + x) / Nat.gcd (b + x) (Nat.dist b x)))
    (hey : e ≤ padicValNat p ((b + y) / Nat.gcd (b + y) (Nat.dist b y))) :
    (e : ℤ) ≤ padicValRat p (((x : ℚ) - y) / ((x : ℚ) + y)) ∧
    ¬ p ∣ (x + y) / Nat.gcd (x + y) (Nat.dist x y) := by
  let : Fact p.Prime := ⟨hp⟩
  have hbx0 : b + x ≠ 0 := by omega
  have hby0 : b + y ≠ 0 := by omega
  rw [← ratio_den_eq b x hbx0] at hex
  rw [← ratio_den_eq b y hby0] at hey
  have hbxv := val_eq_neg_den_of_den_pos (p := p) (by omega :
    0 < padicValNat p (((b : ℚ) - x) / ((b : ℚ) + x)).den)
  have hbyv := val_eq_neg_den_of_den_pos (p := p) (by omega :
    0 < padicValNat p (((b : ℚ) - y) / ((b : ℚ) + y)).den)
  have htrans := star_transfer (p := p) (b := (b : ℚ)) (x := (x : ℚ)) (y := (y : ℚ))
    (e := (e : ℤ)) (by exact_mod_cast hb) (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by exact_mod_cast hxy) (by exact_mod_cast he) (by omega) (by omega)
  refine ⟨htrans, ?_⟩
  rw [← ratio_den_eq x y (by omega)]
  exact not_dvd_den_of_nonneg (by omega)

#print axioms essential_star_transfer

end Erdos126Local

