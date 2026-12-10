import Submission.Common

namespace Erdos126Proof

/-- For a positive integer, the side of the midpoint of the normalized residue;
use modulus 4 at the prime 2. -/
def primeColor (p a : ℕ) : Bool :=
  let m := if p = 2 then 4 else p
  decide (2 * ((a / p ^ a.factorization p) % m) < m)

lemma residue_color_ne {m x y : ℕ}
    (hm : 0 < m) (_hx : x % m ≠ 0) (hy : y % m ≠ 0)
    (hmid : 2 * (x % m) ≠ m) (hdiv : m ∣ x + y) :
    decide (2 * (x % m) < m) ≠ decide (2 * (y % m) < m) := by
  have hxlt := Nat.mod_lt x hm
  have hylt := Nat.mod_lt y hm
  have hsum : (x % m + y % m) % m = 0 := by
    simpa [Nat.add_mod] using Nat.mod_eq_zero_of_dvd hdiv
  have hxy : x % m + y % m = m :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero hsum) (by omega)
  simp only [ne_eq, decide_eq_decide]
  omega

lemma primeColor_ne_of_dvd {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (_hb : b ≠ 0)
    (hdiv : p ^ a.factorization p * (if p = 2 then 4 else p) ∣ a + b) :
    primeColor p a ≠ primeColor p b := by
  let q := p ^ a.factorization p
  let m := if p = 2 then 4 else p
  let u := a / q
  let v := b / q
  have hq : 0 < q := pow_pos hp.pos _
  have hqa : q ∣ a := Nat.ordProj_dvd a p
  have hqs : q ∣ a + b := (dvd_mul_right q m).trans hdiv
  have hqb : q ∣ b := (Nat.dvd_add_iff_right hqa).mpr hqs
  have haeq : q * u = a := Nat.mul_div_cancel' hqa
  have hbeq : q * v = b := Nat.mul_div_cancel' hqb
  have hsumeq : q * (u + v) = a + b := by rw [mul_add, haeq, hbeq]
  have hmuv : m ∣ u + v := by
    have hh : q * m ∣ q * (u + v) := by simpa only [hsumeq] using hdiv
    exact Nat.dvd_of_mul_dvd_mul_left hq hh
  have hpm : p ∣ m := by
    dsimp [m]
    split_ifs with heq
    · subst p; norm_num
    · exact dvd_rfl
  have hpu : ¬p ∣ u := Nat.not_dvd_ordCompl hp ha
  have hpv : ¬p ∣ v := by
    intro hv
    exact hpu ((Nat.dvd_add_iff_left hv).mpr (hpm.trans hmuv))
  have hbcompl : b / p ^ b.factorization p = v := by
    rw [← hbeq]
    exact Nat.ordCompl_pow_mul_of_not_dvd (a.factorization p) hp hpv
  have hm : 0 < m := by
    dsimp [m]
    split_ifs
    · decide
    · exact hp.pos
  have hu : u % m ≠ 0 := by
    intro hu
    exact hpu (hpm.trans (Nat.dvd_of_mod_eq_zero hu))
  have hv : v % m ≠ 0 := by
    intro hv
    exact hpv (hpm.trans (Nat.dvd_of_mod_eq_zero hv))
  have hmid : 2 * (u % m) ≠ m := by
    by_cases heq : p = 2
    · have hu2 : u % 2 ≠ 0 := fun h => hpu (heq ▸ Nat.dvd_of_mod_eq_zero h)
      dsimp [m]
      rw [if_pos heq]
      omega
    · have hodd := hp.odd_of_ne_two heq
      have hmod : p % 2 = 1 := Nat.odd_iff.mp hodd
      dsimp [m]
      rw [if_neg heq]
      omega
  simpa only [primeColor, hbcompl] using residue_color_ne hm hu hv hmid hmuv

/-- Opposite residues which are not fixed by negation have different colors. -/
theorem primeColor_ne_of_mod_opposite {p k a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b)
    (hopp : (a : ZMod (p ^ k)) = -(b : ZMod (p ^ k)))
    (hself : (a : ZMod (p ^ k)) ≠ -(a : ZMod (p ^ k))) :
    primeColor p a ≠ primeColor p b := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hs0 : a + b ≠ 0 := by omega
  have hsum : p ^ k ∣ a + b := by
    apply (ZMod.natCast_eq_zero_iff (a + b) (p ^ k)).mp
    rw [Nat.cast_add, hopp, neg_add_cancel]
  have htwo : ¬p ^ k ∣ 2 * a := by
    intro hdvd
    have hcast : (a : ZMod (p ^ k)) + (a : ZMod (p ^ k)) = 0 := by
      simpa only [two_mul, Nat.cast_add] using
        (ZMod.natCast_eq_zero_iff (2 * a) (p ^ k)).mpr hdvd
    exact hself (eq_neg_of_add_eq_zero_left hcast)
  have hk : k ≤ (a + b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hs0).mp hsum
  have hlt : (2 * a).factorization p < k := by
    apply lt_of_not_ge
    intro hle
    exact htwo ((hp.pow_dvd_iff_le_factorization (show 2 * a ≠ 0 by omega)).mpr hle)
  have hval : (2 * a).factorization p < (a + b).factorization p := hlt.trans_le hk
  apply primeColor_ne_of_dvd hp ha0 hb0
  rw [Nat.factorization_mul (by decide) ha0, Finsupp.add_apply] at hval
  by_cases heq : p = 2
  · subst p
    simp only [Nat.prime_two.factorization_self] at hval
    have hpow : 2 ^ (a.factorization 2 + 2) ∣ a + b :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hs0).mpr (by omega)
    simpa [pow_add] using hpow
  · have hp2 : Nat.factorization 2 p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact heq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    rw [hp2, zero_add] at hval
    have hpow : p ^ (a.factorization p + 1) ∣ a + b :=
      (hp.pow_dvd_iff_le_factorization hs0).mpr (by omega)
    simpa [heq, pow_succ] using hpow

/-- The real-valued sign of the normalized-residue color. -/
def primeSign (p a : ℕ) : ℝ := if primeColor p a then 1 else -1

theorem primeSign_eq_one_or_neg_one (p a : ℕ) :
    primeSign p a = 1 ∨ primeSign p a = -1 := by
  unfold primeSign
  split <;> simp

theorem primeSign_mul_eq_neg_one_of_mod_opposite {p k a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b)
    (hopp : (a : ZMod (p ^ k)) = -(b : ZMod (p ^ k)))
    (hself : (a : ZMod (p ^ k)) ≠ -(a : ZMod (p ^ k))) :
    primeSign p a * primeSign p b = -1 := by
  have hcolor := primeColor_ne_of_mod_opposite hp ha hb hopp hself
  cases hca : primeColor p a <;> cases hcb : primeColor p b <;>
    simp_all [primeSign]

-- Foundation audit of every declaration in this helper file.
#print axioms primeColor
#print axioms residue_color_ne
#print axioms primeColor_ne_of_dvd
#print axioms primeColor_ne_of_mod_opposite
#print axioms primeSign
#print axioms primeSign_eq_one_or_neg_one
#print axioms primeSign_mul_eq_neg_one_of_mod_opposite

end Erdos126Proof
