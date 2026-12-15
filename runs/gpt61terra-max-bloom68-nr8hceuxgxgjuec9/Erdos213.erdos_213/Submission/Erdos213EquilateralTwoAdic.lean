import Submission.Erdos213InertPrime

/-!
A two-adic rigidity lemma for characteristic-three triangles.  If one side
is divisible by 2^k, the squares of the other two sides are congruent
modulo 2^k.  This is stronger than merely saying that their valuations agree.
-/
namespace Erdos213EquilateralTwoAdic
open Erdos213ParityResearch Erdos213CharacteristicGap Erdos213InertPrime
open scoped EuclideanGeometry

lemma char_three_even_delta (A B D T W : ℤ) (hA : Even A)
    (h : 3*(4*A^2*B^2 - (T*A^2+D)^2) = W^2) : Even D := by
  by_contra hn
  have hodd : Odd D := Int.not_even_iff_odd.mp hn
  have heven : Even (T*A^2) := by
    have hh : Even (A^2) := by simpa only [pow_two] using hA.mul_right A
    exact hh.mul_left T
  have hodd' : Odd (T*A^2+D) := heven.add_odd hodd
  have h8 := congrArg (fun x : ℤ => (x : ZMod 8)) h
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at h8
  have hd : ((T : ZMod 8)*(A : ZMod 8)^2+(D : ZMod 8))^2 = 1 := by
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow] using odd_sq_mod8 _ hodd'
  have hzero : (4 : ZMod 8)*(A : ZMod 8)^2 = 0 := by
    rcases even_sq_mod8 A hA with ha | ha <;> rw [ha] <;> decide
  rw [hzero, zero_mul, zero_sub, hd] at h8
  have h5 : (5 : ZMod 8) = (W : ZMod 8)^2 := by
    calc
      (5 : ZMod 8) = 3 * (-(1 : ZMod 8)) := by decide
      _ = (W : ZMod 8)^2 := h8
  rcases square_mod8_cases (W : ZMod 8) with hw | hw | hw
  · rw [hw] at h5
    exact (by decide : (5 : ZMod 8) ≠ 0) h5
  · rw [hw] at h5
    exact (by decide : (5 : ZMod 8) ≠ 1) h5
  · rw [hw] at h5
    exact (by decide : (5 : ZMod 8) ≠ 4) h5

/-- A characteristic-three Heron relation forces a congruence of squared
side lengths to the full 2-adic depth of the third side. -/
theorem two_power_dvd_square_difference (a b c w : ℤ)
    (hchar : 3*heronSq (a^2) (b^2) (c^2) = w^2)
    (k : ℕ) (ha : (2 : ℤ)^k ∣ a) : (2 : ℤ)^k ∣ b^2-c^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m : ℤ := (2 : ℤ)^k
    have hm : m ≠ 0 := pow_ne_zero k (by norm_num)
    have hpow : m ∣ (2 : ℤ)^(k+1) := by
      dsimp [m]
      rw [pow_succ]
      exact dvd_mul_right _ _
    have ham : m ∣ a := dvd_trans hpow ha
    have hdm : m ∣ b^2-c^2 := ih ham
    let A : ℤ := a / m
    let D : ℤ := (b^2-c^2) / m
    have hA : Even A := by
      apply even_iff_two_dvd.mpr
      exact quotient_divisible_of_next_dvd 2 a k (by norm_num) ha
    have ha' : a = m*A := by
      dsimp [A]
      rw [mul_comm]
      exact (Int.ediv_mul_cancel ham).symm
    have hd' : b^2-c^2 = m*D := by
      dsimp [D]
      rw [mul_comm]
      exact (Int.ediv_mul_cancel hdm).symm
    have hid : heronSq (a^2) (b^2) (c^2) = 4*a^2*b^2 - (a^2+(b^2-c^2))^2 := by
      simp only [heronSq]
      ring
    rw [hid,ha',hd'] at hchar
    have hnorm : m^2 * (3*(4*A^2*b^2-(m*A^2+D)^2)) = w^2 := by
      calc
        _ = 3*(4*(m*A)^2*b^2-((m*A)^2+m*D)^2) := by ring
        _ = w^2 := hchar
    have hwm : m ∣ w := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp ⟨_,hnorm.symm⟩
    obtain ⟨W,hW⟩ := hwm
    have hnorm' : 3*(4*A^2*b^2-(m*A^2+D)^2) = W^2 := by
      rw [hW] at hnorm
      have he : m^2 * (3*(4*A^2*b^2-(m*A^2+D)^2)) = m^2*W^2 := by nlinarith [hnorm]
      exact mul_left_cancel₀ (pow_ne_zero 2 hm) he
    have hD : Even D := char_three_even_delta A b D m W hA hnorm'
    apply next_dvd_of_quotient_divisible 2 (b^2-c^2) k hdm
    exact even_iff_two_dvd.mp hD

/-- Two odd square roots modulo 2^(j+2) agree up to sign modulo 2^(j+1). -/
theorem odd_square_roots_mod_two_power (j : ℕ) (b c : ℤ) (hb : Odd b) (hc : Odd c)
    (h : (2 : ℤ)^(j+2) ∣ b^2-c^2) :
    (2 : ℤ)^(j+1) ∣ b-c ∨ (2 : ℤ)^(j+1) ∣ b+c := by
  have hsub := even_iff_two_dvd.mp (hb.sub_odd hc)
  have hadd := even_iff_two_dvd.mp (hb.add_odd hc)
  obtain ⟨u,hu⟩ := hsub
  obtain ⟨v,hv⟩ := hadd
  have heq : u+v = b := by nlinarith only [hu,hv]
  have hprod : (2 : ℤ)^j ∣ u*v := by
    have hh : 4*(2 : ℤ)^j ∣ 4*(u*v) := by
      have he : (2 : ℤ)^(j+2) = 4*(2 : ℤ)^j := by rw [pow_add]; norm_num; ring
      rw [←he]
      have he' : b^2-c^2 = 4*(u*v) := by
        calc
          _ = (b-c)*(b+c) := by ring
          _ = 4*(u*v) := by rw [hu,hv]; ring
      simpa only [he'] using h
    exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hh
  by_cases hou : Odd u
  · have hvdiv : (2 : ℤ)^j ∣ v :=
      (Int.isCoprime_two_left.mpr hou).pow_left.dvd_of_dvd_mul_left hprod
    right
    obtain ⟨q,hq⟩ := hvdiv
    rw [hv,hq,pow_succ]
    exact ⟨q, by ring⟩
  · have heu : Even u := Int.not_odd_iff_even.mp hou
    have hov : Odd v := by
      obtain ⟨r,hr⟩ := heu
      obtain ⟨t,ht⟩ := hb
      refine ⟨t-r, ?_⟩
      omega
    have hudiv : (2 : ℤ)^j ∣ u :=
      (Int.isCoprime_two_left.mpr hov).pow_left.dvd_of_dvd_mul_right hprod
    left
    obtain ⟨q,hq⟩ := hudiv
    rw [hu,hq,pow_succ]
    exact ⟨q, by ring⟩

#print axioms char_three_even_delta
#print axioms two_power_dvd_square_difference
#print axioms odd_square_roots_mod_two_power
end Erdos213EquilateralTwoAdic
