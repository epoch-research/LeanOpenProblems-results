import Submission.Erdos672FourCubicFactorDescent

/-!
# Prime-power descent for the positive cubic square system

If `A` is a prime power, the coprime mixed outer roots force one of those
roots to be 1.  Writing `d=2b-c` and factoring the difference of cubes
`d*((2b)^2+2bc+c^2)=9*A^3`, the prime-power hypothesis and positivity imply
that `d` divides 9.  Modulo 3, `d` is 3 or 9.  The former makes `b` divide
5 and contradicts the resulting polynomial; the latter contradicts
`3 ∤ A`.  Hence neither `A` nor `B` is a prime power.  This does not rule
out solutions with both coordinates supported on multiple primes.
-/
namespace Erdos672FourCubicPrimePowerDescent
open Erdos672FourCubicFactorDescent Erdos672FourCubicSizeSieve
  Erdos672FourCubicSquareStep Erdos672FourCubicSquareSystem

/-- A prime-power outer product forces the second outer root to be 1. -/
theorem square_prime_power_A_shape (A B S T : ℕ)
    (hA : 0<A) (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2)
    (hpow : IsPrimePow A) :
    ∃ b c : ℕ, B=b*c ∧ 1<A ∧ 1<b ∧ b<c ∧
      2*b^3=1+3*A^3 ∧ 9*A^3+c^3=8*b^3 := by
  obtain ⟨a,b,c,e,hAe,hBe,ha,he,hb,hbc,hae,hbcop,h1,h2⟩ :=
    square_system_factor_structure A B S T hA hTpos hTS hodd hAB hB3 hS hT
  have hd : A∣a ∨ A∣e := (hae.isPrimePow_dvd_mul hpow).mp (by rw [←hAe])
  have he1 : e=1 := by
    rcases hd with hd | hd
    · have hh := Nat.le_of_dvd (by omega : 0<a) hd
      rw [hAe] at hh
      nlinarith
    · have hh := Nat.le_of_dvd he hd
      rw [hAe] at hh
      nlinarith
  have haA : a=A := by rw [hAe,he1]; simp
  subst a
  subst e
  refine ⟨b,c,hBe,ha,hb,hbc,?_,h2⟩
  simpa using h1

private theorem cube_zmod3 (x : ZMod 3) : x^3=x := by revert x; decide

/-- No prime power `a`, coprime to `b*c` and to 6, can satisfy this
positive simultaneous mixed system with the other outer root equal to 1. -/
theorem no_prime_power_with_outer_one (a b c : ℕ)
    (ha : 1<a) (hb : 1<b) (hc : b<c)
    (hodd : ¬2∣a) (ha3 : ¬3∣a) (habc : a.Coprime (b*c))
    (hapow : IsPrimePow a)
    (h1 : 2*b^3=1+3*a^3) (h2 : 9*a^3+c^3=8*b^3) : False := by
  obtain ⟨p,k,hp,hk,hpa⟩ := (isPrimePow_nat_iff a).mp hapow
  have hpd : p∣a := by rw [←hpa]; exact dvd_pow_self p (by omega)
  have hp3 : ¬p∣3 := by
    intro hh
    have h : p=3 := ((Nat.dvd_prime Nat.prime_three).mp hh).resolve_left hp.ne_one
    subst p
    exact ha3 hpd
  have hcpos : 0<c := by omega
  have hbpos : 0<b := by omega
  have ha3pos : 0<a^3 := by positivity
  have hxy3 : c^3 < (2*b)^3 := by nlinarith only [h2,ha3pos]
  have hxy : c<2*b := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_left hh 3
    omega
  let d : ℕ := 2*b-c
  have hdpos : 0<d := by dsimp [d]; omega
  have hsum : d+c=2*b := by dsimp [d]; omega
  let Q : ℕ := (2*b)^2+(2*b)*c+c^2
  have hpoly : d*Q+c^3=(2*b)^3 := by
    dsimp [Q]
    rw [←hsum]
    ring
  have hfact : d*Q=9*a^3 := by nlinarith only [hpoly,h2]
  have hdDvd : d∣9*a^3 := ⟨Q,hfact.symm⟩
  have hb_lt : b<2*a := by
    by_contra! hh
    have hpow := Nat.pow_le_pow_left hh 3
    nlinarith only [hpow,h1,ha3pos]
  have ha_ge : 3≤a := by
    by_contra! hh
    have ha2 : a=2 := by omega
    have htwo : 2∣a := by rw [ha2]
    exact hodd htwo
  have ha2bound : 9≤a^2 := by
    have hh := Nat.pow_le_pow_left ha_ge 2
    norm_num at hh
    exact hh
  have hamul := Nat.mul_le_mul_left a ha2bound
  have halarge : 4*a ≤ a^3 := by nlinarith only [hamul]
  have hdsmall : d<4*a := by omega
  have hpd_not : ¬p∣d := by
    intro hp_d
    have hpQ : ¬p∣Q := by
      intro hp_Q
      have hpc : ¬p∣c := by
        intro hpc
        have hpBC : p∣b*c := dvd_mul_of_dvd_right hpc b
        have hh := Nat.dvd_gcd hpd hpBC
        rw [habc.gcd_eq_one] at hh
        exact hp.not_dvd_one hh
      let : Fact p.Prime := ⟨hp⟩
      have hcne : (c:ZMod p)≠0 := by
        intro hh
        exact hpc ((ZMod.natCast_eq_zero_iff c p).mp hh)
      have h3ne : (3:ZMod p)≠0 := by
        intro hh
        exact hp3 ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hh))
      have hd0 : (d:ZMod p)=0 := (ZMod.natCast_eq_zero_iff d p).mpr hp_d
      have hQ0 : (Q:ZMod p)=0 := (ZMod.natCast_eq_zero_iff Q p).mpr hp_Q
      have hsumz : (d:ZMod p)+(c:ZMod p)=2*(b:ZMod p) := by
        simpa using congrArg (fun n : ℕ => (n:ZMod p)) hsum
      have hxc : 2*(b:ZMod p)=(c:ZMod p) := by rw [hd0] at hsumz; simpa using hsumz.symm
      have hQz : (Q:ZMod p)=3*(c:ZMod p)^2 := by
        dsimp [Q]
        push_cast
        rw [hxc]
        ring
      rw [hQ0] at hQz
      exact (mul_ne_zero h3ne (pow_ne_zero 2 hcne)) hQz.symm
    have hpcop : p.Coprime Q := hp.coprime_iff_not_dvd.mpr hpQ
    have haQ : a.Coprime Q := by rw [←hpa]; exact hpcop.pow_left k
    have haQ3 : (a^3).Coprime Q := haQ.pow_left 3
    have hadiv : a^3 ∣ d*Q := by rw [hfact]; exact dvd_mul_left (a^3) 9
    have had : a^3 ∣ d := haQ3.dvd_of_dvd_mul_right hadiv
    have hle := Nat.le_of_dvd hdpos had
    omega
  have hdcop : d.Coprime a := by
    rw [←hpa]
    exact (hp.coprime_iff_not_dvd.mpr hpd_not).symm.pow_right k
  have hd9 : d∣9 := (hdcop.pow_right 3).dvd_of_dvd_mul_right hdDvd
  have hd3 : 3∣d := by
    have h2z : 9*(a:ZMod 3)^3+(c:ZMod 3)^3=8*(b:ZMod 3)^3 := by
      simpa using congrArg (fun n : ℕ => (n:ZMod 3)) h2
    have hsumz : (d:ZMod 3)+(c:ZMod 3)=2*(b:ZMod 3) := by
      simpa using congrArg (fun n : ℕ => (n:ZMod 3)) hsum
    simp only [cube_zmod3] at h2z
    have h9 : (9:ZMod 3)=0 := by decide
    have h8 : (8:ZMod 3)=2 := by decide
    rw [h9,h8] at h2z
    simp only [zero_mul,zero_add] at h2z
    have hd0 : (d:ZMod 3)=0 := by
      rw [h2z] at hsumz
      linear_combination hsumz
    exact (ZMod.natCast_eq_zero_iff d 3).mp hd0
  have hds : d=3 ∨ d=9 := by
    have hle := Nat.le_of_dvd (by decide : 0<9) hd9
    interval_cases d <;> norm_num at *
  rcases hds with hd3eq | hd9eq
  · have heq : c+3=2*b := by omega
    have hc3 : c^3=2*b^3+3 := by nlinarith only [h1,h2]
    have heqz' : (c:ℤ)+3=2*(b:ℤ) := by exact_mod_cast heq
    have heqz : (c:ℤ)=2*(b:ℤ)-3 := by linarith
    have hc3z : (c:ℤ)^3=2*(b:ℤ)^3+3 := by exact_mod_cast hc3
    rw [heqz] at hc3z
    have hpolz : (b:ℤ)^3+9*(b:ℤ)=6*(b:ℤ)^2+5 := by nlinarith only [hc3z]
    have hpol : b^3+9*b=6*b^2+5 := by exact_mod_cast hpolz
    have hbdiv : b∣6*b^2+5 := by
      rw [←hpol]
      exact dvd_add (dvd_pow (dvd_refl b) (by decide)) (dvd_mul_of_dvd_right (dvd_refl b) 9)
    have hb5 : b∣5 := by
      have hh := Nat.dvd_sub hbdiv (dvd_mul_of_dvd_right (dvd_pow (dvd_refl b) (by decide : 2≠0)) 6)
      simpa using hh
    have hb5eq : b=5 := ((Nat.dvd_prime Nat.prime_five).mp hb5).resolve_left (by omega)
    rw [hb5eq] at hpol
    norm_num at hpol
  · have heq : 2*b=c+9 := by omega
    have hQ3 : 3∣Q := by
      refine ⟨c^2+9*c+27,?_⟩
      dsimp [Q]
      rw [heq]
      ring
    have hQa : Q=a^3 := by rw [hd9eq] at hfact; omega
    rw [hQa] at hQ3
    exact ha3 (Nat.prime_three.dvd_of_dvd_pow hQ3)


/-- In the exact square system, the outer variable `A` is not a prime power. -/
theorem square_system_A_not_prime_power (A B S T : ℕ)
    (hA : 0<A) (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ¬ IsPrimePow A := by
  intro hpow
  obtain ⟨b,c,hBe,ha,hb,hbc,h1,h2⟩ :=
    square_prime_power_A_shape A B S T hA hTpos hTS hodd hAB hB3 hS hT hpow
  have ha3cast := (quotient_restrictions A B S T hTpos hTS hodd hAB hB3 hS hT).1
  have ha3 : ¬3∣A := by
    intro hh
    have hz : (A:ZMod 3)=0 := (ZMod.natCast_eq_zero_iff A 3).mpr hh
    rw [hz] at ha3cast
    exact (by decide : (0:ZMod 3)≠2) ha3cast
  have hcop : A.Coprime (b*c) := by simpa [←hBe] using hAB
  exact no_prime_power_with_outer_one A b c ha hb hbc hodd ha3 hcop hpow h1 h2

/-- Both quotient variables in the putative positive system have at least
two distinct prime factors. -/
theorem square_system_neither_coordinate_prime_power (A B S T : ℕ)
    (hA : 0<A) (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ¬IsPrimePow A ∧ ¬IsPrimePow B :=
  ⟨square_system_A_not_prime_power A B S T hA hTpos hTS hodd hAB hB3 hS hT,
   square_system_B_not_prime_power A B S T hA hTpos hTS hodd hAB hB3 hS hT⟩

/-- The outer-factor argument is also available directly for a positive
mixed-root certificate, before reconstructing the square system. -/
theorem mixed_outer_product_not_prime_power (a b c e : ℕ)
    (ha : 0<a) (he : 0<e) (hodd : ¬2∣a*e) (ha3 : ¬3∣a*e)
    (hcop : (a*e).Coprime (b*c))
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    ¬IsPrimePow (a*e) := by
  intro hpow
  obtain ⟨hagt,hbgt,hbc⟩ := mixed_positive_factor_structure a b c e ha he h1 h2
  have hae := mixed_outer_coprime a b c e hodd hcop h1
  have hd : a*e∣a ∨ a*e∣e := (hae.isPrimePow_dvd_mul hpow).mp (dvd_refl _)
  have he1 : e=1 := by
    rcases hd with hd | hd
    · have hh := Nat.le_of_dvd ha hd
      nlinarith
    · have hh := Nat.le_of_dvd he hd
      nlinarith
  subst e
  have haodd : ¬2∣a := by simpa using hodd
  have ha3' : ¬3∣a := by simpa using ha3
  have hcop' : a.Coprime (b*c) := by simpa using hcop
  have hpow' : IsPrimePow a := by simpa using hpow
  exact no_prime_power_with_outer_one a b c hagt hbgt hbc haodd ha3' hcop' hpow'
    (by simpa using h1) h2

#print axioms square_prime_power_A_shape
#print axioms no_prime_power_with_outer_one
#print axioms square_system_A_not_prime_power
#print axioms square_system_neither_coordinate_prime_power
#print axioms mixed_outer_product_not_prime_power
end Erdos672FourCubicPrimePowerDescent
