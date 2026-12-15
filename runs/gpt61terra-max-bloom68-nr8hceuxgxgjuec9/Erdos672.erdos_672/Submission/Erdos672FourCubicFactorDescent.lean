import Submission.Erdos672FourCubicSizeSieve

/-!
# Factor restrictions for the remaining cubic square system

The two square equations reconstruct a primitive AP and hence the two mixed
cubic equations.  Here we use their *integral factorization*, rather than
only congruences of the original four terms.  Positivity forces the two
middle roots to be >1; they are coprime, so the corresponding system
variable `B` is not a prime power.  We also obtain universal cubic-residue
conditions at primes dividing the *actual* system variables `A` and `B`.
These are necessary conditions, not the nonexistence of the square system.
-/

namespace Erdos672FourCubicFactorDescent
open Erdos672FourCubicPartial Erdos672FourCubicRows
  Erdos672FourCubicSquareSystem Erdos672FourCubicGlobalReduction
  Erdos672FourCubicSquareStep Erdos672FourCubicSizeSieve
  Erdos672FourCubicStepPrime

/-- Two positive cubes never differ by nine.  The positivity of the smaller
cube is essential: signed cubes `2^3 - (-1)^3` do differ by nine. -/
theorem positive_cubes_not_nine_apart (x y : ℕ) (hy : 0<y) :
    x^3 ≠ y^3+9 := by
  intro h
  have hxy : y<x := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left hh 3
    omega
  have hpow := Nat.pow_le_pow_left (show y+1≤x by omega) 3
  have hylt : y<2 := by
    by_contra! hh
    have hsq := Nat.pow_le_pow_left hh 2
    nlinarith only [hpow,h,hsq,hh]
  have hy1 : y=1 := by omega
  subst y
  have hxlt : x<3 := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left hh 3
    norm_num at hp h
    omega
  interval_cases x <;> norm_num at h

/-- The two interior cubic roots in a primitive mixed profile are coprime. -/
theorem mixed_middle_coprime (a b c e : ℕ)
    (hcop : (a*e).Coprime (b*c)) (hB3 : ¬3∣b*c)
    (h2 : 9*a^3+c^3=8*b^3) : b.Coprime c := by
  by_contra hh
  obtain ⟨p,hp,hpb,hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hpB : p∣b*c := dvd_mul_of_dvd_left hpb c
  have hp3 : ¬ p∣3 := by
    intro h
    have heq : p=3 := ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one
    subst p
    exact hB3 hpB
  have hp9 : ¬ p∣9 := by
    intro h
    have h' : p∣3^2 := by norm_num at h ⊢; exact h
    exact hp3 (hp.dvd_of_dvd_pow h')
  have hpA : p∣a := by
    have hb3 : p∣8*b^3 := dvd_mul_of_dvd_right (dvd_pow hpb (by decide)) _
    have hc3 : p∣c^3 := dvd_pow hpc (by decide)
    have h9 : p∣9*a^3 := by
      have hh := Nat.dvd_sub (h2 ▸ hb3) hc3
      simpa using hh
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h9).resolve_left hp9)
  have hpAE : p∣a*e := dvd_mul_of_dvd_left hpA e
  have hd := Nat.dvd_gcd hpAE hpB
  rw [hcop.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

/-- The two outer roots are also coprime when their product is odd. -/
theorem mixed_outer_coprime (a b c e : ℕ)
    (hodd : ¬2∣a*e) (hcop : (a*e).Coprime (b*c))
    (h1 : 2*b^3=e^3+3*a^3) : a.Coprime e := by
  by_contra hh
  obtain ⟨p,hp,hpa,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hpA : p∣a*e := dvd_mul_of_dvd_left hpa e
  have hp2 : ¬p∣2 := by
    intro h
    have heq : p=2 := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
    subst p
    exact hodd hpA
  have hpB : p∣b*c := by
    have hdiv : p∣2*b^3 := by
      rw [h1]
      exact dvd_add (dvd_pow hpe (by decide))
        (dvd_mul_of_dvd_right (dvd_pow hpa (by decide)) _)
    have hpb : p∣b := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hdiv).resolve_left hp2)
    exact dvd_mul_of_dvd_left hpb c
  have hd := Nat.dvd_gcd hpA hpB
  rw [hcop.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

/-- Positivity and the two exact mixed equations force three of the four
roots to be nonunits; the remaining root `e` may not be discarded. -/
theorem mixed_positive_factor_structure (a b c e : ℕ)
    (ha : 0<a) (he : 0<e)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    1<a ∧ 1<b ∧ b<c := by
  have ha3 : 0<a^3 := pow_pos ha _
  have he3 : 0<e^3 := pow_pos he _
  have hb : 0<b := by
    by_contra! hh
    have hb0 : b=0 := by omega
    simp [hb0] at h1
    omega
  have hc : 0<c := by
    by_contra! hh
    have hc0 : c=0 := by omega
    have hceq : c^3=2*b^3+3*e^3 := by nlinarith only [h1,h2]
    simp [hc0] at hceq
    omega
  have hbgt : 1<b := by
    by_contra! hh
    have hb1 : b=1 := by omega
    rw [hb1] at h1
    norm_num at h1
    omega
  have hbc : b<c := by
    have hceq : c^3=2*b^3+3*e^3 := by nlinarith only [h1,h2]
    by_contra! hh
    have hhpow := Nat.pow_le_pow_left hh 3
    have hb3 : 0<b^3 := pow_pos hb _
    nlinarith only [hceq,hhpow,he3,hb3]
  have hagt : 1<a := by
    by_contra! hh
    have ha1 : a=1 := by omega
    rw [ha1] at h2
    have heq : (2*b)^3=c^3+9 := by nlinarith only [h2]
    exact positive_cubes_not_nine_apart (2*b) c hc heq
  exact ⟨hagt,hbgt,hbc⟩

/-- A hypothetical square-system solution has a decomposition of its actual
variables into four positive roots, with `a,e` and `b,c` separately coprime. -/
theorem square_system_factor_structure (A B S T : ℕ)
    (hA : 0<A) (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ∃ a b c e : ℕ, A=a*e ∧ B=b*c ∧ 1<a ∧ 0<e ∧ 1<b ∧ b<c ∧
      a.Coprime e ∧ b.Coprime c ∧
      2*b^3=e^3+3*a^3 ∧ 9*a^3+c^3=8*b^3 := by
  obtain ⟨a,b,c,e,hAeq,hBeq,hcop,h1,h2⟩ :=
    root_certificate A B S T hTpos hTS hodd hAB hB3 hS hT
  have hapos : 0<a := by
    by_contra! hh
    have hh' : a=0 := by omega
    simp [hAeq,hh'] at hA
  have hepos : 0<e := by
    by_contra! hh
    have hh' : e=0 := by omega
    simp [hAeq,hh'] at hA
  obtain ⟨ha,hb,hbc⟩ := mixed_positive_factor_structure a b c e hapos hepos h1 h2
  have hodd' : ¬2∣a*e := by simpa [←hAeq] using hodd
  have hB3' : ¬3∣b*c := by simpa [←hBeq] using hB3
  exact ⟨a,b,c,e,hAeq,hBeq,ha,hepos,hb,hbc,
    mixed_outer_coprime a b c e hodd' hcop h1,
    mixed_middle_coprime a b c e hcop hB3' h2,h1,h2⟩

/-- An exact primitive positive square-system solution cannot have a prime
power in the `B` coordinate. -/
theorem square_system_B_not_prime_power (A B S T : ℕ)
    (hA : 0<A) (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ¬ IsPrimePow B := by
  obtain ⟨a,b,c,e,hAe,hBe,ha,he,hb,hbc,hae,hcop,h1,h2⟩ :=
    square_system_factor_structure A B S T hA hTpos hTS hodd hAB hB3 hS hT
  intro hpow
  rw [hBe] at hpow
  have hdiv : b*c∣b ∨ b*c∣c :=
    (hcop.isPrimePow_dvd_mul hpow).mp (dvd_refl _)
  rcases hdiv with h | h
  · have hsize := Nat.le_of_dvd (by omega : 0<b) h
    have hc : 1<c := by omega
    have hmul : b < b*c := by nlinarith
    omega
  · have hsize := Nat.le_of_dvd (by omega : 0<c) h
    have hmul : c < b*c := by nlinarith
    omega


/-- A divisor of one factor in a coprime pair is nonzero in any prime field
whose characteristic divides the other factor. -/
private theorem cast_ne_zero_of_cross_coprime {A B r p : ℕ}
    (hp : p.Prime) (hcop : A.Coprime B) (hpB : p∣B) (hrA : r∣A) :
    (r:ZMod p) ≠ 0 := by
  intro hr
  have hpr : p∣r := (ZMod.natCast_eq_zero_iff r p).mp hr
  have hpA : p∣A := dvd_trans hpr hrA
  have hh := Nat.dvd_gcd hpA hpB
  rw [hcop.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

/-- For each prime dividing `a*e`, the two mixed equations force 2 to be a
cube modulo that prime.  This uses the exact integral factorization and the
coprimality of the two products; it is not a fixed-modulus sieve. -/
theorem mixed_outer_prime_has_cube_root_two (a b c e p : ℕ)
    (hp : p.Prime) (hcop : (a*e).Coprime (b*c)) (hpA : p∣a*e)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    ∃ x : ZMod p, x^3=2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hb : (b:ZMod p) ≠ 0 :=
    cast_ne_zero_of_cross_coprime hp hcop.symm hpA (dvd_mul_right b c)
  have h1z : 2*(b:ZMod p)^3=(e:ZMod p)^3+3*(a:ZMod p)^3 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod p)) h1
  have h2z : 9*(a:ZMod p)^3+(c:ZMod p)^3=8*(b:ZMod p)^3 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod p)) h2
  rcases hp.dvd_mul.mp hpA with hpa | hpe
  · have ha0 : (a:ZMod p)=0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
    rw [ha0] at h1z
    have heq : (e:ZMod p)^3=2*(b:ZMod p)^3 := by simpa using h1z.symm
    refine ⟨(e:ZMod p)/(b:ZMod p),?_⟩
    rw [div_pow,heq]
    field_simp
  · have he0 : (e:ZMod p)=0 := (ZMod.natCast_eq_zero_iff e p).mpr hpe
    rw [he0] at h1z
    have heq : (c:ZMod p)^3=2*(b:ZMod p)^3 := by
      linear_combination h2z+3*h1z
    refine ⟨(c:ZMod p)/(b:ZMod p),?_⟩
    rw [div_pow,heq]
    field_simp

/-- For each prime dividing `b*c`, at least one of 3 and 6 is a cubic
residue.  More precisely, 3 is a cube at primes of `b`, and 6 at primes of
`c`.  This condition is global in the unknown prime. -/
theorem mixed_middle_prime_cubic_dichotomy (a b c e p : ℕ)
    (hp : p.Prime) (hcop : (a*e).Coprime (b*c)) (hpB : p∣b*c)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    (∃ x : ZMod p, x^3=3) ∨ (∃ x : ZMod p, x^3=6) := by
  let : Fact p.Prime := ⟨hp⟩
  have ha : (a:ZMod p) ≠ 0 :=
    cast_ne_zero_of_cross_coprime hp hcop hpB (dvd_mul_right a e)
  have he : (e:ZMod p) ≠ 0 :=
    cast_ne_zero_of_cross_coprime hp hcop hpB (dvd_mul_of_dvd_right (dvd_refl e) a)
  have h1z : 2*(b:ZMod p)^3=(e:ZMod p)^3+3*(a:ZMod p)^3 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod p)) h1
  have h2z : 9*(a:ZMod p)^3+(c:ZMod p)^3=8*(b:ZMod p)^3 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod p)) h2
  rcases hp.dvd_mul.mp hpB with hpb | hpc
  · left
    have hb0 : (b:ZMod p)=0 := (ZMod.natCast_eq_zero_iff b p).mpr hpb
    rw [hb0] at h1z
    have heq : (-(e:ZMod p))^3=3*(a:ZMod p)^3 := by
      linear_combination h1z
    refine ⟨(-(e:ZMod p))/(a:ZMod p),?_⟩
    rw [div_pow,heq]
    field_simp
  · right
    by_cases h6 : (6:ZMod p)=0
    · exact ⟨0,by simp [h6]⟩
    · have hc0 : (c:ZMod p)=0 := (ZMod.natCast_eq_zero_iff c p).mpr hpc
      rw [hc0] at h2z
      have heq : (-(3*(a:ZMod p)))^3=(6:ZMod p)^2*(e:ZMod p)^3 := by
        linear_combination 9*h2z+36*h1z
      exact cube_root_of_square 6 (-(3*(a:ZMod p))) (e:ZMod p) h6 he heq

/-- The variable-prime properties transfer to the actual `A` and `B` of any
solution of the exact positive primitive square system. -/
theorem square_system_AB_prime_cube_restrictions (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    (∀ p : ℕ, p.Prime → p∣A → ∃ x : ZMod p, x^3=2) ∧
    (∀ p : ℕ, p.Prime → p∣B →
      (∃ x : ZMod p, x^3=3) ∨ (∃ x : ZMod p, x^3=6)) := by
  obtain ⟨a,b,c,e,hAe,hBe,hcop,h1,h2⟩ :=
    root_certificate A B S T hTpos hTS hodd hAB hB3 hS hT
  constructor
  · intro p hp hpa
    rw [hAe] at hpa
    exact mixed_outer_prime_has_cube_root_two a b c e p hp hcop hpa h1 h2
  · intro p hp hpb
    rw [hBe] at hpb
    exact mixed_middle_prime_cubic_dichotomy a b c e p hp hcop hpb h1 h2

/-- Any prime for which 2 is a noncube cannot divide `A`. -/
theorem square_system_A_avoids_noncube_two (A B S T p : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2)
    (hp : p.Prime) (hnoncube : ∀ x : ZMod p, x^3≠2) : ¬p∣A := by
  intro hdiv
  obtain ⟨x,hx⟩ := (square_system_AB_prime_cube_restrictions A B S T
    hTpos hTS hodd hAB hB3 hS hT).1 p hp hdiv
  exact hnoncube x hx

/-- Any prime for which neither 3 nor 6 is a cube cannot divide `B`. -/
theorem square_system_B_avoids_both_noncubes (A B S T p : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2)
    (hp : p.Prime) (h3 : ∀ x : ZMod p, x^3≠3)
    (h6 : ∀ x : ZMod p, x^3≠6) : ¬p∣B := by
  intro hdiv
  rcases (square_system_AB_prime_cube_restrictions A B S T
    hTpos hTS hodd hAB hB3 hS hT).2 p hp hdiv with ⟨x,hx⟩ | ⟨x,hx⟩
  · exact h3 x hx
  · exact h6 x hx

private theorem no_cube_two_mod_37 : ∀ x : ZMod 37, x^3≠2 := by decide
private theorem no_cube_three_mod_31 : ∀ x : ZMod 31, x^3≠3 := by decide
private theorem no_cube_six_mod_31 : ∀ x : ZMod 31, x^3≠6 := by decide
private theorem no_cube_three_mod_43 : ∀ x : ZMod 43, x^3≠3 := by decide
private theorem no_cube_six_mod_43 : ∀ x : ZMod 43, x^3≠6 := by decide

/-- Illustrative new divisibility exclusions for the actual variables. -/
theorem square_system_more_fixed_prime_exclusions (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ¬37∣A ∧ ¬31∣B ∧ ¬43∣B := by
  exact ⟨square_system_A_avoids_noncube_two A B S T 37 hTpos hTS hodd hAB hB3 hS hT
      (by norm_num) no_cube_two_mod_37,
    square_system_B_avoids_both_noncubes A B S T 31 hTpos hTS hodd hAB hB3 hS hT
      (by norm_num) no_cube_three_mod_31 no_cube_six_mod_31,
    square_system_B_avoids_both_noncubes A B S T 43 hTpos hTS hodd hAB hB3 hS hT
      (by norm_num) no_cube_three_mod_43 no_cube_six_mod_43⟩

#print axioms positive_cubes_not_nine_apart
#print axioms mixed_middle_coprime
#print axioms mixed_outer_coprime
#print axioms mixed_positive_factor_structure
#print axioms square_system_factor_structure
#print axioms square_system_B_not_prime_power
#print axioms mixed_outer_prime_has_cube_root_two
#print axioms mixed_middle_prime_cubic_dichotomy
#print axioms square_system_AB_prime_cube_restrictions
#print axioms square_system_more_fixed_prime_exclusions
end Erdos672FourCubicFactorDescent
