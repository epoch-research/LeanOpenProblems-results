import Submission.Erdos672FourCubicFactorDescent
import Submission.Erdos672FourCubicReciprocity

/-!
# Cubic roots modulo the full factors of the square system

The mixed equations and coprimality imply that 2 has a cube root modulo
`A=a*e` itself.  The two coprime middle factors `b,c` of `B` separately
have cube roots of 3 and 6.  These imply root conditions at *every divisor*
of the respective numbers.  They are necessary conditions, not a solution
of the positive square system.
-/
namespace Erdos672FourCubicCompositeResidues
open Erdos672FourCubicFactorDescent Erdos672FourCubicSizeSieve

private theorem root_from_multiple {R : Type*} [CommRing R] (x y k : R)
    (hy : IsUnit y) (h : x^3=k*y^3) : ∃ z : R, z^3=k := by
  let v : R := ↑hy.unit⁻¹
  have hv : y*v=1 := hy.mul_val_inv
  refine ⟨x*v,?_⟩
  calc
    (x*v)^3=x^3*v^3 := by ring
    _=k*y^3*v^3 := by rw [h]
    _=k*(y*v)^3 := by ring
    _=k := by rw [hv]; ring

/-- The root of 2 can be chosen modulo the entire product a*e, not just
modulo individual primes. -/
theorem mixed_cube_root_two_mod_outer (a b c e : ℕ)
    (hodd : ¬2∣a*e) (hcop : (a*e).Coprime (b*c))
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    ∃ x : ZMod (a*e), x^3=2 := by
  have hae : a.Coprime e := mixed_outer_coprime a b c e hodd hcop h1
  have hba : b.Coprime a := (hcop.symm.of_dvd_left (dvd_mul_right b c)).of_dvd_right (dvd_mul_right a e)
  have hbe : b.Coprime e := (hcop.symm.of_dvd_left (dvd_mul_right b c)).of_dvd_right (dvd_mul_of_dvd_right (dvd_refl e) a)
  have hbaunit : IsUnit (b:ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hba
  have hbeunit : IsUnit (b:ZMod e) := (ZMod.isUnit_iff_coprime b e).mpr hbe
  have ha1 : 2*(b:ZMod a)^3=(e:ZMod a)^3 := by
    have hh := congrArg (fun x : ℕ => (x:ZMod a)) h1
    simpa using hh
  obtain ⟨x,hx⟩ := root_from_multiple (e:ZMod a) (b:ZMod a) 2 hbaunit ha1.symm
  have he1 : 2*(b:ZMod e)^3=3*(a:ZMod e)^3 := by
    have hh := congrArg (fun x : ℕ => (x:ZMod e)) h1
    simpa using hh
  have he2 : 9*(a:ZMod e)^3+(c:ZMod e)^3=8*(b:ZMod e)^3 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod e)) h2
  have he3 : (c:ZMod e)^3=2*(b:ZMod e)^3 := by
    linear_combination he2+3*he1
  obtain ⟨y,hy⟩ := root_from_multiple (c:ZMod e) (b:ZMod e) 2 hbeunit he3
  let f := ZMod.chineseRemainder hae
  refine ⟨f.symm (x,y),?_⟩
  apply f.injective
  simp only [map_pow, RingEquiv.apply_symm_apply, map_ofNat, Prod.ext_iff]
  exact ⟨hx,hy⟩

/-- In the exact square system, 2 is a cube modulo the whole `A`. -/
theorem square_system_cube_root_two_mod_A (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ∃ x : ZMod A, x^3=2 := by
  obtain ⟨a,b,c,e,hAe,hBe,hcop,h1,h2⟩ :=
    root_certificate A B S T hTpos hTS hodd hAB hB3 hS hT
  have hodd' : ¬2∣a*e := by simpa [←hAe] using hodd
  rw [hAe]
  exact mixed_cube_root_two_mod_outer a b c e hodd' hcop h1 h2

/-- The same root exists modulo every divisor of the actual `A`. -/
theorem square_system_two_cube_at_every_A_divisor (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ∀ r : ℕ, r∣A → ∃ x : ZMod r, x^3=2 := by
  have hh := square_system_cube_root_two_mod_A A B S T hTpos hTS hodd hAB hB3 hS hT
  exact Erdos672FourCubicReciprocity.root_at_divisor A 2 3 (by simpa using hh)



/-- If `x^3=k^2` and `k` is a unit, then `k` is a cube. -/
private theorem cube_root_of_unit_square {R : Type*} [CommRing R] (k x : R)
    (hk : IsUnit k) (hx : x^3=k^2) : ∃ y : R, y^3=k := by
  let z : R := ↑hk.unit⁻¹
  have hz : k*z=1 := hk.mul_val_inv
  refine ⟨x^2*z,?_⟩
  calc
    (x^2*z)^3=(x^3)^2*z^3 := by ring
    _=(k^2)^2*z^3 := by rw [hx]
    _=k*(k*z)^3 := by ring
    _=k := by rw [hz]; ring

/-- The coprime middle factors have cube roots of 3 and 6, respectively,
modulo the full factors, not merely modulo their prime divisors. -/
theorem mixed_cubic_roots_mod_middle_factors (a b c e : ℕ)
    (hodd : ¬2∣a*e) (hcop : (a*e).Coprime (b*c)) (hB3 : ¬3∣b*c)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3) :
    (∃ x : ZMod b, x^3=3) ∧ (∃ y : ZMod c, y^3=6) := by
  have hab : a.Coprime b := (hcop.of_dvd_left (dvd_mul_right a e)).of_dvd_right (dvd_mul_right b c)
  have hec : e.Coprime c :=
    (hcop.of_dvd_left (dvd_mul_of_dvd_right (dvd_refl e) a)).of_dvd_right
      (dvd_mul_of_dvd_right (dvd_refl c) b)
  have haunit : IsUnit (a:ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hab
  have heunit : IsUnit (e:ZMod c) := (ZMod.isUnit_iff_coprime e c).mpr hec
  have hc2 : ¬2∣c := by
    intro hc2
    have hc3 : 2∣c^3 := dvd_pow hc2 (by decide)
    have hb3 : 2∣8*b^3 := by exact ⟨4*b^3,by ring⟩
    have ha9 : 2∣9*a^3 := by
      have hh := Nat.dvd_sub (h2 ▸ hb3) hc3
      simpa using hh
    have ha2 : 2∣a := Nat.prime_two.dvd_of_dvd_pow
      ((Nat.prime_two.dvd_mul.mp ha9).resolve_left (by decide))
    exact hodd (dvd_mul_of_dvd_left ha2 e)
  have hc3 : ¬3∣c := by
    intro hh
    exact hB3 (dvd_mul_of_dvd_right hh b)
  have h6c : (6:ℕ).Coprime c := by
    have h2c := Nat.prime_two.coprime_iff_not_dvd.mpr hc2
    have h3c := Nat.prime_three.coprime_iff_not_dvd.mpr hc3
    convert h2c.mul_left h3c using 1
  have h6unit : IsUnit (6:ZMod c) := (ZMod.isUnit_iff_coprime 6 c).mpr h6c
  have h1b : 2*(b:ZMod b)^3=(e:ZMod b)^3+3*(a:ZMod b)^3 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod b)) h1
  have h3b : (-(e:ZMod b))^3=3*(a:ZMod b)^3 := by
    have hb0 : (b:ZMod b)=0 := by simp
    rw [hb0] at h1b
    linear_combination h1b
  have h1c : 2*(b:ZMod c)^3=(e:ZMod c)^3+3*(a:ZMod c)^3 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod c)) h1
  have h2c : 9*(a:ZMod c)^3+(c:ZMod c)^3=8*(b:ZMod c)^3 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod c)) h2
  have h36c : (-(3*(a:ZMod c)))^3=(6:ZMod c)^2*(e:ZMod c)^3 := by
    have hc0 : (c:ZMod c)=0 := by simp
    rw [hc0] at h2c
    linear_combination 9*h2c+36*h1c
  obtain ⟨x,hx⟩ := root_from_multiple (-(3*(a:ZMod c))) (e:ZMod c)
    ((6:ZMod c)^2) heunit h36c
  exact ⟨root_from_multiple (-(e:ZMod b)) (a:ZMod b) 3 haunit h3b,
    cube_root_of_unit_square (6:ZMod c) x h6unit hx⟩

/-- A putative `B` splits into nontrivial coprime factors; every divisor of
one sees 3 as a cube, and every divisor of the other sees 6 as a cube. -/
theorem square_system_B_factor_root_restrictions (A B S T : ℕ)
    (hA : 0<A) (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ∃ b c : ℕ, B=b*c ∧ 1<b ∧ b<c ∧ b.Coprime c ∧
      (∀ r : ℕ, r∣b → ∃ x : ZMod r, x^3=3) ∧
      (∀ r : ℕ, r∣c → ∃ x : ZMod r, x^3=6) := by
  obtain ⟨a,b,c,e,hAe,hBe,ha,he,hb,hbc,hae,hbcop,h1,h2⟩ :=
    square_system_factor_structure A B S T hA hTpos hTS hodd hAB hB3 hS hT
  have hcop : (a*e).Coprime (b*c) := by simpa [←hAe,←hBe] using hAB
  have hodd' : ¬2∣a*e := by simpa [←hAe] using hodd
  have hB3' : ¬3∣b*c := by simpa [←hBe] using hB3
  obtain ⟨hb3,hc6⟩ := mixed_cubic_roots_mod_middle_factors a b c e hodd' hcop hB3' h1 h2
  exact ⟨b,c,hBe,hb,hbc,hbcop,
    Erdos672FourCubicReciprocity.root_at_divisor b 3 3 (by simpa using hb3),
    Erdos672FourCubicReciprocity.root_at_divisor c 6 3 (by simpa using hc6)⟩

#print axioms mixed_cube_root_two_mod_outer
#print axioms square_system_cube_root_two_mod_A
#print axioms square_system_two_cube_at_every_A_divisor
#print axioms mixed_cubic_roots_mod_middle_factors
#print axioms square_system_B_factor_root_restrictions
end Erdos672FourCubicCompositeResidues
