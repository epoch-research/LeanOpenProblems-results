import Submission.Erdos672FourCubicFactorDescent
import Submission.Erdos672FourCubicExactDifferencePowerExample

/-!
# A checked variable-prime obstruction to the exact-difference local model

The earlier exact-difference example passes several prime and power tests
but does not satisfy the square equations.  This file finds a further,
independent variable-prime obstruction: its `B` is divisible by 78517, at
which neither 3 nor 6 is a cube.  A kernel-checked repeated-squaring
certificate supplies the nonresidue test, avoiding a large enumeration.
-/
namespace Erdos672FourCubicFactorExample
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem pow_three_mod_78517 : (3:ZMod 78517)^26172=68263 := by
  have h2 : (3:ZMod 78517)^2=9 := by norm_num
  have h4 : (3:ZMod 78517)^4=81 := by
    calc
      (3:ZMod 78517)^4 = ((3:ZMod 78517)^2)^2 := (pow_mul _ 2 2)
      _ = (9:ZMod 78517)^2 := by rw [h2]
      _ = 81 := by
        have hm : (9^2:ℕ) ≡ 81 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (9^2) 81 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h8 : (3:ZMod 78517)^8=6561 := by
    calc
      (3:ZMod 78517)^8 = ((3:ZMod 78517)^4)^2 := (pow_mul _ 4 2)
      _ = (81:ZMod 78517)^2 := by rw [h4]
      _ = 6561 := by
        have hm : (81^2:ℕ) ≡ 6561 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (81^2) 6561 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h16 : (3:ZMod 78517)^16=19405 := by
    calc
      (3:ZMod 78517)^16 = ((3:ZMod 78517)^8)^2 := (pow_mul _ 8 2)
      _ = (6561:ZMod 78517)^2 := by rw [h8]
      _ = 19405 := by
        have hm : (6561^2:ℕ) ≡ 19405 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (6561^2) 19405 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h32 : (3:ZMod 78517)^32=65010 := by
    calc
      (3:ZMod 78517)^32 = ((3:ZMod 78517)^16)^2 := (pow_mul _ 16 2)
      _ = (19405:ZMod 78517)^2 := by rw [h16]
      _ = 65010 := by
        have hm : (19405^2:ℕ) ≡ 65010 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (19405^2) 65010 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h64 : (3:ZMod 78517)^64=44058 := by
    calc
      (3:ZMod 78517)^64 = ((3:ZMod 78517)^32)^2 := (pow_mul _ 32 2)
      _ = (65010:ZMod 78517)^2 := by rw [h32]
      _ = 44058 := by
        have hm : (65010^2:ℕ) ≡ 44058 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (65010^2) 44058 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h128 : (3:ZMod 78517)^128=10090 := by
    calc
      (3:ZMod 78517)^128 = ((3:ZMod 78517)^64)^2 := (pow_mul _ 64 2)
      _ = (44058:ZMod 78517)^2 := by rw [h64]
      _ = 10090 := by
        have hm : (44058^2:ℕ) ≡ 10090 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (44058^2) 10090 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h256 : (3:ZMod 78517)^256=50068 := by
    calc
      (3:ZMod 78517)^256 = ((3:ZMod 78517)^128)^2 := (pow_mul _ 128 2)
      _ = (10090:ZMod 78517)^2 := by rw [h128]
      _ = 50068 := by
        have hm : (10090^2:ℕ) ≡ 50068 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (10090^2) 50068 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h512 : (3:ZMod 78517)^512=70882 := by
    calc
      (3:ZMod 78517)^512 = ((3:ZMod 78517)^256)^2 := (pow_mul _ 256 2)
      _ = (50068:ZMod 78517)^2 := by rw [h256]
      _ = 70882 := by
        have hm : (50068^2:ℕ) ≡ 70882 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (50068^2) 70882 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h1024 : (3:ZMod 78517)^1024=33611 := by
    calc
      (3:ZMod 78517)^1024 = ((3:ZMod 78517)^512)^2 := (pow_mul _ 512 2)
      _ = (70882:ZMod 78517)^2 := by rw [h512]
      _ = 33611 := by
        have hm : (70882^2:ℕ) ≡ 33611 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (70882^2) 33611 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h2048 : (3:ZMod 78517)^2048=75242 := by
    calc
      (3:ZMod 78517)^2048 = ((3:ZMod 78517)^1024)^2 := (pow_mul _ 1024 2)
      _ = (33611:ZMod 78517)^2 := by rw [h1024]
      _ = 75242 := by
        have hm : (33611^2:ℕ) ≡ 75242 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (33611^2) 75242 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h4096 : (3:ZMod 78517)^4096=47313 := by
    calc
      (3:ZMod 78517)^4096 = ((3:ZMod 78517)^2048)^2 := (pow_mul _ 2048 2)
      _ = (75242:ZMod 78517)^2 := by rw [h2048]
      _ = 47313 := by
        have hm : (75242^2:ℕ) ≡ 47313 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (75242^2) 47313 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h8192 : (3:ZMod 78517)^8192=299 := by
    calc
      (3:ZMod 78517)^8192 = ((3:ZMod 78517)^4096)^2 := (pow_mul _ 4096 2)
      _ = (47313:ZMod 78517)^2 := by rw [h4096]
      _ = 299 := by
        have hm : (47313^2:ℕ) ≡ 299 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (47313^2) 299 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have h16384 : (3:ZMod 78517)^16384=10884 := by
    calc
      (3:ZMod 78517)^16384 = ((3:ZMod 78517)^8192)^2 := (pow_mul _ 8192 2)
      _ = (299:ZMod 78517)^2 := by rw [h8192]
      _ = 10884 := by
        have hm : (299^2:ℕ) ≡ 10884 [MOD 78517] := by norm_num [Nat.ModEq]
        have hh := (ZMod.natCast_eq_natCast_iff (299^2) 10884 78517).mpr hm
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  calc
    (3:ZMod 78517)^26172 = (3:ZMod 78517)^(16384+8192+1024+512+32+16+8+4) := by rfl
    _ = (3:ZMod 78517)^16384 * (3:ZMod 78517)^8192 * (3:ZMod 78517)^1024 * (3:ZMod 78517)^512 * (3:ZMod 78517)^32 * (3:ZMod 78517)^16 * (3:ZMod 78517)^8 * (3:ZMod 78517)^4 := by simp only [pow_add]
    _ = (10884:ZMod 78517) * (299:ZMod 78517) * (33611:ZMod 78517) * (70882:ZMod 78517) * (65010:ZMod 78517) * (19405:ZMod 78517) * (6561:ZMod 78517) * (81:ZMod 78517) := by rw [h16384,h8192,h1024,h512,h32,h16,h8,h4]
    _ = 68263 := by
      have hm : (10884 * 299 * 33611 * 70882 * 65010 * 19405 * 6561 * 81:ℕ) ≡ 68263 [MOD 78517] := by norm_num [Nat.ModEq]
      have hh := (ZMod.natCast_eq_natCast_iff (10884 * 299 * 33611 * 70882 * 65010 * 19405 * 6561 * 81) 68263 78517).mpr hm
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh


private theorem p78517 : Nat.Prime 78517 := by norm_num

private theorem no_cube_three_78517 (x : ZMod 78517) : x^3 ≠ 3 := by
  intro hx
  have hh := Erdos672FourCubicStepPrime.cubic_euler_criterion p78517
    (by norm_num) (by norm_num) (show (3:ZMod 78517)≠0 by decide) ⟨x,hx⟩
  have hh' : (3:ZMod 78517)^26172=1 := by simpa using hh
  rw [pow_three_mod_78517] at hh'
  have hne : (68263:ZMod 78517) ≠ 1 := by decide
  exact hne hh'

private theorem no_cube_six_78517 (x : ZMod 78517) : x^3 ≠ 6 := by
  let : Fact (Nat.Prime 78517) := ⟨p78517⟩
  intro hx
  let u : ZMod 78517 := 3902
  have hu : u ≠ 0 := by dsimp [u]; decide
  have hrat : u^3*3=2 := by dsimp [u]; norm_num <;> decide
  have hw : (x/u)^3=(3:ZMod 78517)^2*(1:ZMod 78517)^3 := by
    rw [div_pow,hx]
    field_simp
    linear_combination -3*hrat
  obtain ⟨v,hv⟩ := Erdos672FourCubicStepPrime.cube_root_of_square
    (3:ZMod 78517) (x/u) 1 (by decide) (by norm_num) hw
  exact no_cube_three_78517 v hv

/-- The explicit previously checked exact-difference model fails the new
universal prime condition at its divisor 78517. -/
theorem exact_difference_B_violates_prime_condition :
    78517 ∣ Erdos672FourCubicExactDifferencePowerExample.B ∧
    (∀ x : ZMod 78517, x^3 ≠ 3) ∧ (∀ x : ZMod 78517, x^3 ≠ 6) := by
  exact ⟨by norm_num [Erdos672FourCubicExactDifferencePowerExample.B],
    no_cube_three_78517, no_cube_six_78517⟩

/-- Therefore the exact positive square system is impossible if `B` is the
specific integer in that model.  This does not exclude other values of `B`. -/
theorem square_system_excludes_example_B (A S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime Erdos672FourCubicExactDifferencePowerExample.B)
    (hB3 : ¬3∣Erdos672FourCubicExactDifferencePowerExample.B)
    (hS : 2*Erdos672FourCubicExactDifferencePowerExample.B^3=3*A^3+S^2)
    (hT : 2*Erdos672FourCubicExactDifferencePowerExample.B^3=27*A^3+T^2) : False := by
  have hnot := Erdos672FourCubicFactorDescent.square_system_B_avoids_both_noncubes
    A Erdos672FourCubicExactDifferencePowerExample.B S T 78517
    hTpos hTS hodd hAB hB3 hS hT p78517 no_cube_three_78517 no_cube_six_78517
  exact hnot exact_difference_B_violates_prime_condition.1

#print axioms no_cube_three_78517
#print axioms no_cube_six_78517
#print axioms exact_difference_B_violates_prime_condition
#print axioms square_system_excludes_example_B
end Erdos672FourCubicFactorExample
