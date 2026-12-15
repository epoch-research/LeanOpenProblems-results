import Submission.Erdos672FourCubicSquareStep

/-!
# Power residue restrictions on the actual cube root
-/
namespace Erdos672FourCubicPowerResidues
open Erdos672FourCubicPartial Erdos672FourCubicSquareSystem Erdos672FourCubicSquareStep

private lemma fourth_from_cube_eq_fourth {R : Type*} [CommRing R]
    (q n : R) (hn : IsUnit n) (h : q^3=n^4) : ∃ x : R, x^4=q := by
  let z : R := ↑hn.unit⁻¹
  have hz : n*z=1 := hn.mul_val_inv
  have h3 : (q*z)^3=n := by
    rw [mul_pow,h]
    calc
      n^4*z^3 = n*(n*z)^3 := by ring
      _ = n := by rw [hz]; ring
  refine ⟨q*z,?_⟩
  calc
    (q*z)^4 = (q*z)^3*(q*z) := by ring
    _ = q := by rw [h3]; calc
      n*(q*z) = q*(n*z) := by ring
      _ = q := by rw [hz]; ring

private lemma square_from_cube_eq_square {R : Type*} [CommRing R]
    (q w : R) (hw : IsUnit w) (h : q^3=w^2) : ∃ x : R, x^2=q := by
  have hq : IsUnit q := (isUnit_pow_iff (by decide : (3:ℕ) ≠ 0)).mp (by rw [h]; exact hw.pow 2)
  let z : R := ↑hq.unit⁻¹
  have hz : q*z=1 := hq.mul_val_inv
  refine ⟨w*z,?_⟩
  calc
    (w*z)^2 = w^2*z^2 := by ring
    _ = q^3*z^2 := by rw [h]
    _ = q*(q*z)^2 := by ring
    _ = q := by rw [hz]; ring

/-- Every divisor of the step sees the cube root as a fourth power. -/
theorem fourth_power_at_each_step_divisor (n d q r : ℕ)
    (hcop : n.Coprime d) (hp : product4 n d=q^3) (hr : r∣d) :
    ∃ x : ZMod r, x^4=(q:ZMod r) := by
  have hn : IsUnit (n:ZMod r) := (ZMod.isUnit_iff_coprime n r).mpr (hcop.of_dvd_right hr)
  have hdz : (d:ZMod r)=0 := (ZMod.natCast_eq_zero_iff d r).mpr hr
  have hpz := congrArg (fun z : ℕ => (z:ZMod r)) hp
  have heq : (q:ZMod r)^3=(n:ZMod r)^4 := by
    simpa [product4, hdz, pow_succ, mul_assoc] using hpz.symm
  exact fourth_from_cube_eq_fourth (q:ZMod r) (n:ZMod r) hn heq

/-- In the exact square system, every divisor of `S` sees `6AB` as a square. -/
theorem square_at_each_S_divisor (A B S T r : ℕ)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) (hr : r∣S) :
    ∃ x : ZMod r, x^2=(6*A*B:ℕ) := by
  obtain ⟨hST,_,_,_⟩ := square_roots_coprime A B S T hodd hAB hB3 hS hT
  have hTu : IsUnit (T:ZMod r) := (ZMod.isUnit_iff_coprime T r).mpr (hST.symm.of_dvd_right hr)
  have hz : (S:ZMod r)=0 := (ZMod.natCast_eq_zero_iff S r).mpr hr
  have hSz : 2*(B:ZMod r)^3=3*(A:ZMod r)^3 := by
    have hh := congrArg (fun z : ℕ => (z:ZMod r)) hS
    simpa [hz] using hh
  have hTz : 2*(B:ZMod r)^3=27*(A:ZMod r)^3+(T:ZMod r)^2 := by
    simpa using congrArg (fun z : ℕ => (z:ZMod r)) hT
  have hdiff : (T:ZMod r)^2= -((24:ZMod r)*(A:ZMod r)^3) := by
    linear_combination hSz-hTz
  have h24Au : IsUnit ((24:ZMod r)*(A:ZMod r)^3) := by
    have hneg : IsUnit (-((24:ZMod r)*(A:ZMod r)^3)) := by
      rw [←hdiff]
      exact hTu.pow 2
    simpa using hneg.neg
  have h24u := (IsUnit.mul_iff.mp h24Au).1
  have hAu : IsUnit (A:ZMod r) := (isUnit_pow_iff (by decide : (3:ℕ) ≠ 0)).mp (IsUnit.mul_iff.mp h24Au).2
  have h23u : IsUnit ((2:ZMod r)^3*3) := by convert h24u using 1; norm_num
  have h2u : IsUnit (2:ZMod r) := (isUnit_pow_iff (by decide : (3:ℕ) ≠ 0)).mp (IsUnit.mul_iff.mp h23u).1
  have h3u : IsUnit (3:ZMod r) := (IsUnit.mul_iff.mp h23u).2
  have h18u : IsUnit (18:ZMod r) := by
    have hh := h2u.mul (h3u.pow 2)
    convert hh using 1; norm_num
  have hwu : IsUnit ((18:ZMod r)*(A:ZMod r)^3) := h18u.mul (hAu.pow 3)
  have hcubesq : (6*(A:ZMod r)*(B:ZMod r))^3=((18:ZMod r)*(A:ZMod r)^3)^2 := by
    linear_combination (108*(A:ZMod r)^3)*hSz
  have hh := square_from_cube_eq_square (6*(A:ZMod r)*(B:ZMod r))
    (18*(A:ZMod r)^3) hwu hcubesq
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh

/-- The two power conditions hold for all divisors of the corresponding root. -/
theorem square_system_root_power_restrictions (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    (∀ r : ℕ, r∣T → ∃ x : ZMod r, x^4=(6*A*B:ℕ)) ∧
    (∀ r : ℕ, r∣S → ∃ x : ZMod r, x^2=(6*A*B:ℕ)) := by
  constructor
  · intro r hr
    obtain ⟨_,hcop,_,_,hp⟩ := reconstruct A B S T hTpos hTS hodd hAB hB3 hS hT
    exact fourth_power_at_each_step_divisor _ _ _ r hcop hp hr
  · intro r hr
    exact square_at_each_S_divisor A B S T r hodd hAB hB3 hS hT hr

#print axioms fourth_power_at_each_step_divisor
#print axioms square_at_each_S_divisor
#print axioms square_system_root_power_restrictions
end Erdos672FourCubicPowerResidues
