import Submission.Erdos672FourCubicSquareSystem

/-!
# A four-prime unit cubeclass for the mixed step

For a primitive positive four-term perfect power with exponent divisible by
three, the step is five times a **unit cube** modulo `15561 = 9*7*13*19`.
This strengthens the 2- and 3-adic unit information.  Explicit consequences
are: the step is 4 or 5 mod 9, 2 or 5 mod 7, one of 1,5,8,12 mod 13,
and one of 2,3,5,14,16,17 mod 19.  These are necessary conditions, not a
proof of global nonexistence; for instance the step 5 meets all of them.
-/
namespace Erdos672FourCubicStepResidues
open Erdos672FourCubicPartial Erdos672FourCubicRows Erdos672FourCubicLocalSharp
  Erdos672FourCubicSquareSystem Erdos672FourCubicGlobalReduction

/-- Coprimality plus equality of powers modulo `m` forces both residues to be units. -/
theorem equal_cubes_units (A B m : ℕ) (hcop : A.Coprime B)
    (h : (A:ZMod m)^3=(B:ZMod m)^3) : IsUnit (A:ZMod m) ∧ IsUnit (B:ZMod m) := by
  have hc : IsCoprime ((A:ZMod m)^3) ((B:ZMod m)^3) := hcop.cast.pow
  rw [← h] at hc
  have hA : IsUnit ((A:ZMod m)^3) := isCoprime_self.mp hc
  have huA : IsUnit (A:ZMod m) := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp hA
  have hB : IsUnit ((B:ZMod m)^3) := by rw [← h]; exact hA
  exact ⟨huA, (isUnit_pow_iff (by decide : 3 ≠ 0)).mp hB⟩

/-- The increasing mixed profile forces the step to be five times a unit cube
modulo `15561 = 9*7*13*19`. -/
theorem inc_step {n d : ℕ} (hcop : n.Coprime d)
    (h : CubeProfile n d 9 4 1 6) :
    ∃ x : ZMod 15561, IsUnit x ∧ (d:ZMod 15561)=5*x^3 := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have h2' : n+2*d=c^3 := by simpa using h2
  obtain ⟨_,hAB,_,hcubes,_,_⟩ := increasing_root_structure hcop h0 h1 h2' h3
  have hunit : IsUnit ((a*e:ℕ):ZMod 15561) := (equal_cubes_units _ _ _ hAB hcubes).1
  have ha : IsUnit (a:ZMod 15561) := by
    apply isUnit_of_mul_isUnit_left
    simpa using hunit
  have hdvd : 560196 ∣ 5*n+9*d := mixed_profile_divisible_560196 hcop ⟨a,b,c,e,h0,h1,h2,h3⟩
  have hlin : 5*n+9*d=9*(5*a^3+d) := by rw [h0]; ring
  rw [hlin] at hdvd
  have hsmall : 62244 ∣ 5*a^3+d := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0<9)).mp
    simpa using hdvd
  have hmod : 15561 ∣ 5*a^3+d := dvd_trans (by norm_num) hsmall
  have hz : 5*(a:ZMod 15561)^3+(d:ZMod 15561)=0 := by
    have hh := (ZMod.natCast_eq_zero_iff (5*a^3+d) 15561).mpr hmod
    simpa using hh
  refine ⟨-(a:ZMod 15561),ha.neg,?_⟩
  linear_combination hz

/-- The reflected mixed profile yields the same unit cubeclass. -/
theorem dec_step {n d : ℕ} (hcop : n.Coprime d)
    (h : CubeProfile n d 6 1 4 9) :
    ∃ x : ZMod 15561, IsUnit x ∧ (d:ZMod 15561)=5*x^3 := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have h1' : n+d=b^3 := by simpa using h1
  obtain ⟨_,hAB,_,hcubes,_,_⟩ := decreasing_root_structure hcop h0 h1' h2 h3
  have hunit : IsUnit ((e*a:ℕ):ZMod 15561) := (equal_cubes_units _ _ _ hAB hcubes).1
  have he : IsUnit (e:ZMod 15561) := by
    apply isUnit_of_mul_isUnit_left
    simpa using hunit
  have hdvd : 560196 ∣ 5*n+6*d := reversed_mixed_profile_divisible_560196 hcop ⟨a,b,c,e,h0,h1,h2,h3⟩
  have hlin : 5*n+6*d+9*d=9*(5*e^3) := by nlinarith only [h3]
  have hh : 5*n+6*d ≡ 0 [MOD 560196] := Nat.modEq_zero_iff_dvd.mpr hdvd
  have hh' : 9*(5*e^3) ≡ 9*d [MOD 9*62244] := by
    have hx := hh.add_right (9*d)
    simpa [hlin] using hx
  have hsmall : 5*e^3 ≡ d [MOD 62244] := Nat.ModEq.mul_left_cancel' (by decide) hh'
  have hmod : 5*e^3 ≡ d [MOD 15561] := hsmall.of_dvd (by norm_num)
  have hz := (ZMod.natCast_eq_natCast_iff (5*e^3) d 15561).mpr hmod
  refine ⟨(e:ZMod 15561),he,?_⟩
  simpa using hz.symm

/-- Necessary, not sufficient: every putative primitive positive power has
step in the unit cubeclass of five modulo 15561. -/
theorem step_cubeclass_of_product4_multiple_three {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hp : product4 n d=q^l) :
    ∃ x : ZMod 15561, IsUnit x ∧ (d:ZMod 15561)=5*x^3 := by
  rcases mixed_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h
  · exact inc_step hcop h
  · exact dec_step hcop h

private def red7 : ZMod 15561 →+* ZMod 7 := ZMod.castHom (by norm_num : 7∣15561) (ZMod 7)
private def red13 : ZMod 15561 →+* ZMod 13 := ZMod.castHom (by norm_num : 13∣15561) (ZMod 13)
private def red19 : ZMod 15561 →+* ZMod 19 := ZMod.castHom (by norm_num : 19∣15561) (ZMod 19)
private def red9 : ZMod 15561 →+* ZMod 9 := ZMod.castHom (by norm_num : 9∣15561) (ZMod 9)
private def red3 : ZMod 9 →+* ZMod 3 := ZMod.castHom (by norm_num : 3∣9) (ZMod 3)

private lemma step7_table (x : ZMod 7) (hx : x≠0) : 5*x^3=2 ∨ 5*x^3=5 := by
  revert x; decide
private lemma step13_table (x : ZMod 13) (hx : x≠0) :
    5*x^3=1 ∨ 5*x^3=5 ∨ 5*x^3=8 ∨ 5*x^3=12 := by
  revert x; decide
private lemma step19_table (x : ZMod 19) (hx : x≠0) :
    5*x^3=2 ∨ 5*x^3=3 ∨ 5*x^3=5 ∨ 5*x^3=14 ∨ 5*x^3=16 ∨ 5*x^3=17 := by
  revert x; decide
private lemma step9_table (x : ZMod 9) (hx : red3 x≠0) : 5*x^3=4 ∨ 5*x^3=5 := by
  revert x; unfold red3; decide

/-- Explicit residue consequences; these still admit positive primitive local
approximations and are not a global contradiction. -/
theorem step_residues_of_product4_multiple_three {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hp : product4 n d=q^l) :
    ((d:ZMod 9)=4 ∨ (d:ZMod 9)=5) ∧
    ((d:ZMod 7)=2 ∨ (d:ZMod 7)=5) ∧
    ((d:ZMod 13)=1 ∨ (d:ZMod 13)=5 ∨ (d:ZMod 13)=8 ∨ (d:ZMod 13)=12) ∧
    ((d:ZMod 19)=2 ∨ (d:ZMod 19)=3 ∨ (d:ZMod 19)=5 ∨
      (d:ZMod 19)=14 ∨ (d:ZMod 19)=16 ∨ (d:ZMod 19)=17) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨x,hx,hdx⟩ := step_cubeclass_of_product4_multiple_three hn hd hcop hl hp
  have h9 := congrArg red9 hdx
  have h7 := congrArg red7 hdx
  have h13 := congrArg red13 hdx
  have h19 := congrArg red19 hdx
  simp only [map_natCast,map_mul,map_pow] at h9 h7 h13 h19
  have hx9 : red3 (red9 x) ≠ 0 := ((hx.map red9).map red3).ne_zero
  have hx7 : red7 x ≠ 0 := (hx.map red7).ne_zero
  have hx13 : red13 x ≠ 0 := (hx.map red13).ne_zero
  have hx19 : red19 x ≠ 0 := (hx.map red19).ne_zero
  refine ⟨?_,?_,?_,?_⟩
  · rw [h9]; exact step9_table _ hx9
  · rw [h7]; exact step7_table _ hx7
  · rw [h13]; exact step13_table _ hx13
  · rw [h19]; exact step19_table _ hx19

#print axioms equal_cubes_units
#print axioms inc_step
#print axioms dec_step
#print axioms step_cubeclass_of_product4_multiple_three
#print axioms step_residues_of_product4_multiple_three
end Erdos672FourCubicStepResidues
