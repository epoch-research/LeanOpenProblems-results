import Submission.Erdos672FourCubicDoubleLocal
/-!
# Primitive mixed-profile finite models satisfying both root-prime tests

The positive primitive AP in this theorem satisfies the four mixed-profile
relations and cube-product identity modulo every prescribed modulus, while
its step and central square root satisfy the exact prime-divisor and mutual
cubic-residuosity restrictions.  Its step is not in the rational cubeclasses
of 1, 2, or 5.  The AP profile and product identities are **congruences only**;
this is a finite-local barrier, not a global counterexample.
-/
namespace Erdos672FourCubicAPBothLocal
open Erdos672FourCubicDoubleLocal

/-- At every positive modulus, a positive primitive AP can satisfy the mixed
profile congruences and all the displayed exact root-prime restrictions
simultaneously.  The four profile equations are congruences only. -/
theorem positive_primitive_mixed_models_with_both_root_tests (m : ℕ) (hm : 0 < m) :
    ∃ n d S a b c e : ℕ,
      0<n ∧ 0<d ∧ n.Coprime d ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<e ∧
      S.Coprime d ∧ 2*n+3*d=3*S ∧ ¬2∣S ∧ ¬3∣S ∧ ¬2∣d ∧ ¬3∣d ∧
      IsUnit (a:ZMod m) ∧ IsUnit (b:ZMod m) ∧
      IsUnit (c:ZMod m) ∧ IsUnit (e:ZMod m) ∧
      (n:ZMod m)=9*(a:ZMod m)^3 ∧
      ((n+d:ℕ):ZMod m)=4*(b:ZMod m)^3 ∧
      ((n+2*d:ℕ):ZMod m)=(c:ZMod m)^3 ∧
      ((n+3*d:ℕ):ZMod m)=6*(e:ZMod m)^3 ∧
      (n:ZMod m)*((n+d:ℕ):ZMod m)*((n+2*d:ℕ):ZMod m)*
        ((n+3*d:ℕ):ZMod m)=(6:ZMod m)^3 ∧
      (S:ZMod 15561)=1 ∧ (d:ZMod 15561)= -5 ∧
      (∀ t : ℚ, (d:ℚ)≠t^3 ∧ (d:ℚ)≠2*t^3 ∧ (d:ℚ)≠5*t^3) ∧
      (∀ r : ℕ, r.Prime → (r∣S ∨ r∣d) →
        (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3)) ∧
      (∀ r : ℕ, r.Prime → r∣S → ∃ x : ZMod r, x^3=(d:ZMod r)) ∧
      (∀ r : ℕ, r.Prime → r∣d → ∃ x : ZMod r, x^3=(S:ZMod r)) := by
  have h2m : 0<2*m := by positivity
  obtain ⟨A,B,S,T,p,s, hA,hB,hTpos,hTS,hAodd,hAB,hB3,hST,hS2,hS3,hT2,hT3,
    hA3,hB3',hAu,hBu,hAB15,hAn,hBn,hABn,hrat,hbound,
    hp,hpmod,hs,hsmod,hTp,hSs,hS15,hT15,hS2m,hT2m,hnocube,
    heq1,heq2,hroots,hmutS,hmutT⟩ := square_finite_models_with_all_root_prime_tests (2*m) h2m
  let R := (S-T)/2
  let C := 2*m-1
  have hsmod2 : S%2=1 := by
    have hh : S%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hS2
    omega
  have htmod2 : T%2=1 := by
    have hh : T%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hT2
    omega
  have hsrepr : S=2*R+T := by dsimp [R]; omega
  have hRpos : 0<R := by dsimp [R]; omega
  have h2RT : (2*R).Coprime T := by
    apply Nat.coprime_add_self_left.mp
    simpa [←hsrepr] using hST
  have hRT : R.Coprime T := h2RT.of_dvd_left (dvd_mul_left R 2)
  have h3T : (3:ℕ).Coprime T := Nat.prime_three.coprime_iff_not_dvd.mpr hT3
  have hcop : (3*R).Coprime T := h3T.mul_left hRT
  have hdouble : ((2*R:ℕ):ZMod (2*m))=6 := by
    have hh := congrArg (fun z : ℕ => (z:ZMod (2*m))) hsrepr
    push_cast at hh
    rw [hS2m,hT2m] at hh
    push_cast
    linear_combination -hh
  have hmod : 2*R ≡ 2*3 [MOD 2*m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using hdouble
  have hRmod : R ≡ 3 [MOD m] := Nat.ModEq.mul_left_cancel' (by decide) hmod
  have hRz : (R:ZMod m)=3 := (ZMod.natCast_eq_natCast_iff R 3 m).mpr hRmod
  have hTz : (T:ZMod m)= -5 := by
    let f : ZMod (2*m) →+* ZMod m := ZMod.castHom (dvd_mul_left m 2) (ZMod m)
    have hh := congrArg f hT2m
    simpa only [map_natCast,map_neg,map_ofNat] using hh
  have hCeq : C+1=2*m := by dsimp [C]; omega
  have hCpos : 0<C := by omega
  have hCz : (C:ZMod m)= -1 := by
    have hzero : (m:ZMod m)=0 := by simp
    have hh : (C:ZMod m)+1=2*(m:ZMod m) := by
      simpa using congrArg (fun z : ℕ => (z:ZMod m)) hCeq
    rw [hzero] at hh
    linear_combination hh
  have hCunit : IsUnit (C:ZMod m) := by rw [hCz]; exact isUnit_one.neg
  have hcentral : 2*(3*R)+3*T=3*S := by rw [hsrepr]; ring
  refine ⟨3*R,T,S,1,1,C,C,by omega,hTpos,hcop,by norm_num,by norm_num,hCpos,hCpos,
    hST,hcentral,hS2,hS3,hT2,hT3,(by simp),(by simp),hCunit,hCunit,?_,?_,?_,?_,?_,
    hS15,hT15,hnocube,hroots,hmutS,hmutT⟩
  · push_cast; rw [hRz]; ring
  · push_cast; rw [hRz,hTz]; ring
  · push_cast; rw [hRz,hTz,hCz]; ring
  · push_cast; rw [hRz,hTz,hCz]; ring
  · push_cast; rw [hRz,hTz]; ring

#print axioms positive_primitive_mixed_models_with_both_root_tests
end Erdos672FourCubicAPBothLocal
