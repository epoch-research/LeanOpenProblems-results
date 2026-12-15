import Submission.Erdos672FourCubicReciprocity
/-!
# Finite approximations satisfying every displayed cube-root power test

For every positive modulus `m`, put `N = 5 * auxiliaryModulus * m`.  We
construct positive primitive data with the signed-point residues
`A = B = S = -1` and `T = -5` modulo every divisor of `N`.  Thus both square
system equations hold modulo `N`, including at all eleven auxiliary primes
and at the requested modulus.  All the stated size, nonsquare, cubeclass and
universal prime-divisor conditions hold exactly.  In fact cubing is onto
at every prime dividing either root, and `6AB` is a fourth power modulo every
divisor of either root.

The construction uses Dirichlet and the checked Jacobi-reciprocity lemma;
`S` is a prime and `T=5p` with a different prime `p`.  These are finite
congruence models only: the square equations are **not** asserted over `ℕ`.
This theorem is not a counterexample and does not establish or refute the
missing cubic case.
-/
namespace Erdos672FourCubicPowerLocalModels
open Erdos672FourCubicDoubleLocal Erdos672FourCubicStrongLocal
  Erdos672FourCubicReciprocity Erdos672FourCubicAuxiliaryLocalModels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- All specified local and size conditions remain compatible at every
modulus, including the fourth-power conditions on both chosen roots.
The two individual square equations are *only congruences*. -/
theorem finite_models_with_power_tests (m : ℕ) (hm : 0 < m) :
    let N := 5*auxiliaryModulus*m
    ∃ A B S T p s : ℕ,
      0<A ∧ 0<B ∧ 0<T ∧ T<S ∧ ¬2∣A ∧ A.Coprime B ∧ ¬3∣B ∧
      S.Coprime T ∧ ¬2∣S ∧ ¬3∣S ∧ ¬2∣T ∧ ¬3∣T ∧
      (A:ZMod 3)=2 ∧ (B:ZMod 3)=2 ∧
      IsUnit (A:ZMod 15561) ∧ IsUnit (B:ZMod 15561) ∧
      (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
      ¬IsSquare A ∧ ¬IsSquare B ∧ ¬IsSquare (A*B) ∧
      ¬IsSquare ((A:ℚ)/(B:ℚ)) ∧
      27*A^3 < 2*B^3 ∧ 2393 ≤ A ∧ 50*A < 21*B ∧ B < 3*A^2 ∧
      p.Prime ∧ p%3=2 ∧ s.Prime ∧ s%3=2 ∧ T=5*p ∧ S=s ∧
      (S:ZMod 15561)= -1 ∧ (T:ZMod 15561)= -5 ∧
      (∀ r : ℕ, r∣N →
        (A:ZMod r)= -1 ∧ (B:ZMod r)= -1 ∧
        (S:ZMod r)= -1 ∧ (T:ZMod r)= -5 ∧
        2*(B:ZMod r)^3=3*(A:ZMod r)^3+(S:ZMod r)^2 ∧
        2*(B:ZMod r)^3=27*(A:ZMod r)^3+(T:ZMod r)^2) ∧
      (∀ t : ℚ, (T:ℚ)≠t^3 ∧ (T:ℚ)≠2*t^3 ∧ (T:ℚ)≠5*t^3) ∧
      (∀ r : ℕ, r.Prime → (r∣S ∨ r∣T) →
        ∀ z : ZMod r, ∃ x : ZMod r, x^3=z) ∧
      (∀ r : ℕ, r∣T → ∃ x : ZMod r, x^4=(6*A*B:ℕ)) ∧
      (∀ r : ℕ, r∣S → ∃ x : ZMod r, x^4=(6*A*B:ℕ)) := by
  let N := 5*auxiliaryModulus*m
  change ∃ A B S T p s : ℕ, _
  have hN : 0<N := by dsimp [N,auxiliaryModulus]; positivity
  obtain ⟨A,B,S₀,T₀,p₀,s₀,hApos,hBpos,hT0pos,hT0S0,haodd,hAB,hB3,hS0T0,
    hS02,hS03,hT02,hT03,hA3,hB3',hAunit,hBunit,hAB15,hAnsq,hBnsq,hABnsq,hratnsq,hbound,
    hp0,hp03,hs0,hs03,hT0p,hS0s,hS015,hT015,hS0N,hT0N,hnocube0,heq10,heq20,
    hroots0,hmutS0,hmutT0,hAN,hBN,hAeq,hBeq⟩ :=
      square_finite_models_with_all_root_prime_tests_explicit N hN
  let Q := 3*A*B
  let M := 15561*N
  have hM : 0<M := by dsimp [M]; positivity
  have hAoddmod : A%2=1 := by
    have hh : A%2≠0 := by simpa [Nat.dvd_iff_mod_eq_zero] using haodd
    omega
  have hBoddmod : B%2=1 := by rw [hBeq]; omega
  have hQodd : Odd Q := by
    dsimp [Q]
    simpa only [mul_assoc] using (by decide : Odd (3:ℕ)).mul ((Nat.odd_iff.mpr hAoddmod).mul (Nat.odd_iff.mpr hBoddmod))
  obtain ⟨p,hp5,hp,hp3,hp8,hpM,hfourp⟩ := prime_neg_one_with_fourth_root Q M 5 hQodd hM
  obtain ⟨s,hsT,hs,hs3,hs8,hsM,hfours⟩ := prime_neg_one_with_fourth_root Q M (5*p) hQodd hM
  let S := s
  let T := 5*p
  have hNdiv : N∣M := by dsimp [M]; exact dvd_mul_left N _
  have h15div : 15561∣M := by dsimp [M]; exact dvd_mul_right 15561 _
  have h5div : 5∣N := by dsimp [N]; exact ⟨auxiliaryModulus*m,by ring⟩
  have cast_down (x K L : ℕ) (hKL : K∣L) (hx : (x:ZMod L)= -1) : (x:ZMod K)= -1 := by
    let f : ZMod L →+* ZMod K := ZMod.castHom hKL (ZMod K)
    have hh := congrArg f hx
    simpa only [map_natCast,map_neg,map_one] using hh
  have hpN : (p:ZMod N)= -1 := cast_down p N M hNdiv hpM
  have hsN : (s:ZMod N)= -1 := cast_down s N M hNdiv hsM
  have hp15 : (p:ZMod 15561)= -1 := cast_down p 15561 M h15div hpM
  have hs15 : (s:ZMod 15561)= -1 := cast_down s 15561 M h15div hsM
  have hA5 : (A:ZMod 5)= -1 := cast_down A 5 N h5div hAN
  have hB5 : (B:ZMod 5)= -1 := cast_down B 5 N h5div hBN
  have hq5 : ((6*A*B:ℕ):ZMod 5)=1 := by push_cast; rw [hA5,hB5]; decide
  have hSpos : 0<S := by dsimp [S]; omega
  have hTpos : 0<T := by dsimp [T]; positivity
  have hTS : T<S := by dsimp [T,S]; exact hsT
  have hS2 : ¬2∣S := by
    dsimp [S]
    intro hh
    have hh := (Nat.dvd_prime hs).mp hh
    rcases hh with hh | hh <;> omega
  have hS3 : ¬3∣S := by
    dsimp [S]
    intro hh
    have hh := Nat.mod_eq_zero_of_dvd hh
    omega
  have hp2 : ¬2∣p := by
    intro hh
    have hh := (Nat.dvd_prime hp).mp hh
    rcases hh with hh | hh <;> omega
  have hp3not : ¬3∣p := by
    intro hh
    have hh := Nat.mod_eq_zero_of_dvd hh
    omega
  have hT2 : ¬2∣T := by
    dsimp [T]
    exact Nat.prime_two.not_dvd_mul (by norm_num) hp2
  have hT3 : ¬3∣T := by
    dsimp [T]
    exact Nat.prime_three.not_dvd_mul (by norm_num) hp3not
  have hST : S.Coprime T := by
    dsimp [S,T]
    exact hs.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by positivity) hsT)
  have hS15 : (S:ZMod 15561)= -1 := hs15
  have hT15 : (T:ZMod 15561)= -5 := by dsimp [T]; push_cast; rw [hp15]; ring
  have hSN : (S:ZMod N)= -1 := hsN
  have hTN : (T:ZMod N)= -5 := by dsimp [T]; push_cast; rw [hpN]; ring
  have hAmin : 2393 ≤ A := by rw [hAeq]; omega
  have hratio : 50*A < 21*B := by rw [hBeq]; nlinarith
  have hupper : B < 3*A^2 := by
    rw [hBeq]
    have h2A : 2*A ≤ A^2 := by nlinarith only [hAmin]
    nlinarith only [h2A,hAmin]
  have hcong : ∀ r : ℕ, r∣N →
        (A:ZMod r)= -1 ∧ (B:ZMod r)= -1 ∧
        (S:ZMod r)= -1 ∧ (T:ZMod r)= -5 ∧
        2*(B:ZMod r)^3=3*(A:ZMod r)^3+(S:ZMod r)^2 ∧
        2*(B:ZMod r)^3=27*(A:ZMod r)^3+(T:ZMod r)^2 := by
    intro r hr
    have hAr := cast_down A r N hr hAN
    have hBr := cast_down B r N hr hBN
    have hSr := cast_down S r N hr hSN
    have hTr : (T:ZMod r)= -5 := by
      let f : ZMod N →+* ZMod r := ZMod.castHom hr (ZMod r)
      have hh := congrArg f hTN
      simpa only [map_natCast,map_neg,map_ofNat] using hh
    refine ⟨hAr,hBr,hSr,hTr,?_,?_⟩
    · rw [hAr,hBr,hSr]; ring
    · rw [hAr,hBr,hTr]; ring
  have hnocube : ∀ t : ℚ, (T:ℚ)≠t^3 ∧ (T:ℚ)≠2*t^3 ∧ (T:ℚ)≠5*t^3 := by
    intro t
    have h1 := five_mul_prime_not_small_multiple_cube p 1 hp hp5 (by decide) (by omega) t
    have h2 := five_mul_prime_not_small_multiple_cube p 2 hp hp5 (by decide) (by omega) t
    have h5 := five_mul_prime_not_small_multiple_cube p 5 hp hp5 (by decide) hp5 t
    dsimp [T]
    push_cast
    exact ⟨by simpa using h1,by simpa using h2,by simpa using h5⟩
  have hallcube : ∀ r : ℕ, r.Prime → (r∣S ∨ r∣T) →
      ∀ z : ZMod r, ∃ x : ZMod r, x^3=z := by
    intro r hr hdiv z
    have hcases : r=s ∨ r=5 ∨ r=p := by
      rcases hdiv with hd | hd
      · left
        exact ((Nat.dvd_prime hs).mp (by simpa [S] using hd)).resolve_left hr.ne_one
      · have hd' : r∣5*p := by simpa [T] using hd
        rcases hr.dvd_mul.mp hd' with h5 | hp'
        · right; left
          exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hr.ne_one
        · right; right
          exact ((Nat.dvd_prime hp).mp hp').resolve_left hr.ne_one
    rcases hcases with hcase | hcase | hcase
    · subst r; exact cube_surjective_mod_three_two s hs hs3 z
    · subst r; exact cube_surjective_mod_three_two 5 (by decide) (by decide) z
    · subst r; exact cube_surjective_mod_three_two p hp hp3 z
  have heq : 2*Q=6*A*B := by dsimp [Q]; ring
  have hfourp' : ∃ x : ZMod p, x^4=(6*A*B:ℕ) := by simpa only [heq] using hfourp
  have hfours' : ∃ x : ZMod s, x^4=(6*A*B:ℕ) := by simpa only [heq] using hfours
  have hfourT : ∃ x : ZMod T, x^4=(6*A*B:ℕ) := by
    dsimp [T]
    exact fourth_mod_five_mul_prime p (6*A*B) hp hp5 hq5 hfourp'
  have hfourS : ∃ x : ZMod S, x^4=(6*A*B:ℕ) := by simpa [S] using hfours'
  exact ⟨A,B,S,T,p,s,hApos,hBpos,hTpos,hTS,haodd,hAB,hB3,hST,hS2,hS3,hT2,hT3,
    hA3,hB3',hAunit,hBunit,hAB15,hAnsq,hBnsq,hABnsq,hratnsq,hbound,hAmin,hratio,hupper,
    hp,hp3,hs,hs3,rfl,rfl,hS15,hT15,hcong,hnocube,hallcube,
    root_at_divisor T (6*A*B) 4 hfourT,root_at_divisor S (6*A*B) 4 hfourS⟩

#print axioms finite_models_with_power_tests
end Erdos672FourCubicPowerLocalModels
