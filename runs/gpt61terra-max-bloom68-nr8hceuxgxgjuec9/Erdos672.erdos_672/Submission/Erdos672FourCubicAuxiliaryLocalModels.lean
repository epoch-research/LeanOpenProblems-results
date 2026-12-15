import Submission.Erdos672FourCubicDoubleLocal
import Submission.Erdos672FourCubicSizeSieve
/-!
# Finite models surviving the auxiliary character sieve and size bounds

For every positive modulus, the explicit Dirichlet construction gives
positive primitive integers satisfying all root-prime and mutual cubic-residue
tests, the nonsquare and rational cubeclass restrictions, and the new bounds
`2393 ≤ A`, `50*A < 21*B`, `B < 3*A^2`.  They have the signed-point residues
`A=B=-1`, `S=1`, `T=-5` at all eleven auxiliary primes, so they satisfy the
individual square equations modulo those primes as well as the selected
modulus.  The square identities are **only congruences**, not equalities in
`ℕ`; this is not a counterexample to the Erdős statement.
-/
namespace Erdos672FourCubicAuxiliaryLocalModels
open Erdos672FourCubicDoubleLocal
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def auxiliaryModulus : ℕ := 1801733635616569837

theorem auxiliary_prime_divisibilities :
    7∣auxiliaryModulus ∧ 13∣auxiliaryModulus ∧ 19∣auxiliaryModulus ∧
    31∣auxiliaryModulus ∧ 43∣auxiliaryModulus ∧ 61∣auxiliaryModulus ∧
    67∣auxiliaryModulus ∧ 79∣auxiliaryModulus ∧ 97∣auxiliaryModulus ∧
    109∣auxiliaryModulus ∧ 229∣auxiliaryModulus := by
  norm_num [auxiliaryModulus]

/-- At every modulus, a positive primitive finite square model satisfies
all the exact prime tests on both roots and the new size restrictions, and
has the signed-point residues at all eleven auxiliary character primes.  The
square equations are congruences only. -/
theorem finite_models_survive_quadratic_sieve (m : ℕ) (hm : 0 < m) :
    ∃ A B S T p s : ℕ,
      0<A ∧ 0<B ∧ 0<T ∧ T<S ∧ ¬2∣A ∧ A.Coprime B ∧ ¬3∣B ∧
      S.Coprime T ∧ ¬2∣S ∧ ¬3∣S ∧ ¬2∣T ∧ ¬3∣T ∧
      (A:ZMod 3)=2 ∧ (B:ZMod 3)=2 ∧
      IsUnit (A:ZMod 15561) ∧ IsUnit (B:ZMod 15561) ∧
      (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
      ¬IsSquare A ∧ ¬IsSquare B ∧ ¬IsSquare (A*B) ∧
      ¬IsSquare ((A:ℚ)/(B:ℚ)) ∧
      27*A^3 < 2*B^3 ∧ 2393 ≤ A ∧ 50*A < 21*B ∧ B<3*A^2 ∧
      (A:ZMod auxiliaryModulus)= -1 ∧ (B:ZMod auxiliaryModulus)= -1 ∧
      (S:ZMod auxiliaryModulus)=1 ∧ (T:ZMod auxiliaryModulus)= -5 ∧
      2*(B:ZMod auxiliaryModulus)^3=3*(A:ZMod auxiliaryModulus)^3+(S:ZMod auxiliaryModulus)^2 ∧
      2*(B:ZMod auxiliaryModulus)^3=27*(A:ZMod auxiliaryModulus)^3+(T:ZMod auxiliaryModulus)^2 ∧
      (∀ r : ℕ, r∣auxiliaryModulus → (A:ZMod r)= -1 ∧ (B:ZMod r)= -1) ∧
      p.Prime ∧ p%3=2 ∧ s.Prime ∧ s%3=2 ∧ T=5*p ∧ S=s^2 ∧
      (S:ZMod 15561)=1 ∧ (T:ZMod 15561)= -5 ∧
      (S:ZMod m)=1 ∧ (T:ZMod m)= -5 ∧
      (∀ t : ℚ, (T:ℚ)≠t^3 ∧ (T:ℚ)≠2*t^3 ∧ (T:ℚ)≠5*t^3) ∧
      2*(B:ZMod m)^3=3*(A:ZMod m)^3+(S:ZMod m)^2 ∧
      2*(B:ZMod m)^3=27*(A:ZMod m)^3+(T:ZMod m)^2 ∧
      (∀ r : ℕ, r.Prime → (r∣S ∨ r∣T) →
        (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3)) ∧
      (∀ r : ℕ, r.Prime → r∣S → ∃ x : ZMod r, x^3=(T:ZMod r)) ∧
      (∀ r : ℕ, r.Prime → r∣T → ∃ x : ZMod r, x^3=(S:ZMod r)) := by
  let m0 := auxiliaryModulus*m
  have hm0 : 0 < m0 := by dsimp [m0,auxiliaryModulus]; positivity
  obtain ⟨A,B,S,T,p,s,hApos,hBpos,hTpos,hTS,haodd,hAB,hB3,hST,hS2,hS3,hT2,hT3,
    hA3,hB3',hAunit,hBunit,hAB15,hAnsq,hBnsq,hABnsq,hratnsq,hbound,
    hp,hpmod,hs,hsmod,hTp,hSs,hS15,hT15,hSm0,hTm0,hnocube,heq1,heq2,hroots,hmutS,hmutT,
    hAm0,hBm0,hAeq,hBeq⟩ := square_finite_models_with_all_root_prime_tests_explicit m0 hm0
  have hmdiv : m∣m0 := by dsimp [m0]; exact dvd_mul_left m auxiliaryModulus
  have hauxdiv : auxiliaryModulus∣m0 := by dsimp [m0]; exact dvd_mul_right auxiliaryModulus m
  have castm (x : ℕ) (c : ℤ) (hx : (x:ZMod m0)=c) : (x:ZMod m)=c := by
    let f : ZMod m0 →+* ZMod m := ZMod.castHom hmdiv (ZMod m)
    have hh := congrArg f hx
    simpa only [map_natCast,map_intCast] using hh
  have castaux (x : ℕ) (hx : (x:ZMod m0)= -1) : (x:ZMod auxiliaryModulus)= -1 := by
    let f : ZMod m0 →+* ZMod auxiliaryModulus := ZMod.castHom hauxdiv (ZMod auxiliaryModulus)
    have hh := congrArg f hx
    simpa only [map_natCast,map_neg,map_one] using hh
  have hAm := castaux A hAm0
  have hBm := castaux B hBm0
  have hSaux : (S:ZMod auxiliaryModulus)=1 := by
    let f : ZMod m0 →+* ZMod auxiliaryModulus := ZMod.castHom hauxdiv (ZMod auxiliaryModulus)
    have hh := congrArg f hSm0
    simpa only [map_natCast,map_one] using hh
  have hTaux : (T:ZMod auxiliaryModulus)= -5 := by
    let f : ZMod m0 →+* ZMod auxiliaryModulus := ZMod.castHom hauxdiv (ZMod auxiliaryModulus)
    have hh := congrArg f hTm0
    simpa only [map_natCast,map_neg,map_ofNat] using hh
  have heq1aux : 2*(B:ZMod auxiliaryModulus)^3=3*(A:ZMod auxiliaryModulus)^3+(S:ZMod auxiliaryModulus)^2 := by
    rw [hAm,hBm,hSaux]
    ring
  have heq2aux : 2*(B:ZMod auxiliaryModulus)^3=27*(A:ZMod auxiliaryModulus)^3+(T:ZMod auxiliaryModulus)^2 := by
    rw [hAm,hBm,hTaux]
    ring
  have hall : ∀ r : ℕ, r∣auxiliaryModulus → (A:ZMod r)= -1 ∧ (B:ZMod r)= -1 := by
    intro r hr
    let f : ZMod auxiliaryModulus →+* ZMod r := ZMod.castHom hr (ZMod r)
    constructor
    · have hh := congrArg f hAm
      simpa only [map_natCast,map_neg,map_one] using hh
    · have hh := congrArg f hBm
      simpa only [map_natCast,map_neg,map_one] using hh
  have heq1m : 2*(B:ZMod m)^3=3*(A:ZMod m)^3+(S:ZMod m)^2 := by
    let f : ZMod m0 →+* ZMod m := ZMod.castHom hmdiv (ZMod m)
    have hh := congrArg f heq1
    simpa only [map_natCast,map_ofNat,map_mul,map_add,map_pow] using hh
  have heq2m : 2*(B:ZMod m)^3=27*(A:ZMod m)^3+(T:ZMod m)^2 := by
    let f : ZMod m0 →+* ZMod m := ZMod.castHom hmdiv (ZMod m)
    have hh := congrArg f heq2
    simpa only [map_natCast,map_ofNat,map_mul,map_add,map_pow] using hh
  have hAmin : 2393 ≤ A := by rw [hAeq]; omega
  have hratio : 50*A < 21*B := by rw [hBeq]; nlinarith
  have hupper : B < 3*A^2 := by
    rw [hBeq]
    have h2A : 2*A ≤ A^2 := by nlinarith only [hAmin]
    nlinarith only [h2A,hAmin]
  have hSm : (S:ZMod m)=1 := by
    have hh : (S:ZMod m0)=((1:ℤ):ZMod m0) := by simpa using hSm0
    simpa using castm S 1 hh
  have hTm : (T:ZMod m)= -5 := by
    have hh : (T:ZMod m0)=((-5:ℤ):ZMod m0) := by simpa using hTm0
    simpa using castm T (-5) hh
  exact ⟨A,B,S,T,p,s,hApos,hBpos,hTpos,hTS,haodd,hAB,hB3,hST,hS2,hS3,hT2,hT3,
    hA3,hB3',hAunit,hBunit,hAB15,hAnsq,hBnsq,hABnsq,hratnsq,hbound,hAmin,hratio,hupper,
    hAm,hBm,hSaux,hTaux,heq1aux,heq2aux,hall,hp,hpmod,hs,hsmod,hTp,hSs,hS15,hT15,hSm,hTm,hnocube,heq1m,heq2m,
    hroots,hmutS,hmutT⟩

#print axioms auxiliary_prime_divisibilities
#print axioms finite_models_survive_quadratic_sieve
end Erdos672FourCubicAuxiliaryLocalModels
