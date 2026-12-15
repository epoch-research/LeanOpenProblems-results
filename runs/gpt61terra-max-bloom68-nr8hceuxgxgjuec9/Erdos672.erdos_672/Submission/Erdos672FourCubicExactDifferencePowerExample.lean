import Submission.Erdos672FourCubicDoubleLocal
/-!
# A positive exact difference satisfying the root-prime and power restrictions

The explicit positive integers

* `A = 723586499`, `B = 2170759499`;
* `S = 757707106808027145698019001`, `T = 757707106808027145698018995`

satisfy all primitive side conditions, the positive-oval bound, the quotient
and correlated root congruences modulo `15561`, and the exact identity
`S² = T² + 24 A³`.  Every divisor of `S` or `T` admits cube roots of both 2
and 3; the roots are mutually cubic residues at the relevant divisors.  The
step is in none of the rational cubeclasses of 1, 2, or 5.  It also passes
all eleven displayed auxiliary quadratic-character restrictions and the
new numerical bounds `2393 ≤ A`, `50*A < 21*B`, and `B < 3*A^2`.  This
asserts only the character restrictions, not the full mixed profile at those
additional primes.

The prospective root `6AB` is a fourth power modulo every divisor of `T`
and a square modulo every divisor of `S`.  The proof checks explicit modular
fourth, square and simultaneous cube roots by kernel arithmetic; it does not depend on an unverified primality factorization.  The
individual square equations are true modulo `15561` but **both fail as integer
identities**.  In the corresponding AP, the two endpoint profile equations
hold exactly and all four profile equations hold modulo `15561`.
-/
namespace Erdos672FourCubicExactDifferencePowerExample
open Erdos672FourCubicSquareStep
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A : ℕ := 723586499
def B : ℕ := 2170759499
def S : ℕ := 757707106808027145698019001
def T : ℕ := 757707106808027145698018995
private def N : ℕ := S*T
private def root2 : ℕ := 258947995408359040258734947727458114060742825941662683
private def root3 : ℕ := 100693240606388087047306283022414476100074150280459557

private theorem root2_mod : root2^3 ≡ 2 [MOD N] := by
  norm_num [Nat.ModEq, root2, N, S, T]
private theorem root3_mod : root3^3 ≡ 3 [MOD N] := by
  norm_num [Nat.ModEq, root3, N, S, T]

private theorem roots_at_divisor (r : ℕ) (hr : r∣N) :
    (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3) := by
  have h2 := (ZMod.natCast_eq_natCast_iff (root2^3) 2 r).mpr (root2_mod.of_dvd hr)
  have h3 := (ZMod.natCast_eq_natCast_iff (root3^3) 3 r).mpr (root3_mod.of_dvd hr)
  exact ⟨⟨root2,by simpa using h2⟩,⟨root3,by simpa using h3⟩⟩

private theorem val_one_not_small_multiple_cube {p M c : ℕ} (hp : p.Prime)
    (hM : padicValNat p M=1) (hc : 0<c) (hcp : c<p) :
    ∀ t : ℚ, (M:ℚ) ≠ (c:ℚ)*t^3 := by
  let : Fact p.Prime := ⟨hp⟩
  have hM0 : M≠0 := by intro h; subst M; simp at hM
  have hcq : (c:ℚ)≠0 := by exact_mod_cast (ne_of_gt hc)
  have hMv : padicValRat p (M:ℚ)=1 := by rw [padicValRat.of_nat,hM]; norm_num
  have hcv : padicValRat p (c:ℚ)=0 := by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hc hcp)]
    norm_num
  intro t heq
  have ht : t≠0 := by
    intro ht
    rw [ht] at heq
    simp at heq
    exact hM0 heq
  have hv := congrArg (padicValRat p) heq
  rw [hMv,padicValRat.mul hcq (pow_ne_zero _ ht),hcv,padicValRat.pow] at hv
  norm_num at hv
  omega

private theorem T_val_5 : padicValNat 5 T=1 := by
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have heq : T=5*151541421361605429139603799 := by norm_num [T]
  have hnot : ¬5∣151541421361605429139603799 := by norm_num
  rw [heq,padicValNat.mul (by norm_num) (by norm_num),padicValNat_self,
    padicValNat.eq_zero_of_not_dvd hnot]

private theorem T_not_five_cube (t : ℚ) : (T:ℚ)≠5*t^3 := by
  intro heq
  have hm : t^3=((151541421361605429139603799:ℕ):ℚ) := by
    norm_num [T] at heq ⊢
    linarith
  have hnum : t.num^3=(151541421361605429139603799:ℤ) := by
    have hh := congrArg Rat.num hm
    simpa only [Rat.num_pow, Rat.num_natCast, Nat.cast_ofNat, Rat.num_ofNat] using hh
  have hz : (t.num:ZMod 37)^3=16 := by
    have hh := congrArg (fun z : ℤ => (z:ZMod 37)) hnum
    norm_num at hh ⊢
    exact hh
  have hnone : ∀ z : ZMod 37, z^3 ≠ 16 := by decide
  exact hnone _ hz

private theorem T_not_three_cubeclasses :
    ∀ t : ℚ, (T:ℚ)≠t^3 ∧ (T:ℚ)≠2*t^3 ∧ (T:ℚ)≠5*t^3 := by
  intro t
  have hp : Nat.Prime 5 := by norm_num
  have h1 := val_one_not_small_multiple_cube hp T_val_5 (c:=1) (by decide) (by decide) t
  have h2 := val_one_not_small_multiple_cube hp T_val_5 (c:=2) (by decide) (by decide) t
  exact ⟨by simpa using h1,by simpa using h2,T_not_five_cube t⟩

/-- All universal root-prime tests, all side conditions and the *exact*
difference `S²-T²=24A³` are compatible.  The two individual square equations
are asserted only modulo `15561`. -/
theorem exact_difference_with_root_prime_tests :
    0<A ∧ 0<B ∧ 0<T ∧ T<S ∧ ¬2∣A ∧ A.Coprime B ∧ ¬3∣B ∧
    S.Coprime T ∧ ¬2∣S ∧ ¬3∣S ∧ ¬2∣T ∧ ¬3∣T ∧
    (A:ZMod 3)=2 ∧ (B:ZMod 3)=2 ∧
    IsUnit (A:ZMod 15561) ∧ IsUnit (B:ZMod 15561) ∧
    (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
    ¬IsSquare A ∧ ¬IsSquare B ∧ ¬IsSquare (A*B) ∧
    ¬IsSquare ((A:ℚ)/(B:ℚ)) ∧
    27*A^3<2*B^3 ∧ S^2=T^2+24*A^3 ∧
    (S:ZMod 15561)=1 ∧ (T:ZMod 15561)= -5 ∧
    (∀ t : ℚ, (T:ℚ)≠t^3 ∧ (T:ℚ)≠2*t^3 ∧ (T:ℚ)≠5*t^3) ∧
    2*(B:ZMod 15561)^3=3*(A:ZMod 15561)^3+(S:ZMod 15561)^2 ∧
    2*(B:ZMod 15561)^3=27*(A:ZMod 15561)^3+(T:ZMod 15561)^2 ∧
    (∀ r : ℕ, (r∣S ∨ r∣T) →
      (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3)) ∧
    (∀ r : ℕ, r∣S → ∃ x : ZMod r, x^3=(T:ZMod r)) ∧
    (∀ r : ℕ, r∣T → ∃ x : ZMod r, x^3=(S:ZMod r)) := by
  have hApos : 0<A := by norm_num [A]
  have hBpos : 0<B := by norm_num [B]
  have hTpos : 0<T := by norm_num [T]
  have hTS : T<S := by norm_num [S,T]
  have hAodd : ¬2∣A := by norm_num [A]
  have hAB : A.Coprime B := by norm_num [A,B,Nat.Coprime]
  have hB3 : ¬3∣B := by norm_num [B]
  have hST : S.Coprime T := by norm_num [S,T,Nat.Coprime]
  have hS2 : ¬2∣S := by norm_num [S]
  have hS3 : ¬3∣S := by norm_num [S]
  have hT2 : ¬2∣T := by norm_num [T]
  have hT3 : ¬3∣T := by norm_num [T]
  have hA3 : (A:ZMod 3)=2 := by norm_num [A]; decide
  have hB3' : (B:ZMod 3)=2 := by norm_num [B]; decide
  have hA15 : (A:ZMod 15561)= -1 := by norm_num [A]; decide
  have hB15 : (B:ZMod 15561)= -1 := by norm_num [B]; decide
  have hS15 : (S:ZMod 15561)=1 := by norm_num [S]; decide
  have hT15 : (T:ZMod 15561)= -5 := by norm_num [T]; decide
  have hAu : IsUnit (A:ZMod 15561) := by rw [hA15]; exact isUnit_one.neg
  have hBu : IsUnit (B:ZMod 15561) := by rw [hB15]; exact isUnit_one.neg
  have hAB15 : (A:ZMod 15561)^3=(B:ZMod 15561)^3 := by rw [hA15,hB15]
  obtain ⟨hAn,hBn,hABn,hrat⟩ := coprime_mod_three_nonsquares A B hAB hA3 hB3'
  have hbound : 27*A^3<2*B^3 := by norm_num [A,B]
  have hdiff : S^2=T^2+24*A^3 := by norm_num [A,S,T]
  have hdiff6 : S=T+6 := by norm_num [S,T]
  have hroots : ∀ r : ℕ, (r∣S ∨ r∣T) →
      (∃ x : ZMod r, x^3=2) ∧ (∃ y : ZMod r, y^3=3) := by
    intro r hr
    apply roots_at_divisor
    dsimp [N]
    rcases hr with h | h
    · exact dvd_mul_of_dvd_left h T
    · exact dvd_mul_of_dvd_right h S
  have hmutS : ∀ r : ℕ, r∣S → ∃ x : ZMod r, x^3=(T:ZMod r) := by
    intro r hr
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hroots r (Or.inl hr)
    have hz : (S:ZMod r)=0 := (ZMod.natCast_eq_zero_iff S r).mpr hr
    have hdiffz : (S:ZMod r)=(T:ZMod r)+6 := by
      simpa using congrArg (fun z : ℕ => (z:ZMod r)) hdiff6
    refine ⟨-(x*y),?_⟩
    rw [hz] at hdiffz
    rw [neg_pow, mul_pow, hx,hy]
    linear_combination hdiffz
  have hmutT : ∀ r : ℕ, r∣T → ∃ x : ZMod r, x^3=(S:ZMod r) := by
    intro r hr
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hroots r (Or.inr hr)
    have hz : (T:ZMod r)=0 := (ZMod.natCast_eq_zero_iff T r).mpr hr
    have hdiffz : (S:ZMod r)=(T:ZMod r)+6 := by
      simpa using congrArg (fun z : ℕ => (z:ZMod r)) hdiff6
    refine ⟨x*y,?_⟩
    rw [hz] at hdiffz
    rw [mul_pow,hx,hy]
    linear_combination -hdiffz
  refine ⟨hApos,hBpos,hTpos,hTS,hAodd,hAB,hB3,hST,hS2,hS3,hT2,hT3,
    hA3,hB3',hAu,hBu,hAB15,hAn,hBn,hABn,hrat,hbound,hdiff,hS15,hT15,T_not_three_cubeclasses,?_,?_,hroots,hmutS,hmutT⟩
  · rw [hA15,hB15,hS15]; ring
  · rw [hA15,hB15,hT15]; ring

/-- The same example also passes every displayed auxiliary quadratic-character
condition and the new numerical bounds. -/
theorem auxiliary_characters_and_size_bounds :
    2393 ≤ A ∧ 50*A < 21*B ∧ B < 3*A^2 ∧
    ((A:ZMod 7)^3= -1 ∧ (B:ZMod 7)^3= -1) ∧
    ((A:ZMod 13)^6=1 ∧ (B:ZMod 13)^6=1) ∧
    ((A:ZMod 19)^9= -1 ∧ (B:ZMod 19)^9= -1) ∧
    ((A:ZMod 31)^15=0 ∨ (A:ZMod 31)^15= -1) ∧
    ((A:ZMod 43)^21=0 ∨ (A:ZMod 43)^21= -1) ∧
    (A:ZMod 61)^30=1 ∧
    ((B:ZMod 67)^33=0 ∨ (B:ZMod 67)^33= -1) ∧
    (B:ZMod 79)^39= -1 ∧ (B:ZMod 97)^48=1 ∧
    ((A:ZMod 109)^54=0 ∨ (A:ZMod 109)^54=1) ∧
    ((A:ZMod 229)^114=0 ∨ (A:ZMod 229)^114=1) := by
  norm_num [A,B]; decide

/-- This example is not an exact square-system solution: neither individual
square equation holds over the naturals. -/
theorem individual_square_equations_fail :
    2*B^3 ≠ 3*A^3+S^2 ∧ 2*B^3 ≠ 27*A^3+T^2 := by
  constructor <;> norm_num [A,B,S,T]

/-- In fact the two individual square equations already fail modulo 43;
the example satisfies the weaker quadratic-character test there, not the full
mixed-profile congruence. -/
theorem individual_square_equations_fail_mod43 :
    2*(B:ZMod 43)^3 ≠ 3*(A:ZMod 43)^3+(S:ZMod 43)^2 ∧
    2*(B:ZMod 43)^3 ≠ 27*(A:ZMod 43)^3+(T:ZMod 43)^2 := by
  norm_num [A,B,S,T]; decide

/-- The exact-difference example also meets the fourth-power and square
restrictions on the actual prospective root `6AB`, at every divisor of the
appropriate square root.  These are checked by explicit modular roots. -/
theorem cube_root_power_restrictions :
    (∀ r : ℕ, r∣T → ∃ x : ZMod r, x^4=(6*A*B:ℕ)) ∧
    (∀ r : ℕ, r∣S → ∃ x : ZMod r, x^2=(6*A*B:ℕ)) := by
  have ht : (319977078944323506958393776:ℕ)^4 ≡ 6*A*B [MOD T] := by
    norm_num [Nat.ModEq,T,A,B]
  have hs : (2709482689126757798335207:ℕ)^2 ≡ 6*A*B [MOD S] := by
    norm_num [Nat.ModEq,S,A,B]
  constructor
  · intro r hr
    have hh := (ZMod.natCast_eq_natCast_iff
      ((319977078944323506958393776:ℕ)^4) (6*A*B) r).mpr (ht.of_dvd hr)
    exact ⟨319977078944323506958393776,by simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hh⟩
  · intro r hr
    have hh := (ZMod.natCast_eq_natCast_iff
      ((2709482689126757798335207:ℕ)^2) (6*A*B) r).mpr (hs.of_dvd hr)
    exact ⟨2709482689126757798335207,by simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hh⟩

/-- Its corresponding positive primitive AP has the two endpoint profile
equations exactly and all four profile equations modulo `15561`. -/
theorem exact_endpoints_and_modular_profile :
    0<T ∧ (9:ℕ).Coprime T ∧ 0<A ∧
    9=9*(1:ℕ)^3 ∧ 9+3*T=6*A^3 ∧
    ((9:ℕ):ZMod 15561)=9*(1:ZMod 15561)^3 ∧
    ((9+T:ℕ):ZMod 15561)=4*(1:ZMod 15561)^3 ∧
    ((9+2*T:ℕ):ZMod 15561)=(A:ZMod 15561)^3 ∧
    ((9+3*T:ℕ):ZMod 15561)=6*(A:ZMod 15561)^3 := by
  have hT15 : (T:ZMod 15561)= -5 := by norm_num [T]; decide
  have hA15 : (A:ZMod 15561)= -1 := by norm_num [A]; decide
  refine ⟨by norm_num [T],by norm_num [T,Nat.Coprime],by norm_num [A],
    by norm_num,by norm_num [A,T],?_,?_,?_,?_⟩
  · ring
  · push_cast; rw [hT15]; ring
  · push_cast; rw [hT15,hA15]; ring
  · push_cast; rw [hT15,hA15]; ring

#print axioms cube_root_power_restrictions
#print axioms auxiliary_characters_and_size_bounds
#print axioms exact_difference_with_root_prime_tests
#print axioms individual_square_equations_fail
#print axioms individual_square_equations_fail_mod43
#print axioms exact_endpoints_and_modular_profile
end Erdos672FourCubicExactDifferencePowerExample
