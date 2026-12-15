import Submission.Erdos672FourCubicQuadraticSieve
import Submission.Erdos672FourCubicExponent
/-!
# Size bounds after the mixed-profile quadratic sieve

This file transfers the auxiliary-prime restrictions to the actual square
system, and uses a finite checked sieve to bound its numerator by 2393.
It also proves `B < 3*A^2` and the rational lower bound `50*A < 21*B`.
These quantitative restrictions do not prove nonexistence of the system.
-/
namespace Erdos672FourCubicSizeSieve
open Erdos672FourCubicPartial Erdos672FourCubicRows
  Erdos672FourCubicSquareSystem Erdos672FourCubicGlobalReduction
  Erdos672FourCubicSquareStep
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The actual quotient variables have mixed-profile root decompositions. -/
theorem root_certificate (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ∃ a b c e : ℕ, A=a*e ∧ B=b*c ∧ (a*e).Coprime (b*c) ∧
      2*b^3=e^3+3*a^3 ∧ 9*a^3+c^3=8*b^3 := by
  let R := (S-T)/2
  obtain ⟨hn,hcop,hRS,hFG,hprod⟩ := reconstruct A B S T hTpos hTS hodd hAB hB3 hS hT
  change 0<3*R at hn
  change (3*R).Coprime T at hcop
  change R*(R+T)=6*A^3 at hRS
  change (3*R+T)*(3*R+2*T)=4*B^3 at hFG
  change product4 (3*R) T=(6*A*B)^3 at hprod
  have hprofiles := mixed_profiles_of_product4_multiple_three hn hTpos hcop
    (by decide : 3∣3) hprod
  have hAEBC (a b c e : ℕ)
      (hfirstlast : (3*R)*((3*R)+3*T)=54*(a*e)^3)
      (hmiddle : ((3*R)+T)*((3*R)+2*T)=4*(b*c)^3) : A=a*e ∧ B=b*c := by
    have houter : (3*R)*((3*R)+3*T)=54*A^3 := by
      calc
        _=9*(R*(R+T)) := by ring
        _=54*A^3 := by rw [hRS]; ring
    have hAcube : A^3=(a*e)^3 := by nlinarith only [houter,hfirstlast]
    have hBcube : B^3=(b*c)^3 := by nlinarith only [hFG,hmiddle]
    exact ⟨Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0) hAcube,
      Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0) hBcube⟩
  rcases hprofiles with hinc | hdec
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := hinc
    have he : (3*R)*((3*R)+3*T)=54*(a*e)^3 := by rw [h3,h0]; ring
    have hm : ((3*R)+T)*((3*R)+2*T)=4*(b*c)^3 := by rw [h1,h2]; ring
    obtain ⟨ha,hb⟩ := hAEBC a b c e he hm
    refine ⟨a,b,c,e,ha,hb,?_,?_,?_⟩
    · simpa [←ha,←hb] using hAB
    · nlinarith only [h0,h1,h3]
    · nlinarith only [h0,h1,h2]
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := hdec
    have he : (3*R)*((3*R)+3*T)=54*(e*a)^3 := by rw [h3,h0]; ring
    have hm : ((3*R)+T)*((3*R)+2*T)=4*(c*b)^3 := by rw [h1,h2]; ring
    obtain ⟨ha,hb⟩ := hAEBC e c b a he hm
    refine ⟨e,c,b,a,ha,hb,?_,?_,?_⟩
    · simpa [←ha,←hb] using hAB
    · nlinarith only [h0,h2,h3]
    · nlinarith only [h1,h2,h3]



private theorem no_small_A : ∀ i : Fin 399,
    6*i.val+5<2393 →
    (((6*i.val+5:ℕ):ZMod 7)^3= -1) →
    (((6*i.val+5:ℕ):ZMod 13)^6=1) →
    (((6*i.val+5:ℕ):ZMod 19)^9= -1) →
    ((((6*i.val+5:ℕ):ZMod 31)^15=0) ∨ (((6*i.val+5:ℕ):ZMod 31)^15= -1)) →
    ((((6*i.val+5:ℕ):ZMod 43)^21=0) ∨ (((6*i.val+5:ℕ):ZMod 43)^21= -1)) →
    (((6*i.val+5:ℕ):ZMod 61)^30=1) →
    ((((6*i.val+5:ℕ):ZMod 109)^54=0) ∨ (((6*i.val+5:ℕ):ZMod 109)^54=1)) →
    ((((6*i.val+5:ℕ):ZMod 229)^114=0) ∨ (((6*i.val+5:ℕ):ZMod 229)^114=1)) →
    False := by decide


set_option maxHeartbeats 1000000 in
/-- A positive primitive square-system point has a quadratic upper bound. -/
theorem B_lt_three_A_sq (A B S T : ℕ)
    (hA : 0 < A) (_hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    B < 3*A^2 := by
  obtain ⟨_,hsodd,htodd,_⟩ := square_roots_coprime A B S T hodd hAB hB3 hS hT
  have hsmod : S%2=1 := by
    have hh : S%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hsodd
    omega
  have htmod : T%2=1 := by
    have hh : T%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using htodd
    omega
  have hgap : T+2 ≤ S := by omega
  let C : ℕ := A^3
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hdiff : S^2=T^2+24*C := by dsimp [C]; nlinarith only [hS,hT]
  have htbd : T+1 ≤ 6*C := by
    have hsq := Nat.pow_le_pow_left hgap 2
    nlinarith only [hsq,hdiff]
  let V : ℕ := 6*C-1
  have hv : V+1=6*C := by dsimp [V]; omega
  have htv : T≤V := by omega
  have hsbd : S ≤ 6*C+1 := by
    by_contra hh
    have hS2 : 6*C+2 ≤ S := by omega
    have ht2 := Nat.pow_le_pow_left htv 2
    have hs2 := Nat.pow_le_pow_left hS2 2
    nlinarith only [hdiff,ht2,hs2,hv,hCpos]
  have hSbound2 := Nat.pow_le_pow_left hsbd 2
  have hCle : C ≤ C^2 := by nlinarith only [hCpos]
  have hBcube : B^3 < 27*C^2 := by
    have hS' : 2*B^3=3*C+S^2 := by simpa [C] using hS
    nlinarith only [hS',hSbound2,hCle,hCpos]
  have hh : 27*C^2=(3*A^2)^3 := by dsimp [C]; ring
  rw [hh] at hBcube
  by_contra! hh
  have hhpow : (3*A^2)^3 ≤ B^3 := Nat.pow_le_pow_left hh 3
  omega



/-- A companion lower bound, using the positive square in the second equation. -/
theorem fifty_A_lt_twentyone_B (A B T : ℕ) (hA : 0 < A) (hT : 0 < T)
    (heq : 2*B^3=27*A^3+T^2) : 50*A < 21*B := by
  have hA3 : 0<A^3 := by positivity
  have hB3 : 27*A^3 < 2*B^3 := by nlinarith [sq_pos_of_pos hT]
  by_contra! hh
  have hpow : (21*B)^3 ≤ (50*A)^3 := Nat.pow_le_pow_left hh 3
  nlinarith only [hpow,hB3,hA3]



/-- The denominator size is bounded above in terms of the numerator. -/
theorem square_system_denominator_bounds (A B S T : ℕ)
    (hA : 0 < A) (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    50*A < 21*B ∧ B < 3*A^2 :=
  ⟨fifty_A_lt_twentyone_B A B T hA hTpos hT,
    B_lt_three_A_sq A B S T hA hTpos hTS hodd hAB hB3 hS hT⟩

/-- The `A`-part of the finite character sieve already gives a lower bound. -/
theorem lower_bound_from_characters (A : ℕ)
    (hodd : ¬2∣A) (ha3 : (A:ZMod 3)=2)
    (ha7 : (A:ZMod 7)^3= -1) (ha13 : (A:ZMod 13)^6=1)
    (ha19 : (A:ZMod 19)^9= -1)
    (ha31 : (A:ZMod 31)^15=0 ∨ (A:ZMod 31)^15= -1)
    (ha43 : (A:ZMod 43)^21=0 ∨ (A:ZMod 43)^21= -1)
    (ha61 : (A:ZMod 61)^30=1)
    (ha109 : (A:ZMod 109)^54=0 ∨ (A:ZMod 109)^54=1)
    (ha229 : (A:ZMod 229)^114=0 ∨ (A:ZMod 229)^114=1) :
    2393 ≤ A := by
  by_contra! hsmall
  have hmod2 : A%2=1 := by
    have hh : A%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hodd
    omega
  have hmod3 : A%3=2 := by
    have hh := (ZMod.natCast_eq_natCast_iff A 2 3).mp ha3
    simpa [Nat.ModEq] using hh
  have hmod6 : A%6=5 := by omega
  let i : Fin 399 := ⟨A/6, by omega⟩
  have hre : 6*i.val+5=A := by dsimp [i]; omega
  apply no_small_A i
  · simpa [hre] using hsmall
  · simpa [hre] using ha7
  · simpa [hre] using ha13
  · simpa [hre] using ha19
  · simpa [hre] using ha31
  · simpa [hre] using ha43
  · simpa [hre] using ha61
  · simpa [hre] using ha109
  · simpa [hre] using ha229

open Erdos672FourCubicQuadraticSieve

/-- All eleven character restrictions hold for the same `A,B` in any
exact square-system solution. -/
theorem square_system_characters (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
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
  obtain ⟨a,b,c,e,ha,hb,hcop,h1,h2⟩ := root_certificate A B S T hTpos hTS hodd hAB hB3 hS hT
  have hh := mixed_quotient_characters a b c e hcop h1 h2
  simpa [ha,hb] using hh

/-- The actual numerator of an exact square-system point is at least 2393. -/
theorem square_system_numerator_lower_bound (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    2393 ≤ A := by
  have hchars := square_system_characters A B S T hTpos hTS hodd hAB hB3 hS hT
  obtain ⟨⟨ha7,_⟩,⟨ha13,_⟩,⟨ha19,_⟩,ha31,ha43,ha61,_,_,_,ha109,ha229⟩ := hchars
  have ha3 := (quotient_restrictions A B S T hTpos hTS hodd hAB hB3 hS hT).1
  exact lower_bound_from_characters A hodd ha3 ha7 ha13 ha19 ha31 ha43 ha61 ha109 ha229

#print axioms root_certificate
#print axioms B_lt_three_A_sq
#print axioms fifty_A_lt_twentyone_B
#print axioms square_system_denominator_bounds
#print axioms lower_bound_from_characters
#print axioms square_system_characters
#print axioms square_system_numerator_lower_bound
end Erdos672FourCubicSizeSieve
