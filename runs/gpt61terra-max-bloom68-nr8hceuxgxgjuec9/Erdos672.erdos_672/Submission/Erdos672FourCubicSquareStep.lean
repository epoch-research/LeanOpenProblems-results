import Submission.Erdos672FourCubicStepPrime
import Submission.Erdos672FourCubicStepResidues
import Submission.Erdos672FourCubicCubeStep
import Submission.Erdos672FourCubicDoubleCubeStep

/-!
# Pointwise reconstruction and restrictions for the cubic square system

For every individual solution of `2*B^3 = 3*A^3 + S^2 = 27*A^3 + T^2`
satisfying the primitive positive hypotheses, the reverse construction gives
an AP whose *actual* step is `T`.  The global profile and local results thus
apply to that same `T`, and uniqueness of cube roots transfers the quotient
congruences to the same `A,B`.  In particular `A`, `B`, `A*B` and the rational
quotient `A/B` are nonsquares, and the step satisfies the four-prime unit
cubeclass and every prime-divisor test.

These are implications about a hypothetical solution, not a proof that one
exists or that none exists.  The exact nonexistence is the outstanding case.
-/
namespace Erdos672FourCubicSquareStep
open Erdos672FourCubicPartial Erdos672FourCubicRows
  Erdos672FourCubicSquareSystem Erdos672FourCubicGlobalReduction
  Erdos672FourCubicStepPrime Erdos672FourCubicStepResidues
  Erdos672FourCubicCubeStep Erdos672FourCubicDoubleCubeStep

/-- Pointwise version of the reverse construction: the reconstructed step is exactly `T`. -/
theorem reconstruct (A B S T : ℕ)
    (_hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    let R := (S-T)/2
    0<3*R ∧ (3*R).Coprime T ∧
      R*(R+T)=6*A^3 ∧ (3*R+T)*(3*R+2*T)=4*B^3 ∧
      product4 (3*R) T=(6*A*B)^3 := by
  obtain ⟨hST,hsodd,htodd,ht3⟩ := square_roots_coprime A B S T hodd hAB hB3 hS hT
  have hsmod : S%2=1 := by
    have hh : S%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hsodd
    omega
  have htmod : T%2=1 := by
    have hh : T%2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using htodd
    omega
  let R : ℕ := (S-T)/2
  have hSrepr : S=2*R+T := by dsimp [R]; omega
  have hR : 0<R := by dsimp [R]; omega
  have h2RT : (2*R).Coprime T := by
    apply Nat.coprime_add_self_left.mp
    simpa [←hSrepr] using hST
  have hRT : R.Coprime T := h2RT.of_dvd_left (dvd_mul_left R 2)
  have h3T : (3:ℕ).Coprime T := Nat.prime_three.coprime_iff_not_dvd.mpr ht3
  have hcopn : (3*R).Coprime T := h3T.mul_left hRT
  rw [hSrepr] at hS
  have hRS : R*(R+T)=6*A^3 := by nlinarith only [hS,hT]
  have hFG : (3*R+T)*(3*R+2*T)=4*B^3 := by nlinarith only [hS,hRS]
  refine ⟨by omega,hcopn,hRS,hFG,?_⟩
  unfold product4
  calc
    (3*R)*((3*R)+T)*((3*R)+2*T)*((3*R)+3*T) =
        9*(R*(R+T))*((3*R+T)*(3*R+2*T)) := by ring
    _ = (6*A*B)^3 := by rw [hRS,hFG]; ring

/-- The quotient congruences hold for the *same* `A,B` in an arbitrary
square-system witness, not merely for some other existential certificate. -/
theorem quotient_restrictions (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    (A:ZMod 3)=2 ∧ (B:ZMod 3)=2 ∧
    (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
    IsUnit (A:ZMod 15561) ∧ IsUnit (B:ZMod 15561) := by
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
    have h2' : 3*R+2*T=c^3 := by simpa using h2
    obtain ⟨_,hc,_,hcong,ha3,hb3⟩ := increasing_root_structure hcop h0 h1 h2' h3
    have hu := equal_cubes_units _ _ _ hc hcong
    simpa [ha,hb] using And.intro ha3 (And.intro hb3 (And.intro hcong hu))
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := hdec
    have he : (3*R)*((3*R)+3*T)=54*(a*e)^3 := by rw [h3,h0]; ring
    have hm : ((3*R)+T)*((3*R)+2*T)=4*(b*c)^3 := by rw [h1,h2]; ring
    obtain ⟨ha,hb⟩ := hAEBC a b c e he hm
    have h1' : 3*R+T=b^3 := by simpa using h1
    obtain ⟨_,hc,_,hcong,ha3,hb3⟩ := decreasing_root_structure hcop h0 h1' h2 h3
    have hu := equal_cubes_units _ _ _ hc hcong
    simpa [ha,hb,mul_comm] using And.intro ha3 (And.intro hb3 (And.intro hcong hu))

/-- Necessary restrictions on the actual square-system root `T`. -/
theorem step_restrictions (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ¬2∣T ∧ ¬3∣T ∧
    (∃ x : ZMod 15561, IsUnit x ∧ (T:ZMod 15561)=5*x^3) ∧
    (∀ p : ℕ, p.Prime → p∣T →
      (∃ x : ZMod p, x^3=2) ∧ (∃ y : ZMod p, y^3=3)) ∧
    (∀ t : ℕ, T≠t^3 ∧ T≠2*t^3) := by
  let R := (S-T)/2
  obtain ⟨hn,hcop,_,_,hprod⟩ := reconstruct A B S T hTpos hTS hodd hAB hB3 hS hT
  obtain ⟨_,_,ht2,ht3⟩ := square_roots_coprime A B S T hodd hAB hB3 hS hT
  refine ⟨ht2,ht3,step_cubeclass_of_product4_multiple_three hn hTpos hcop (by decide) hprod,?_,?_⟩
  · intro p hp hpd
    have hp5 : 5≤p := by
      have hp2 := hp.two_le
      by_contra hh
      have hlt : p<5 := by omega
      interval_cases p
      · exact ht2 hpd
      · exact ht3 hpd
      · norm_num at hp
    exact prime_divisor_step_has_two_and_three_cubic_residues hn hTpos hcop (by decide) hprod hp hp5 hpd
  · intro t
    constructor
    · intro heq
      exact (product4_not_multiple_three_of_cube_step hn hTpos (by decide : 3∣3) heq) hprod
    · intro heq
      exact (product4_not_multiple_three_of_double_cube_step hn hTpos (by decide : 3∣3) heq) hprod

private lemma square_mod_three_ne_two (x : ZMod 3) : x^2 ≠ 2 := by
  revert x
  decide

/-- Coprime natural numbers congruent to 2 modulo 3, their product, and
their rational ratio are all nonsquares. -/
theorem coprime_mod_three_nonsquares (A B : ℕ) (hAB : A.Coprime B)
    (ha : (A:ZMod 3)=2) (hb : (B:ZMod 3)=2) :
    ¬IsSquare A ∧ ¬IsSquare B ∧ ¬IsSquare (A*B) ∧
    ¬IsSquare ((A:ℚ)/(B:ℚ)) := by
  have hns (N : ℕ) (hn : (N:ZMod 3)=2) : ¬IsSquare N := by
    intro h
    obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp h
    have hh : (x:ZMod 3)^2=2 := by
      have hh := congrArg (fun n : ℕ => (n:ZMod 3)) hx
      simpa [hn] using hh.symm
    exact square_mod_three_ne_two _ hh
  have hA := hns A ha
  have hB := hns B hb
  have hprod : ¬IsSquare (A*B) := by
    intro h
    obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
    have hg : IsUnit (gcd A B) := by simpa [hAB.gcd_eq_one]
    obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow hg hz
    exact hA ((isSquare_iff_exists_sq _).mpr ⟨x,hx⟩)
  have hB0 : (B:ℚ)≠0 := by
    have hb0 : B≠0 := by intro hh; subst B; exact hB ⟨0, by simp⟩
    exact_mod_cast hb0
  have hrat : ¬IsSquare ((A:ℚ)/(B:ℚ)) := by
    intro h
    obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp h
    have hsq : IsSquare ((A*B:ℕ):ℚ) := by
      apply (isSquare_iff_exists_sq _).mpr
      refine ⟨x*(B:ℚ),?_⟩
      push_cast
      have hx' : (A:ℚ)=x^2*(B:ℚ) := (div_eq_iff hB0).mp hx
      rw [hx']
      ring
    exact hprod (Rat.isSquare_natCast_iff.mp hsq)
  exact ⟨hA,hB,hprod,hrat⟩

/-- The exact square-system quotient has the four nonsquare properties. -/
theorem quotient_nonsquares (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ¬IsSquare A ∧ ¬IsSquare B ∧ ¬IsSquare (A*B) ∧
    ¬IsSquare ((A:ℚ)/(B:ℚ)) := by
  obtain ⟨ha,hb,_,_,_⟩ := quotient_restrictions A B S T hTpos hTS hodd hAB hB3 hS hT
  exact coprime_mod_three_nonsquares A B hAB ha hb

/-- Neither a rational cube nor twice a rational cube can be the actual step. -/
theorem step_not_rational_cube_or_double_cube (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    ∀ t : ℚ, (T:ℚ) ≠ t^3 ∧ (T:ℚ) ≠ 2*t^3 := by
  let R := (S-T)/2
  obtain ⟨hn,_,_,_,hprod⟩ := reconstruct A B S T hTpos hTS hodd hAB hB3 hS hT
  have hnq : 0<((3*R:ℕ):ℚ) := by exact_mod_cast hn
  have htq : 0<(T:ℚ) := by exact_mod_cast hTpos
  have hpq : ((3*R:ℕ):ℚ)*(((3*R:ℕ):ℚ)+T)*(((3*R:ℕ):ℚ)+2*T)*
      (((3*R:ℕ):ℚ)+3*T)=(6*(A:ℚ)*B)^3 := by
    have hh := congrArg (fun z : ℕ => (z:ℚ)) hprod
    simpa [product4] using hh
  intro t
  constructor
  · intro heq
    have hh : (T:ℚ)^2=(t^2)^3 := by rw [heq]; ring
    exact (four_rational_product_not_cube_if_step_square_cube
      ((3*R:ℕ):ℚ) T (6*(A:ℚ)*B) (t^2) hnq htq hh) hpq
  · intro heq
    have ht0 : t≠0 := by intro hh; subst t; simp at heq; linarith
    have hpq' : ((3*R:ℕ):ℚ)*(((3*R:ℕ):ℚ)+2*t^3)*
        (((3*R:ℕ):ℚ)+4*t^3)*(((3*R:ℕ):ℚ)+6*t^3)=(6*(A:ℚ)*B)^3 := by
      rw [heq] at hpq
      convert hpq using 1; ring
    have hz := signed_product_zero_of_double_cube_step ((3*R:ℕ):ℚ) t (6*(A:ℚ)*B) ht0 hpq'
    have hpositive : 0<((3*R:ℕ):ℚ)*(((3*R:ℕ):ℚ)+T)*(((3*R:ℕ):ℚ)+2*T)*
        (((3*R:ℕ):ℚ)+3*T) := by positivity
    rw [hz] at hpq
    exact (ne_of_gt hpositive) (by simpa using hpq)

/-- The reconstructed step is also a unit at all four fixed test primes. -/
theorem step_coprime_15561 (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    T.Coprime 15561 := by
  obtain ⟨_,_,⟨x,hx,heq⟩,_,_⟩ :=
    step_restrictions A B S T hTpos hTS hodd hAB hB3 hS hT
  apply (ZMod.isUnit_iff_coprime T 15561).mp
  rw [heq]
  exact ((ZMod.isUnit_iff_coprime 5 15561).mpr (by decide)).mul (hx.pow 3)

#print axioms reconstruct
#print axioms quotient_restrictions
#print axioms step_restrictions
#print axioms coprime_mod_three_nonsquares
#print axioms quotient_nonsquares
#print axioms step_not_rational_cube_or_double_cube
#print axioms step_coprime_15561
end Erdos672FourCubicSquareStep
