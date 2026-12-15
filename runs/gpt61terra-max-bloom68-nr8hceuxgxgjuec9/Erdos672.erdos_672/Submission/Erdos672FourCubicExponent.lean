import Submission.Erdos672FourCubicSquareSystem

/-!
# Exact exponent collapse at four terms

The common-anchor profiles are excluded by the checked Eisenstein descent.
For either surviving mixed profile, the cube root of a primitive four-term
cube product is `6*A*B`, where `A ≡ B ≡ 2 (mod 3)`.  Thus the cube root is
`6 (mod 9)` and the four-term product has 3-adic valuation exactly three.
Consequently a hypothetical exponent divisible by three must **equal three**.
This proves all length-four multiple-of-three exponents except 3; it does
not prove the remaining cubic instance.  The admitted declarations in `Spec`
are not used by these results.
-/
namespace Erdos672FourCubicExponent
open Erdos672FourCubicPartial Erdos672FourCubicRows
  Erdos672FourCubicGlobalReduction Erdos672FourCubicSquareSystem

private lemma six_times_one_mod_three {A B q : ℕ} (hq : q=6*A*B)
    (hA : (A:ZMod 3)=2) (hB : (B:ZMod 3)=2) :
    (q:ZMod 9)=6 := by
  have hAB : ((A*B:ℕ):ZMod 3)=1 := by
    push_cast
    rw [hA,hB]
    decide
  have hcong : A*B ≡ 1 [MOD 3] := (ZMod.natCast_eq_natCast_iff (A*B) 1 3).mp (by simpa using hAB)
  have hcong9 : 6*(A*B) ≡ 6 [MOD 9] := by
    have hh := (hcong.mul_left' 6).of_dvd (by norm_num : 9∣6*3)
    simpa using hh
  apply (ZMod.natCast_eq_natCast_iff q 6 9).mpr
  rw [hq]
  simpa [Nat.mul_assoc] using hcong9

/-- In a primitive cube product the positive cubic root is 6 modulo 9. -/
theorem cube_product_root_mod_nine {n d q : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hp : product4 n d=q^3) : (q:ZMod 9)=6 := by
  rcases mixed_profiles_of_product4_multiple_three hn hd hcop (by decide : 3∣3) hp with h | h
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have hh : product4 n d=(6*(a*e)*(b*c))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(a*e)*(b*c) :=
      Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0) (hp.symm.trans hh)
    have h2' : n+2*d=c^3 := by simpa using h2
    obtain ⟨_,_,_,_,hA,hB⟩ := increasing_root_structure hcop h0 h1 h2' h3
    exact six_times_one_mod_three hq hA hB
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have hh : product4 n d=(6*(e*a)*(c*b))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(e*a)*(c*b) :=
      Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0) (hp.symm.trans hh)
    have h1' : n+d=b^3 := by simpa using h1
    obtain ⟨_,_,_,_,hA,hB⟩ := decreasing_root_structure hcop h0 h1' h2 h3
    exact six_times_one_mod_three hq hA hB

private lemma val3_one {T : ℕ} (hT : T ≠ 0)
    (h3 : 3 ∣ T) (h9 : ¬ 9 ∣ T) : padicValNat 3 T = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hl : 1 ≤ padicValNat 3 T := by
    apply (padicValNat_dvd_iff_le hT).mp
    simpa using h3
  have hu : padicValNat 3 T < 2 := by
    by_contra! hh
    have hd : 3^2 ∣ T := (padicValNat_dvd_iff_le hT).mpr hh
    exact h9 (by norm_num at hd ⊢; exact hd)
  omega

/-- The cubic root has 3-adic valuation one, hence the product has valuation three. -/
theorem cube_product_three_valuations {n d q : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hp : product4 n d = q^3) :
    padicValNat 3 q=1 ∧ padicValNat 3 (product4 n d)=3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq9 := cube_product_root_mod_nine hn hd hcop hp
  have hqcong : q ≡ 6 [MOD 9] := (ZMod.natCast_eq_natCast_iff q 6 9).mp (by simpa using hq9)
  have hq3 : 3∣q := by
    have hc3 := hqcong.of_dvd (by decide : 3∣9)
    have hh : q%3=0 := by simpa [Nat.ModEq] using hc3
    exact Nat.dvd_of_mod_eq_zero hh
  have hq9ne : ¬9∣q := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    have hqmod : q%9=6 := by simpa [Nat.ModEq] using hqcong
    omega
  have hqne : q ≠ 0 := by intro hh; subst q; exact hq9ne (dvd_zero 9)
  have hval : padicValNat 3 q=1 := val3_one hqne hq3 hq9ne
  refine ⟨hval,?_⟩
  rw [hp,padicValNat.pow,hval]

private def red9_81 : ZMod 81 →+* ZMod 9 :=
  ZMod.castHom (show 9∣81 by decide) (ZMod 9)

private lemma cube81_of_six_mod9 : ∀ q : ZMod 81,
    red9_81 q=6 → q^3=54 := by
  unfold red9_81
  decide

/-- The product is 54 modulo 81. -/
theorem cube_product_mod_eighty_one {n d q : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hp : product4 n d=q^3) :
    (product4 n d : ZMod 81)=54 := by
  have hq9 := cube_product_root_mod_nine hn hd hcop hp
  have hred : red9_81 (q:ZMod 81)=6 := by simpa [red9_81] using hq9
  have hq81 := cube81_of_six_mod9 (q:ZMod 81) hred
  rw [hp]
  simpa only [Nat.cast_pow] using hq81

/-- The cube root cannot itself be a proper perfect power. -/
theorem cube_product_root_not_proper_power {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) (m : ℕ) (hm : 2 ≤ m) (r : ℕ) :
    q ≠ r^m := by
  intro heq
  have hv := (cube_product_three_valuations hn hd hcop hp).1
  rw [heq,padicValNat.pow] at hv
  have hdiv : m ∣ 1 := ⟨padicValNat 3 r, hv.symm⟩
  have hm1 := Nat.eq_one_of_dvd_one hdiv
  omega

/-- A hypothetical exponent divisible by three must in fact be three. -/
theorem product4_multiple_three_exponent_eq_three {n d q l : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hcop : n.Coprime d) (hl : 3∣l) (hp : product4 n d=q^l) :
    l=3 ∧ (q:ZMod 9)=6 ∧ padicValNat 3 q=1 ∧
      padicValNat 3 (product4 n d)=3 ∧ (product4 n d:ZMod 81)=54 := by
  obtain ⟨r,hr⟩ := hl
  have hp3 : product4 n d=(q^r)^3 := by
    rw [hr] at hp
    simpa only [pow_mul,Nat.mul_comm 3 r] using hp
  have hv := (cube_product_three_valuations hn hd hcop hp3).2
  have hv' : l*padicValNat 3 q=3 := by
    have hh := hv
    rw [hp,padicValNat.pow] at hh
    exact hh
  have hdiv : l∣3 := ⟨padicValNat 3 q, hv'.symm⟩
  have hl3 : l=3 := Nat.dvd_antisymm hdiv (by rw [hr]; exact dvd_mul_right 3 r)
  have hp3' : product4 n d=q^3 := by simpa [hl3] using hp
  refine ⟨hl3,cube_product_root_mod_nine hn hd hcop hp3',
    (cube_product_three_valuations hn hd hcop hp3').1,hv, cube_product_mod_eighty_one hn hd hcop hp3'⟩

/-- All length-four exponents divisible by three, other than the cubic
case itself, are excluded unconditionally. -/
theorem erdos672_four_multiple_three_ne_three (l : ℕ) (hl : 3∣l) (hne : l≠3) :
    Erdos672.Erdos672With 4 l := by
  apply (ExploreAP.erdos_formula_iff 4 l).mpr
  intro n hn d hd hcop q hp
  have hp' : product4 n d=q^l := by simpa [range_product4] using hp
  exact hne (product4_multiple_three_exponent_eq_three hn hd hcop hl hp').1

/-- In particular this settles every multiple of three at least six. -/
theorem erdos672_four_multiple_three_ge_six (l : ℕ)
    (hl : 3 ∣ l) (hge : 6 ≤ l) : Erdos672.Erdos672With 4 l :=
  erdos672_four_multiple_three_ne_three l hl (by omega)

/-- A concrete instance: the length-four product is not a ninth power. -/
theorem erdos672_four_nine : Erdos672.Erdos672With 4 9 :=
  erdos672_four_multiple_three_ne_three 9 (by decide) (by decide)

#print axioms cube_product_root_mod_nine
#print axioms cube_product_three_valuations
#print axioms cube_product_root_not_proper_power
#print axioms cube_product_mod_eighty_one
#print axioms product4_multiple_three_exponent_eq_three
#print axioms erdos672_four_multiple_three_ne_three
#print axioms erdos672_four_multiple_three_ge_six
#print axioms erdos672_four_nine
end Erdos672FourCubicExponent
