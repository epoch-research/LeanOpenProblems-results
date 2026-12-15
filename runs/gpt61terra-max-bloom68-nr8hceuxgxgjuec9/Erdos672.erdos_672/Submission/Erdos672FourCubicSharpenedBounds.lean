import Submission.Erdos672FourCubicPrimePowerDescent

/-!
# Sharper numerical consequences of the prime-power descent

The earlier character sieve leaves 2393, 3701, and 4289 as the only
candidates below 7439; all three are prime.  The new prime-power descent
therefore raises the lower bounds for a hypothetical square-system point to
`A ≥ 7439`, `B ≥ 17712`, and improves the corresponding four-term root and
last-term bounds.  These are partial results, not a global exclusion.
-/
namespace Erdos672FourCubicSharpenedBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem finite_candidates : ∀ i : Fin 841,
    (((2393+6*i.val:ℕ):ZMod 7)^3= -1) →
    (((2393+6*i.val:ℕ):ZMod 13)^6=1) →
    (((2393+6*i.val:ℕ):ZMod 19)^9= -1) →
    ((((2393+6*i.val:ℕ):ZMod 31)^15=0) ∨ (((2393+6*i.val:ℕ):ZMod 31)^15= -1)) →
    ((((2393+6*i.val:ℕ):ZMod 43)^21=0) ∨ (((2393+6*i.val:ℕ):ZMod 43)^21= -1)) →
    (((2393+6*i.val:ℕ):ZMod 61)^30=1) →
    ((((2393+6*i.val:ℕ):ZMod 109)^54=0) ∨ (((2393+6*i.val:ℕ):ZMod 109)^54=1)) →
    ((((2393+6*i.val:ℕ):ZMod 229)^114=0) ∨ (((2393+6*i.val:ℕ):ZMod 229)^114=1)) →
    2393+6*i.val=2393 ∨ 2393+6*i.val=3701 ∨ 2393+6*i.val=4289 := by decide


open Erdos672FourCubicSizeSieve Erdos672FourCubicSquareStep
  Erdos672FourCubicPrimePowerDescent Erdos672FourCubicPartial
  Erdos672FourCubicRows Erdos672FourCubicSquareSystem
  Erdos672FourCubicGlobalReduction Erdos672FourCubicQuadraticSieve

/-- The eight character conditions have only three candidates below 7439;
they are all prime and are excluded by the prime-power descent. -/
theorem sharpened_lower_bound_from_characters (A : ℕ)
    (hAlo : 2393≤A) (hodd : ¬2∣A) (ha3 : (A:ZMod 3)=2)
    (hnot : ¬IsPrimePow A)
    (ha7 : (A:ZMod 7)^3= -1) (ha13 : (A:ZMod 13)^6=1)
    (ha19 : (A:ZMod 19)^9= -1)
    (ha31 : (A:ZMod 31)^15=0 ∨ (A:ZMod 31)^15= -1)
    (ha43 : (A:ZMod 43)^21=0 ∨ (A:ZMod 43)^21= -1)
    (ha61 : (A:ZMod 61)^30=1)
    (ha109 : (A:ZMod 109)^54=0 ∨ (A:ZMod 109)^54=1)
    (ha229 : (A:ZMod 229)^114=0 ∨ (A:ZMod 229)^114=1) :
    7439≤A := by
  by_contra! hsmall
  have hmod2 : A%2=1 := by
    have hh : A%2≠0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hodd
    omega
  have hmod3 : A%3=2 := by
    have hh := (ZMod.natCast_eq_natCast_iff A 2 3).mp ha3
    simpa [Nat.ModEq] using hh
  have hmod6 : A%6=5 := by omega
  let i : Fin 841 := ⟨(A-2393)/6,by omega⟩
  have hre : 2393+6*i.val=A := by dsimp [i]; omega
  have hcand := finite_candidates i
    (by simpa [hre] using ha7) (by simpa [hre] using ha13)
    (by simpa [hre] using ha19) (by simpa [hre] using ha31)
    (by simpa [hre] using ha43) (by simpa [hre] using ha61)
    (by simpa [hre] using ha109) (by simpa [hre] using ha229)
  rw [hre] at hcand
  rcases hcand with h | h | h
  · apply hnot
    rw [h]
    exact (by norm_num : Nat.Prime 2393).isPrimePow
  · apply hnot
    rw [h]
    exact (by norm_num : Nat.Prime 3701).isPrimePow
  · apply hnot
    rw [h]
    exact (by norm_num : Nat.Prime 4289).isPrimePow

/-- The exact positive primitive system forces the sharper simultaneous
bounds `7439 ≤ A` and `17712 ≤ B`. -/
theorem square_system_sharper_bounds (A B S T : ℕ)
    (hTpos : 0<T) (hTS : T<S)
    (hodd : ¬2∣A) (hAB : A.Coprime B) (hB3 : ¬3∣B)
    (hS : 2*B^3=3*A^3+S^2) (hT : 2*B^3=27*A^3+T^2) :
    7439≤A ∧ 17712≤B := by
  have hAlo := square_system_numerator_lower_bound A B S T hTpos hTS hodd hAB hB3 hS hT
  have hnot := square_system_A_not_prime_power A B S T (by omega) hTpos hTS hodd hAB hB3 hS hT
  have hchars := square_system_characters A B S T hTpos hTS hodd hAB hB3 hS hT
  obtain ⟨⟨ha7,_⟩,⟨ha13,_⟩,⟨ha19,_⟩,ha31,ha43,ha61,_,_,_,ha109,ha229⟩ := hchars
  have ha3 := (quotient_restrictions A B S T hTpos hTS hodd hAB hB3 hS hT).1
  have hA := sharpened_lower_bound_from_characters A hAlo hodd ha3 hnot
    ha7 ha13 ha19 ha31 ha43 ha61 ha109 ha229
  have hratio := fifty_A_lt_twentyone_B A B T (by omega) hTpos hT
  constructor <;> omega


private theorem mixed_sharper_root_bound (a b c e d : ℕ) (ha : 0<a) (he : 0<e) (hd : 0<d)
    (hodd : ¬2∣a*e) (hcop : (a*e).Coprime (b*c))
    (ha3 : ((a*e:ℕ):ZMod 3)=2)
    (h1 : 2*b^3=e^3+3*a^3) (h2 : 9*a^3+c^3=8*b^3)
    (hstep : d+3*a^3=2*e^3 ∨ d+2*e^3=3*a^3) :
    790557408≤6*(a*e)*(b*c) := by
  have hchars := mixed_quotient_characters a b c e hcop h1 h2
  obtain ⟨⟨ha7,_⟩,⟨ha13,_⟩,⟨ha19,_⟩,ha31,ha43,ha61,_,_,_,ha109,ha229⟩ := hchars
  have hlo : 2393≤a*e := lower_bound_from_characters (a*e) hodd ha3
    (by simpa only [Nat.cast_mul] using ha7) (by simpa only [Nat.cast_mul] using ha13)
    (by simpa only [Nat.cast_mul] using ha19) (by simpa only [Nat.cast_mul] using ha31)
    (by simpa only [Nat.cast_mul] using ha43) (by simpa only [Nat.cast_mul] using ha61)
    (by simpa only [Nat.cast_mul] using ha109) (by simpa only [Nat.cast_mul] using ha229)
  have ha3not : ¬3∣a*e := by
    intro hh
    have hz : ((a*e:ℕ):ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hh
    rw [hz] at ha3
    exact (by decide : (0:ZMod 3)≠2) ha3
  have hnot := mixed_outer_product_not_prime_power a b c e ha he hodd ha3not hcop h1 h2
  have hA : 7439≤a*e := sharpened_lower_bound_from_characters (a*e) hlo hodd ha3 hnot
    (by simpa only [Nat.cast_mul] using ha7) (by simpa only [Nat.cast_mul] using ha13)
    (by simpa only [Nat.cast_mul] using ha19) (by simpa only [Nat.cast_mul] using ha31)
    (by simpa only [Nat.cast_mul] using ha43) (by simpa only [Nat.cast_mul] using ha61)
    (by simpa only [Nat.cast_mul] using ha109) (by simpa only [Nat.cast_mul] using ha229)
  have hT := (mixed_square_identities a b c e d h1 h2 hstep).2
  have hratio := fifty_A_lt_twentyone_B (a*e) (b*c) d (by omega) hd hT
  have hB : 17712≤b*c := by omega
  calc
    790557408=6*7439*17712 := by norm_num
    _ ≤ 6*(a*e)*(b*c) := by gcongr

/-- A primitive four-term cube-product root is at least 790557408. -/
theorem product4_cube_root_sharper_bound {n d q : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) : 790557408≤q := by
  rcases mixed_profiles_of_product4_multiple_three hn hd hcop (by decide : 3∣3) hp with h | h
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have ha : 0<a := by
      by_contra! hh
      have ha0 : a=0 := by omega
      simp [ha0] at h0
      omega
    have he : 0<e := by
      by_contra! hh
      have he0 : e=0 := by omega
      simp [he0] at h3
      omega
    have h2' : n+2*d=c^3 := by simpa using h2
    obtain ⟨hodd,hAEBC,_,_,hA3,_⟩ := increasing_root_structure hcop h0 h1 h2' h3
    have heq1 : 2*b^3=e^3+3*a^3 := by nlinarith only [h0,h1,h3]
    have heq2 : 9*a^3+c^3=8*b^3 := by nlinarith only [h0,h1,h2']
    have hstep : d+3*a^3=2*e^3 := by nlinarith only [h0,h3]
    have hprod : product4 n d=(6*(a*e)*(b*c))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(a*e)*(b*c) :=
      Nat.pow_left_injective (by decide : (3:ℕ)≠0) (hp.symm.trans hprod)
    rw [hq]
    exact mixed_sharper_root_bound a b c e d ha he hd hodd hAEBC hA3 heq1 heq2 (Or.inl hstep)
  · obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
    have ha : 0<e := by
      by_contra! hh
      have he0 : e=0 := by omega
      simp [he0] at h3
      omega
    have he : 0<a := by
      by_contra! hh
      have ha0 : a=0 := by omega
      simp [ha0] at h0
      omega
    have h1' : n+d=b^3 := by simpa using h1
    obtain ⟨hodd,hAEBC,_,_,hA3,_⟩ := decreasing_root_structure hcop h0 h1' h2 h3
    have heq1 : 2*c^3=a^3+3*e^3 := by nlinarith only [h0,h2,h3]
    have heq2 : 9*e^3+b^3=8*c^3 := by nlinarith only [h1',h2,h3]
    have hstep : d+2*a^3=3*e^3 := by nlinarith only [h0,h3]
    have hprod : product4 n d=(6*(e*a)*(c*b))^3 := by
      dsimp [product4]
      rw [h3,h2,h1,h0]
      ring
    have hq : q=6*(e*a)*(c*b) :=
      Nat.pow_left_injective (by decide : (3:ℕ)≠0) (hp.symm.trans hprod)
    rw [hq]
    exact mixed_sharper_root_bound e c b a d ha he hd hodd hAEBC hA3 heq1 heq2 (Or.inr hstep)

/-- For all exponents divisible by 3, any counterexample has a much larger
root and last term than the preceding character-only bound. -/
theorem product4_multiple_three_sharper_bounds {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hp : product4 n d=q^l) : 790557408≤q ∧ 4714656<n+3*d := by
  have hl3 := (Erdos672FourCubicExponent.product4_multiple_three_exponent_eq_three
    hn hd hcop hl hp).1
  have hp3 : product4 n d=q^3 := by simpa [hl3] using hp
  have hq := product4_cube_root_sharper_bound hn hd hcop hp3
  have hprod : product4 n d ≤ (n+3*d)^4 := by
    unfold product4
    calc
      n*(n+d)*(n+2*d)*(n+3*d) ≤ (n+3*d)*(n+3*d)*(n+3*d)*(n+3*d) := by gcongr <;> omega
      _ = (n+3*d)^4 := by ring
  have hqpow : (790557408:ℕ)^3 ≤ q^3 := Nat.pow_le_pow_left hq 3
  have hnum : (4714656:ℕ)^4 < (790557408:ℕ)^3 := by norm_num
  refine ⟨hq,?_⟩
  by_contra! hlast
  have hlastpow : (n+3*d)^4 ≤ (4714656:ℕ)^4 := Nat.pow_le_pow_left hlast 4
  rw [hp3] at hprod
  omega


/-- Thus every primitive positive progression with last term at most
4714656 is excluded for every exponent divisible by 3. -/
theorem product4_not_multiple_three_of_last_le_4714656 {n d q l : ℕ}
    (hn : 0<n) (hd : 0<d) (hcop : n.Coprime d) (hl : 3∣l)
    (hlast : n+3*d≤4714656) : product4 n d≠q^l := by
  intro hp
  have hh := (product4_multiple_three_sharper_bounds hn hd hcop hl hp).2
  omega

#print axioms sharpened_lower_bound_from_characters
#print axioms square_system_sharper_bounds
#print axioms product4_cube_root_sharper_bound
#print axioms product4_multiple_three_sharper_bounds
#print axioms product4_not_multiple_three_of_last_le_4714656
end Erdos672FourCubicSharpenedBounds
