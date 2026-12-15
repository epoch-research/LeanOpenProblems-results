import Submission.Erdos672FourCubicResidues

/-!
# Sharpened 3-adic restrictions at length four

The statements in this file are unconditional necessary conditions, not a
solution of the global four-term problem.  The mixed profile is still
soluble over every finite completion.
-/

namespace Erdos672FourCubicLocalSharp
open Erdos672FourCubicPartial Erdos672FourCubicRows Erdos672FourCubicResidues

private def red3_9 : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)

set_option maxHeartbeats 0 in
/-- A unit solution of `2b³=e³+3a³` forces `a³=b³` and `e³=-b³` modulo 9. -/
lemma unit_cubes_mod_nine (a b e : ZMod 9)
    (hb : red3_9 b ≠ 0) (h : 2*b^3=e^3+3*a^3) :
    a^3=b^3 ∧ e^3= -(b^3) := by
  revert a b e
  unfold red3_9
  decide

/-- The mixed cubic relations force the quotient numerator and denominator
 to have the same cube modulo 9; the denominator is a 3-adic unit. -/
theorem mixed_root_quotient_mod_nine (a b c e : ℕ)
    (hb : ¬ 3 ∣ b) (h1 : 2*b^3=e^3+3*a^3)
    (h2 : 9*a^3+c^3=8*b^3) :
    ¬ 3 ∣ b*c ∧ ((a*e:ℕ):ZMod 9)^3=((b*c:ℕ):ZMod 9)^3 := by
  have hb9 : red3_9 (b:ZMod 9) ≠ 0 := by
    simpa [red3_9] using mt (ZMod.natCast_eq_zero_iff b 3).mp hb
  have h19 : 2*(b:ZMod 9)^3=(e:ZMod 9)^3+3*(a:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) h1
  obtain ⟨ha9,he9⟩ := unit_cubes_mod_nine (a:ZMod 9) b e hb9 h19
  have h29 : 9*(a:ZMod 9)^3+(c:ZMod 9)^3=8*(b:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) h2
  have hc9 : (c:ZMod 9)^3= -(b:ZMod 9)^3 := by
    linear_combination h29-9*ha9
  have hc : ¬3 ∣ c := by
    intro hc
    have hdiv : 3 ∣ 8*b^3 := by
      rw [← h2]
      have hd9 : 3 ∣ 9*a^3 := ⟨3*a^3,by ring⟩
      exact dvd_add hd9 (dvd_pow hc (by decide))
    have hb3 : 3 ∣ b^3 := (Nat.prime_three.dvd_mul.mp hdiv).resolve_left (by decide)
    exact hb (Nat.prime_three.dvd_of_dvd_pow hb3)
  refine ⟨Nat.prime_three.not_dvd_mul hb hc, ?_⟩
  simp only [Nat.cast_mul, mul_pow]
  rw [ha9,he9,hc9]

/-- Transport a finite-prime root sieve to the numerator/denominator
quotient of the symmetric genus-two map. -/
private lemma mixed_root_quotient_from_sieve (p : ℕ)
    (sieve : ∀ a b c e : ZMod p, 9*a^3+c^3=8*b^3 →
      4*b^3+6*e^3=2*c^3 → a^3=b^3)
    (a b c e : ℕ) (h1 : 2*b^3=e^3+3*a^3)
    (h2 : 9*a^3+c^3=8*b^3) :
    ((a*e:ℕ):ZMod p)^3=((b*c:ℕ):ZMod p)^3 := by
  have h1p : 2*(b:ZMod p)^3=(e:ZMod p)^3+3*(a:ZMod p)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod p)) h1
  have h2p : 9*(a:ZMod p)^3+(c:ZMod p)^3=8*(b:ZMod p)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod p)) h2
  have h3p : 4*(b:ZMod p)^3+6*(e:ZMod p)^3=2*(c:ZMod p)^3 := by
    linear_combination -6*h1p-2*h2p
  have hab := sieve (a:ZMod p) b c e h2p h3p
  have hec : (e:ZMod p)^3=(c:ZMod p)^3 := by
    linear_combination -h1p-h2p+6*hab
  simp only [Nat.cast_mul, mul_pow]
  rw [hab,hec]

/-- All four small-prime restrictions apply simultaneously to the quotient.
The modulus is `9*7*13*19 = 15561`. -/
theorem mixed_root_quotient_mod_15561 (a b c e : ℕ)
    (hb : ¬ 3 ∣ b) (h1 : 2*b^3=e^3+3*a^3)
    (h2 : 9*a^3+c^3=8*b^3) :
    ¬ 3 ∣ b*c ∧ ((a*e:ℕ):ZMod 15561)^3=((b*c:ℕ):ZMod 15561)^3 := by
  obtain ⟨hb3,h9⟩ := mixed_root_quotient_mod_nine a b c e hb h1 h2
  have h7 := mixed_root_quotient_from_sieve 7 mixed_cubes_equal_mod_7 a b c e h1 h2
  have h13 := mixed_root_quotient_from_sieve 13 mixed_cubes_equal_mod_13 a b c e h1 h2
  have h19 := mixed_root_quotient_from_sieve 19 mixed_cubes_equal_mod_19 a b c e h1 h2
  have h9m : (a*e)^3 ≡ (b*c)^3 [MOD 9] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 9).mp
    simpa only [Nat.cast_pow] using h9
  have h7m : (a*e)^3 ≡ (b*c)^3 [MOD 7] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 7).mp
    simpa only [Nat.cast_pow] using h7
  have h13m : (a*e)^3 ≡ (b*c)^3 [MOD 13] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 13).mp
    simpa only [Nat.cast_pow] using h13
  have h19m : (a*e)^3 ≡ (b*c)^3 [MOD 19] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 19).mp
    simpa only [Nat.cast_pow] using h19
  have h63 : (a*e)^3 ≡ (b*c)^3 [MOD 63] := by
    simpa using (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 7)).mp ⟨h9m,h7m⟩
  have h819 : (a*e)^3 ≡ (b*c)^3 [MOD 819] := by
    simpa using (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 63 13)).mp ⟨h63,h13m⟩
  have h15561 : (a*e)^3 ≡ (b*c)^3 [MOD 15561] := by
    simpa using (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 819 19)).mp ⟨h819,h19m⟩
  refine ⟨hb3,?_⟩
  have hh := (ZMod.natCast_eq_natCast_iff ((a*e)^3) ((b*c)^3) 15561).mpr h15561
  simpa only [Nat.cast_pow] using hh

/-- A convenient integral form of the congruence multiplication by 36. -/
private lemma linear_form_dvd_324 (m a b : ℕ)
    (heq : m+36*a^3=36*b^3)
    (h9 : (a:ZMod 9)^3=(b:ZMod 9)^3) : 324 ∣ m := by
  have hle : a^3 ≤ b^3 := by nlinarith only [heq]
  have hmod : a^3 ≡ b^3 [MOD 9] := by
    apply (ZMod.natCast_eq_natCast_iff (a^3) (b^3) 9).mp
    simpa only [Nat.cast_pow] using h9
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
  have hsum : b^3=a^3+9*t := by omega
  have hm : m=324*t := by nlinarith only [heq,hsum]
  exact ⟨t,hm⟩

/-- In the mixed profile, the stronger 3-adic congruence supplies a factor
of 324 in the indicated linear form. -/
theorem mixed_profile_divisible_324 {n d : ℕ} (hcop : n.Coprime d)
    (h : CubeProfile n d 9 4 1 6) : 324 ∣ 5*n+9*d := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have hn3 : 3 ∣ n := by rw [h0]; exact ⟨3*a^3,by ring⟩
  have hd3 : ¬ 3 ∣ d := by
    intro hh
    have hh' : 3 ∣ n.gcd d := Nat.dvd_gcd hn3 hh
    rw [hcop.gcd_eq_one] at hh'
    norm_num at hh'
  have hb3 : ¬ 3 ∣ b := by
    intro hh
    have hterm : 3 ∣ n+d := by
      rw [h1]
      exact dvd_mul_of_dvd_right (dvd_pow hh (by decide)) _
    apply hd3
    omega
  have heq : 2*b^3=e^3+3*a^3 := by nlinarith only [h0,h1,h3]
  have heq9 : 2*(b:ZMod 9)^3=(e:ZMod 9)^3+3*(a:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) heq
  have hb9 : red3_9 (b:ZMod 9) ≠ 0 := by
    simpa [red3_9] using mt (ZMod.natCast_eq_zero_iff b 3).mp hb3
  have hcubes := (unit_cubes_mod_nine (a:ZMod 9) b e hb9 heq9).1
  apply linear_form_dvd_324 (5*n+9*d) a b
  · nlinarith only [h0,h1]
  · exact hcubes

/-- The reflected mixed profile has the corresponding divisibility. -/
theorem reversed_mixed_profile_divisible_324 {n d : ℕ} (hcop : n.Coprime d)
    (h : CubeProfile n d 6 1 4 9) : 324 ∣ 5*n+6*d := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have hn3 : 3 ∣ n := by rw [h0]; exact ⟨2*a^3,by ring⟩
  have hd3 : ¬ 3 ∣ d := by
    intro hh
    have hh' : 3 ∣ n.gcd d := Nat.dvd_gcd hn3 hh
    rw [hcop.gcd_eq_one] at hh'
    norm_num at hh'
  have hc3 : ¬ 3 ∣ c := by
    intro hh
    have hterm : 3 ∣ n+2*d := by
      rw [h2]
      exact dvd_mul_of_dvd_right (dvd_pow hh (by decide)) _
    apply hd3
    omega
  have heq : 2*c^3=a^3+3*e^3 := by nlinarith only [h0,h2,h3]
  have heq9 : 2*(c:ZMod 9)^3=(a:ZMod 9)^3+3*(e:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) heq
  have hc9 : red3_9 (c:ZMod 9) ≠ 0 := by
    simpa [red3_9] using mt (ZMod.natCast_eq_zero_iff c 3).mp hc3
  have hcubes := (unit_cubes_mod_nine (e:ZMod 9) c a hc9 heq9).1
  apply linear_form_dvd_324 (5*n+6*d) e c
  · nlinarith only [h2,h3]
  · exact hcubes

/-- Combining the 3-adic improvement with the auxiliary primes. -/
theorem mixed_profile_divisible_560196 {n d : ℕ} (hcop : n.Coprime d)
    (h : CubeProfile n d 9 4 1 6) : 560196 ∣ 5*n+9*d := by
  have hc : Nat.Coprime 324 1729 := by decide
  simpa using hc.mul_dvd_of_dvd_of_dvd (mixed_profile_divisible_324 hcop h)
    (mixed_profile_divisible_1729 h)

/-- The same sharper modulus in the reflected mixed profile. -/
theorem reversed_mixed_profile_divisible_560196 {n d : ℕ} (hcop : n.Coprime d)
    (h : CubeProfile n d 6 1 4 9) : 560196 ∣ 5*n+6*d := by
  have hc : Nat.Coprime 324 1729 := by decide
  simpa using hc.mul_dvd_of_dvd_of_dvd (reversed_mixed_profile_divisible_324 hcop h)
    (reversed_mixed_profile_divisible_1729 h)

/-- A primitive four-term witness to an exponent divisible by 3 must
satisfy this explicit lower bound. -/
theorem product4_multiple_three_lower_bound_sharp {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hp : product4 n d=q^l) : 560196 ≤ 5*n+9*d := by
  rcases four_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h | h | h
  · have hb : 333396 ≤ n := Nat.le_of_dvd hn (common_profile_divisible_333396 h)
    omega
  · exact Nat.le_of_dvd (by omega) (mixed_profile_divisible_560196 hcop h)
  · have hb : 560196 ≤ 5*n+6*d :=
      Nat.le_of_dvd (by omega) (reversed_mixed_profile_divisible_560196 hcop h)
    omega
  · have hb : 333396 ≤ n+3*d := Nat.le_of_dvd (by omega)
      (reversed_common_profile_divisible_333396 h)
    omega

/-- In particular, no primitive positive progression ending at or below
112040 has a product whose exponent is divisible by three. -/
theorem product4_not_multiple_three_of_last_le_112040 {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hlast : n+3*d ≤ 112040) : product4 n d ≠ q^l := by
  intro hp
  have hb := product4_multiple_three_lower_bound_sharp hn hd hcop hl hp
  omega

#print axioms unit_cubes_mod_nine
#print axioms mixed_root_quotient_mod_nine
#print axioms mixed_root_quotient_mod_15561
#print axioms mixed_profile_divisible_324
#print axioms reversed_mixed_profile_divisible_324
#print axioms mixed_profile_divisible_560196
#print axioms reversed_mixed_profile_divisible_560196
#print axioms product4_multiple_three_lower_bound_sharp
#print axioms product4_not_multiple_three_of_last_le_112040

end Erdos672FourCubicLocalSharp
