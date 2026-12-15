import Submission.Erdos672CubicApplications
import Submission.Erdos672ZeroSum

/-!
# Necessary conditions for a four-term cubic product

This file proves unconditional restrictions on a hypothetical primitive
four-term cube product. It does not assert that such a product exists, nor
that the complete `Erdos672With 4 3` statement has been proved.
-/

open scoped BigOperators

namespace Erdos672FourCubicPartial

open Erdos672CubicDescent

/-- The literal four-term product. -/
def product4 (n d : ℕ) : ℕ := n*(n+d)*(n+2*d)*(n+3*d)

lemma range_product4 (n d : ℕ) :
    (∏ i ∈ Finset.range 4, (n+i*d)) = product4 n d := by
  simp [product4, Finset.prod_range_succ]

/-- In a putative cube product, any term indivisible by both 2 and 3 is
itself a cube. The large-prime part follows from the general row theorem. -/
theorem term_cube_of_coprime_six {n d q i : ℕ}
    (hn : 0 < n) (hcop : n.Coprime d) (hi : i < 4)
    (hp : product4 n d = q^3)
    (h2 : ¬ 2 ∣ n+i*d) (h3 : ¬ 3 ∣ n+i*d) :
    ∃ a : ℕ, n+i*d=a^3 := by
  have hrange : (∏ j ∈ Finset.range 4, (n+j*d))=q^3 := by
    rw [range_product4]; exact hp
  apply Erdos672ZeroSum.power_of_valuation_congruences (by omega : n+i*d ≠ 0)
  intro p hprime
  by_cases hlarge : 4 ≤ p
  · exact Erdos672PrimeRows.large_prime_row_eq_zero_of_power
      hn (by decide) hcop hprime hlarge hrange i hi
  · have hp23 : p=2 ∨ p=3 := by
      have htwo := hprime.two_le
      omega
    rcases hp23 with rfl | rfl
    · simp [padicValNat.eq_zero_of_not_dvd h2]
    · simp [padicValNat.eq_zero_of_not_dvd h3]

/-- If the first term of a positive four-term AP is a cube, its whole
product cannot be a cube. No gcd condition is used. -/
theorem product4_not_cube_if_first_cube {n d q a : ℕ}
    (hn : 0 < n) (hd : 0 < d) (ha : n=a^3) : product4 n d ≠ q^3 := by
  intro hp
  have ha0 : (a:ℚ) ≠ 0 := by
    have : a ≠ 0 := by intro h; simp [h] at ha; omega
    exact_mod_cast this
  have hh : (a:ℚ)^3 * (((n:ℚ)+d)*((n:ℚ)+2*d)*((n:ℚ)+3*d)) = (q:ℚ)^3 := by
    have hh' : a^3*((n+d)*(n+2*d)*(n+3*d))=q^3 := by
      rw [← ha]; simpa [product4, Nat.mul_assoc] using hp
    exact_mod_cast hh'
  have hrest : (((n:ℚ)+d)*((n:ℚ)+2*d)*((n:ℚ)+3*d)) = ((q:ℚ)/(a:ℚ))^3 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 3 ha0)]
    nlinarith only [hh]
  apply positive_rational_AP_product_not_cube
    ((n:ℚ)+d) ((n:ℚ)+2*d) ((n:ℚ)+3*d) ((q:ℚ)/(a:ℚ))
    (by positivity) (by positivity) (by positivity) (by ring) (by
      have hdq : (0:ℚ) < d := by exact_mod_cast hd
      linarith)
  exact hrest

/-- The symmetric deletion of a cubic last term. -/
theorem product4_not_cube_if_last_cube {n d q a : ℕ}
    (hn : 0 < n) (hd : 0 < d) (ha : n+3*d=a^3) : product4 n d ≠ q^3 := by
  intro hp
  have ha0 : (a:ℚ) ≠ 0 := by
    have : a ≠ 0 := by intro h; simp [h] at ha; omega
    exact_mod_cast this
  have hh : (a:ℚ)^3 * ((n:ℚ)*((n:ℚ)+d)*((n:ℚ)+2*d)) = (q:ℚ)^3 := by
    have hh' : a^3*(n*(n+d)*(n+2*d))=q^3 := by
      rw [← ha]
      calc
        _ = product4 n d := by dsimp [product4]; ring
        _ = q^3 := hp
    exact_mod_cast hh'
  have hrest : ((n:ℚ)*((n:ℚ)+d)*((n:ℚ)+2*d)) = ((q:ℚ)/(a:ℚ))^3 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 3 ha0)]
    nlinarith only [hh]
  apply positive_rational_AP_product_not_cube
    (n:ℚ) ((n:ℚ)+d) ((n:ℚ)+2*d) ((q:ℚ)/(a:ℚ))
    (by exact_mod_cast hn) (by positivity) (by positivity) (by ring) (by
      have hdq : (0:ℚ) < d := by exact_mod_cast hd
      linarith)
  exact hrest

/-- Every hypothetical primitive four-term cube-product witness starts
with a multiple of 3. -/
theorem three_dvd_start_of_product4_cube {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) : 3 ∣ n := by
  by_contra hn3
  by_cases hn2 : 2 ∣ n
  · have hd2 : ¬ 2 ∣ d := by
      intro hd2
      have hh : 2 ∣ n.gcd d := Nat.dvd_gcd hn2 hd2
      rw [hcop.gcd_eq_one] at hh
      norm_num at hh
    have h2 : ¬ 2 ∣ n+3*d := by omega
    have h3 : ¬ 3 ∣ n+3*d := by omega
    obtain ⟨a,ha⟩ := term_cube_of_coprime_six hn hcop (i := 3) (by decide)
      hp (by simpa using h2) (by simpa using h3)
    exact product4_not_cube_if_last_cube hn hd ha hp
  · obtain ⟨a,ha⟩ := term_cube_of_coprime_six hn hcop (i := 0) (by decide)
      hp (by simpa using hn2) (by simpa using hn3)
    exact product4_not_cube_if_first_cube hn hd (by simpa using ha) hp

/-- Consequently the common difference is a 3-adic unit. -/
theorem three_not_dvd_step_of_product4_cube {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) : ¬ 3 ∣ d := by
  intro h3d
  have h3n := three_dvd_start_of_product4_cube hn hd hcop hp
  have hh : 3 ∣ n.gcd d := Nat.dvd_gcd h3n h3d
  rw [hcop.gcd_eq_one] at hh
  norm_num at hh

private def red3_27 : ZMod 27 →+* ZMod 3 :=
  ZMod.castHom (show 3 ∣ 27 by decide) (ZMod 3)

private def red9_27 : ZMod 27 →+* ZMod 9 :=
  ZMod.castHom (show 9 ∣ 27 by decide) (ZMod 9)

private def CubeResidue9 (x : ZMod 9) : Prop := x=0 ∨ x=1 ∨ x= -1

private lemma cube_residue9 (x : ZMod 9) : CubeResidue9 (x^3) := by
  revert x
  unfold CubeResidue9
  decide

private lemma cube_not_nine_mod27 (x : ZMod 27) : x^3 ≠ 9 := by
  revert x
  decide

set_option maxHeartbeats 0 in
/-- If the middle terms are cubes and the 3-row is nontrivial, the
product is 9 modulo 27. The finite calculation is checked by the kernel. -/
private lemma middle_cubes_residue27 : ∀ n d : ZMod 27,
    red3_27 n=0 → red3_27 d ≠ 0 →
    CubeResidue9 (red9_27 (n+d)) → CubeResidue9 (red9_27 (n+2*d)) →
    n*(n+d)*(n+2*d)*(n+3*d)=9 := by
  unfold CubeResidue9 red3_27 red9_27
  decide

/-- Every hypothetical primitive four-term cube-product witness has odd
common difference. The proof combines isolation of the two middle terms
with a kernel-checked mod-27 obstruction. -/
theorem two_not_dvd_step_of_product4_cube {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) : ¬ 2 ∣ d := by
  intro hd2
  have hn2 : ¬ 2 ∣ n := by
    intro hn2
    have hh : 2 ∣ n.gcd d := Nat.dvd_gcd hn2 hd2
    rw [hcop.gcd_eq_one] at hh
    norm_num at hh
  have hn3 := three_dvd_start_of_product4_cube hn hd hcop hp
  have hd3 := three_not_dvd_step_of_product4_cube hn hd hcop hp
  have h12 : ¬ 2 ∣ n+1*d := by omega
  have h13 : ¬ 3 ∣ n+1*d := by omega
  have h22 : ¬ 2 ∣ n+2*d := by omega
  have h23 : ¬ 3 ∣ n+2*d := by omega
  obtain ⟨a,ha⟩ := term_cube_of_coprime_six hn hcop (i := 1) (by decide) hp h12 h13
  obtain ⟨b,hb⟩ := term_cube_of_coprime_six hn hcop (i := 2) (by decide) hp h22 h23
  have hn3' : red3_27 (n:ZMod 27)=0 := by
    simpa [red3_27] using (ZMod.natCast_eq_zero_iff n 3).mpr hn3
  have hd3' : red3_27 (d:ZMod 27) ≠ 0 := by
    simpa [red3_27] using (mt (ZMod.natCast_eq_zero_iff d 3).mp hd3)
  have ha9 : (n:ZMod 9)+(d:ZMod 9)=(a:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) ha
  have hb9 : (n:ZMod 9)+2*(d:ZMod 9)=(b:ZMod 9)^3 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod 9)) hb
  have hA : CubeResidue9 (red9_27 ((n:ZMod 27)+(d:ZMod 27))) := by
    have he : red9_27 ((n:ZMod 27)+(d:ZMod 27)) = (n:ZMod 9)+(d:ZMod 9) := by
      simp [red9_27]
    rw [he,ha9]
    exact cube_residue9 (a:ZMod 9)
  have hB : CubeResidue9 (red9_27 ((n:ZMod 27)+2*(d:ZMod 27))) := by
    have he : red9_27 ((n:ZMod 27)+2*(d:ZMod 27)) = (n:ZMod 9)+2*(d:ZMod 9) := by
      simp only [map_add, map_mul, map_ofNat]
      simp [red9_27]
    rw [he,hb9]
    exact cube_residue9 (b:ZMod 9)
  have hl := middle_cubes_residue27 (n:ZMod 27) (d:ZMod 27) hn3' hd3' hA hB
  have hcast : (n:ZMod 27)*((n:ZMod 27)+d)*((n:ZMod 27)+2*d)*
      ((n:ZMod 27)+3*d)=(q:ZMod 27)^3 := by
    simpa [product4] using congrArg (fun t : ℕ => (t:ZMod 27)) hp
  exact cube_not_nine_mod27 (q:ZMod 27) (hcast.symm.trans hl)

set_option maxHeartbeats 0 in
private lemma endpoint_residue27 : ∀ n d q : ZMod 27,
    red3_27 n=0 → red3_27 d ≠ 0 →
    n*(n+d)*(n+2*d)*(n+3*d)=q^3 →
    (red9_27 n=0 ∧ red9_27 (n+3*d) ≠ 0) ∨
      (red9_27 n ≠ 0 ∧ red9_27 (n+3*d)=0) := by
  unfold red3_27 red9_27
  decide

/-- Exactly one endpoint is a multiple of 9 in a hypothetical witness. -/
theorem exactly_one_endpoint_divisible_nine {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : product4 n d=q^3) :
    (9 ∣ n ∧ ¬ 9 ∣ n+3*d) ∨ (¬ 9 ∣ n ∧ 9 ∣ n+3*d) := by
  have hn3 := three_dvd_start_of_product4_cube hn hd hcop hp
  have hd3 := three_not_dvd_step_of_product4_cube hn hd hcop hp
  have hn3' : red3_27 (n:ZMod 27)=0 := by
    simpa [red3_27] using (ZMod.natCast_eq_zero_iff n 3).mpr hn3
  have hd3' : red3_27 (d:ZMod 27) ≠ 0 := by
    simpa [red3_27] using (mt (ZMod.natCast_eq_zero_iff d 3).mp hd3)
  have hcast : (n:ZMod 27)*((n:ZMod 27)+d)*((n:ZMod 27)+2*d)*
      ((n:ZMod 27)+3*d)=(q:ZMod 27)^3 := by
    simpa [product4] using congrArg (fun t : ℕ => (t:ZMod 27)) hp
  have hN : red9_27 (n:ZMod 27)=0 ↔ 9 ∣ n := by
    simpa [red9_27] using (ZMod.natCast_eq_zero_iff n 9)
  have hT : red9_27 ((n:ZMod 27)+3*(d:ZMod 27))=0 ↔ 9 ∣ n+3*d := by
    have he : red9_27 ((n:ZMod 27)+3*(d:ZMod 27)) = ((n+3*d:ℕ):ZMod 9) := by
      simp only [map_add, map_mul, map_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      simp [red9_27]
    rw [he, ZMod.natCast_eq_zero_iff]
  rcases endpoint_residue27 (n:ZMod 27) (d:ZMod 27) (q:ZMod 27)
      hn3' hd3' hcast with h | h
  · exact Or.inl ⟨hN.mp h.1, mt hT.mpr h.2⟩
  · exact Or.inr ⟨mt hN.mpr h.1, hT.mp h.2⟩

/-- All exponents divisible by 3 inherit the same necessary conditions. -/
theorem necessary_conditions_multiple_three {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hl : 3 ∣ l) (hp : product4 n d=q^l) :
    3 ∣ n ∧ ¬ 2 ∣ d ∧ ¬ 3 ∣ d ∧
      ((9 ∣ n ∧ ¬ 9 ∣ n+3*d) ∨ (¬ 9 ∣ n ∧ 9 ∣ n+3*d)) := by
  obtain ⟨t,rfl⟩ := hl
  have hp3 : product4 n d=(q^t)^3 := by
    simpa only [pow_mul, Nat.mul_comm 3 t] using hp
  exact ⟨three_dvd_start_of_product4_cube hn hd hcop hp3,
    two_not_dvd_step_of_product4_cube hn hd hcop hp3,
    three_not_dvd_step_of_product4_cube hn hd hcop hp3,
    exactly_one_endpoint_divisible_nine hn hd hcop hp3⟩

/-- For `k=4`, any step divisible by 2 or 3 is excluded for all exponents
that are multiples of 3. This is a restricted-step theorem, not the full
Erdős statement. -/
theorem product4_not_multiple_three_of_step_divisible_two_or_three {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hstep : 2 ∣ d ∨ 3 ∣ d) : product4 n d ≠ q^l := by
  intro hp
  have hh := necessary_conditions_multiple_three hn hd hcop hl hp
  rcases hstep with h2 | h3
  · exact hh.2.1 h2
  · exact hh.2.2.1 h3

#print axioms term_cube_of_coprime_six
#print axioms product4_not_cube_if_first_cube
#print axioms product4_not_cube_if_last_cube
#print axioms three_dvd_start_of_product4_cube
#print axioms three_not_dvd_step_of_product4_cube
#print axioms two_not_dvd_step_of_product4_cube
#print axioms exactly_one_endpoint_divisible_nine
#print axioms necessary_conditions_multiple_three
#print axioms product4_not_multiple_three_of_step_divisible_two_or_three

end Erdos672FourCubicPartial
