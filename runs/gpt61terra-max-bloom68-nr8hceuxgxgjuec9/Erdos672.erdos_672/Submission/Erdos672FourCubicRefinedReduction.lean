import Submission.Erdos672FourCubicPythagorean
import Submission.Erdos672FourCubicLocalSharp

/-!
# A local-and-real refinement of the length-four curve reduction

These implications are unconditional.  They do not prove that the final
cubic-ratio condition, or the common-anchor cubic condition, is impossible.
-/

namespace Erdos672FourCubicRefinedReduction

open Erdos672FourCubicPartial Erdos672FourCubicRows
  Erdos672FourCubicQuotient Erdos672FourCubicReduction
  Erdos672FourCubicPythagorean Erdos672FourCubicLocalSharp

/-- The remaining mixed-profile obstruction, with a positive Pythagorean
parameter and a 3-, 7-, 13-, and 19-adic congruence on a numerator/denominator representation. -/
def PositiveMixedCubicRatioPoint : Prop :=
  ∃ (u r : ℚ) (A B : ℕ),
    ¬ 3 ∣ B ∧ u=(A:ℚ)/(B:ℚ) ∧
    (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
    0 < u ∧ 0 < r ∧ r < 1 ∧ 3*u^3*(2*r+1)*(r+2)=2*r

/-- The increasing mixed profile gives the refined ratio obstruction. -/
theorem mixed_profile_gives_refined_point {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (h : CubeProfile n d 9 4 1 6) : PositiveMixedCubicRatioPoint := by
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
  have hc1 : 2*b^3=e^3+3*a^3 := by nlinarith only [h0,h1,h3]
  have hc2 : 9*a^3+c^3=8*b^3 := by nlinarith only [h0,h1,h2]
  obtain ⟨hB,hAB⟩ := mixed_root_quotient_mod_15561 a b c e hb3 hc1 hc2
  have h0q : (n:ℚ)=9*(a:ℚ)^3 := by exact_mod_cast h0
  have h1q : (n:ℚ)+(d:ℚ)=4*(b:ℚ)^3 := by exact_mod_cast h1
  have h2q : (n:ℚ)+2*(d:ℚ)=(c:ℚ)^3 := by exact_mod_cast (by simpa using h2)
  have h3q : (n:ℚ)+3*(d:ℚ)=6*(e:ℚ)^3 := by exact_mod_cast h3
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  obtain ⟨v,hu,hbd,hv⟩ := mixed_profile_maps_to_symmetric_genus_two_explicit
    n d a b c e hnq (by positivity) (ne_of_gt hdq) h0q h1q h2q h3q
  obtain ⟨r,hr,hrlt,heq⟩ :=
    (positive_oval_iff_pythagorean ((a:ℚ)*e/(b*c)) hu).mp ⟨hbd,v,hv⟩
  refine ⟨(a:ℚ)*e/(b*c),r,a*e,b*c,hB,?_,hAB,hu,hr,hrlt,heq⟩
  push_cast
  rfl

/-- Reflection gives the same refined obstruction for the other orientation. -/
theorem reversed_mixed_profile_gives_refined_point {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (h : CubeProfile n d 6 1 4 9) : PositiveMixedCubicRatioPoint := by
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
  have hc1 : 2*c^3=a^3+3*e^3 := by nlinarith only [h0,h2,h3]
  have hc2 : 9*e^3+b^3=8*c^3 := by nlinarith only [h1,h2,h3]
  obtain ⟨hB,hAB⟩ := mixed_root_quotient_mod_15561 e c b a hc3 hc1 hc2
  have h0q : (n:ℚ)=6*(a:ℚ)^3 := by exact_mod_cast h0
  have h1q : (n:ℚ)+(d:ℚ)=(b:ℚ)^3 := by exact_mod_cast (by simpa using h1)
  have h2q : (n:ℚ)+2*(d:ℚ)=4*(c:ℚ)^3 := by exact_mod_cast h2
  have h3q : (n:ℚ)+3*(d:ℚ)=9*(e:ℚ)^3 := by exact_mod_cast h3
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have hpos : 0 < (n:ℚ)+3*d := by positivity
  have hlast : 0 < ((n:ℚ)+3*d)+3*(-(d:ℚ)) := by linarith
  have hdne : -(d:ℚ) ≠ 0 := by linarith
  have hmid1 : (n:ℚ)+3*d+(-(d:ℚ))=4*(c:ℚ)^3 := by nlinarith only [h2q]
  have hmid2 : (n:ℚ)+3*d+2*(-(d:ℚ))=(b:ℚ)^3 := by nlinarith only [h1q]
  have hend : (n:ℚ)+3*d+3*(-(d:ℚ))=6*(a:ℚ)^3 := by nlinarith only [h0q]
  obtain ⟨v,hu,hbd,hv⟩ := mixed_profile_maps_to_symmetric_genus_two_explicit
    ((n:ℚ)+3*d) (-(d:ℚ)) e c b a hpos hlast hdne h3q hmid1 hmid2 hend
  obtain ⟨r,hr,hrlt,heq⟩ :=
    (positive_oval_iff_pythagorean ((e:ℚ)*a/(c*b)) hu).mp ⟨hbd,v,hv⟩
  refine ⟨(e:ℚ)*a/(c*b),r,e*a,c*b,hB,?_,hAB,hu,hr,hrlt,heq⟩
  push_cast
  rfl

/-- Every primitive four-term power witness produces one of two precise
rational obstructions; the mixed one also obeys the four-prime congruence. -/
theorem product4_power_gives_refined_point {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hp : product4 n d=q^l) : CommonCurvePoint ∨ PositiveMixedCubicRatioPoint := by
  rcases four_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h | h | h
  · exact Or.inl (common_profile_gives_curve_point hn h)
  · exact Or.inr (mixed_profile_gives_refined_point hn hd hcop h)
  · exact Or.inr (reversed_mixed_profile_gives_refined_point hn hd hcop h)
  · exact Or.inl (reversed_common_profile_gives_curve_point hn h)

/-- The exact length-four specification has the same unconditional reduction. -/
theorem failure_of_erdos672_four_gives_refined_point (l : ℕ) (hl : 3 ∣ l)
    (hfailure : ¬ Erdos672.Erdos672With 4 l) :
    CommonCurvePoint ∨ PositiveMixedCubicRatioPoint := by
  have hh : ¬ ∀ n > 0, ∀ d > 0, n.gcd d = 1 →
      ∀ q : ℕ, (∏ i ∈ Finset.range 4, (n + i * d)) ≠ q ^ l := by
    intro h
    exact hfailure ((ExploreAP.erdos_formula_iff 4 l).2 h)
  push Not at hh
  obtain ⟨n,hn,d,hd,hcop,q,hprod⟩ := hh
  rw [range_product4] at hprod
  exact product4_power_gives_refined_point hn hd hcop hl hprod

#print axioms mixed_profile_gives_refined_point
#print axioms reversed_mixed_profile_gives_refined_point
#print axioms product4_power_gives_refined_point
#print axioms failure_of_erdos672_four_gives_refined_point

end Erdos672FourCubicRefinedReduction
