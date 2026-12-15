import Submission.Erdos672FourCubicRows
import Submission.Erdos672FourCubicQuotient

/-!
# Reduction of the four-term cubic problem to two explicit curves

These are unconditional necessary conditions for a hypothetical counterexample,
not proofs that the counterexample exists or that either curve has no points.
-/

namespace Erdos672FourCubicReduction

open Erdos672FourCubicPartial Erdos672FourCubicRows Erdos672FourCubicQuotient

/-- The global condition arising from the common-anchor profile. -/
def CommonCurvePoint : Prop :=
  ∃ x y z : ℚ, z ≠ 0 ∧ x^3+y^3=3*z^3

/-- The global condition arising from the mixed profile in either orientation. -/
def PositiveMixedQuotientPoint : Prop :=
  ∃ u v : ℚ, 0 < u ∧ 27*u^3 < 2 ∧ v^2=81*u^6-60*u^3+4

/-- A common-anchor profile forces a nontrivial rational representation of
3 as a sum of two cubes. -/
theorem common_profile_gives_curve_point {n d : ℕ} (hn : 0 < n)
    (h : CubeProfile n d 36 1 2 3) : CommonCurvePoint := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have ha : (a:ℚ) ≠ 0 := by
    have ha' : a ≠ 0 := by intro hh; simp [hh] at h0; omega
    exact_mod_cast ha'
  refine ⟨b, -(e:ℚ), 2*(a:ℚ), mul_ne_zero (by norm_num) ha, ?_⟩
  have h0q : (n:ℚ)=36*(a:ℚ)^3 := by exact_mod_cast h0
  have h1q : (n:ℚ)+(d:ℚ)=(b:ℚ)^3 := by exact_mod_cast (by simpa using h1)
  have h3q : (n:ℚ)+3*(d:ℚ)=3*(e:ℚ)^3 := by exact_mod_cast h3
  nlinarith only [h0q,h1q,h3q]

/-- The reversed common-anchor profile gives the same rational cubic. -/
theorem reversed_common_profile_gives_curve_point {n d : ℕ} (hn : 0 < n)
    (h : CubeProfile n d 3 2 1 36) : CommonCurvePoint := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have he : (e:ℚ) ≠ 0 := by
    have he' : e ≠ 0 := by intro hh; simp [hh] at h3; omega
    exact_mod_cast he'
  refine ⟨c, -(a:ℚ), 2*(e:ℚ), mul_ne_zero (by norm_num) he, ?_⟩
  have h0q : (n:ℚ)=3*(a:ℚ)^3 := by exact_mod_cast h0
  have h2q : (n:ℚ)+2*(d:ℚ)=(c:ℚ)^3 := by exact_mod_cast (by simpa using h2)
  have h3q : (n:ℚ)+3*(d:ℚ)=36*(e:ℚ)^3 := by exact_mod_cast h3
  nlinarith only [h0q,h2q,h3q]

/-- A positive mixed profile supplies the bounded genus-two point. -/
theorem mixed_profile_gives_quotient_point {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (h : CubeProfile n d 9 4 1 6) :
    PositiveMixedQuotientPoint := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have h0q : (n:ℚ)=9*(a:ℚ)^3 := by exact_mod_cast h0
  have h1q : (n:ℚ)+(d:ℚ)=4*(b:ℚ)^3 := by exact_mod_cast h1
  have h2q : (n:ℚ)+2*(d:ℚ)=(c:ℚ)^3 := by exact_mod_cast (by simpa using h2)
  have h3q : (n:ℚ)+3*(d:ℚ)=6*(e:ℚ)^3 := by exact_mod_cast h3
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  exact mixed_profile_maps_to_symmetric_genus_two n d a b c e hnq
    (by positivity) (ne_of_gt hdq) h0q h1q h2q h3q

/-- The same genus-two obstruction handles the reversed mixed profile,
using a decreasing rational progression with positive endpoints. -/
theorem reversed_mixed_profile_gives_quotient_point {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (h : CubeProfile n d 6 1 4 9) :
    PositiveMixedQuotientPoint := by
  obtain ⟨a,b,c,e,h0,h1,h2,h3⟩ := h
  have h0q : (n:ℚ)=6*(a:ℚ)^3 := by exact_mod_cast h0
  have h1q : (n:ℚ)+(d:ℚ)=(b:ℚ)^3 := by exact_mod_cast (by simpa using h1)
  have h2q : (n:ℚ)+2*(d:ℚ)=4*(c:ℚ)^3 := by exact_mod_cast h2
  have h3q : (n:ℚ)+3*(d:ℚ)=9*(e:ℚ)^3 := by exact_mod_cast h3
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  apply mixed_profile_maps_to_symmetric_genus_two
    ((n:ℚ)+3*d) (-(d:ℚ)) e c b a (by positivity) (by linarith) (by linarith)
  · exact h3q
  · nlinarith only [h2q]
  · nlinarith only [h1q]
  · nlinarith only [h0q]

/-- Any hypothetical primitive four-term perfect power of exponent divisible
by three yields a rational point on one of two explicit curves. -/
theorem product4_power_gives_curve_point {n d q l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hl : 3 ∣ l)
    (hp : product4 n d=q^l) : CommonCurvePoint ∨ PositiveMixedQuotientPoint := by
  rcases four_profiles_of_product4_multiple_three hn hd hcop hl hp with h | h | h | h
  · exact Or.inl (common_profile_gives_curve_point hn h)
  · exact Or.inr (mixed_profile_gives_quotient_point hn hd h)
  · exact Or.inr (reversed_mixed_profile_gives_quotient_point hn hd h)
  · exact Or.inl (reversed_common_profile_gives_curve_point hn h)

/-- If the exact specified length-four statement fails for an exponent
multiple of three, one of the two explicit curve conditions holds. -/
theorem failure_of_erdos672_four_gives_curve_point (l : ℕ) (hl : 3 ∣ l)
    (hfailure : ¬ Erdos672.Erdos672With 4 l) :
    CommonCurvePoint ∨ PositiveMixedQuotientPoint := by
  have hh : ¬ ∀ n > 0, ∀ d > 0, n.gcd d = 1 →
      ∀ q : ℕ, (∏ i ∈ Finset.range 4, (n + i * d)) ≠ q ^ l := by
    intro h
    exact hfailure ((ExploreAP.erdos_formula_iff 4 l).2 h)
  push Not at hh
  obtain ⟨n,hn,d,hd,hcop,q,hprod⟩ := hh
  rw [range_product4] at hprod
  exact product4_power_gives_curve_point hn hd hcop hl hprod

#print axioms common_profile_gives_curve_point
#print axioms reversed_common_profile_gives_curve_point
#print axioms mixed_profile_gives_quotient_point
#print axioms reversed_mixed_profile_gives_quotient_point
#print axioms product4_power_gives_curve_point
#print axioms failure_of_erdos672_four_gives_curve_point

end Erdos672FourCubicReduction
