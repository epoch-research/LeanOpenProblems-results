import Submission.Erdos213PowerTriangle

/-!
# Arithmetic of a two-power distance diamond

The Gram determinant of four points with five two-power edges factors in
all possible isosceles-shape cases.  All but one case are impossible from
strict triangle inequalities and nonsquare intervals; the surviving case is
exactly the algebraic incircle equality.
-/
namespace Erdos213PowerDiamondArithmetic
open Erdos213ParityResearch Erdos213CharacteristicGap Erdos213EquilateralArithmetic
  Erdos213PowerTriangle

lemma four_square_minus_one_nonsquare (E w : ℤ) (hE : 1 ≤ E) :
    4*E^2-1 ≠ w^2 := by
  intro hw
  apply no_square_between_consecutive (2*E-1) |w| (by omega) (abs_nonneg _)
  · rw [sq_abs, ←hw]
    nlinarith
  · rw [sq_abs, ←hw]
    nlinarith

lemma square_plus_two_nonsquare (E w : ℤ) (hE : 1 ≤ E) :
    E^2+2 ≠ w^2 := by
  intro hw
  apply no_square_between_consecutive E |w| (by omega) (abs_nonneg _)
  · rw [sq_abs, ←hw]; omega
  · rw [sq_abs, ←hw]; nlinarith

lemma gram_II (a E f : ℤ) :
    reducedGram (a^2) ((a*E)^2) ((a*E)^2) ((a*E)^2) ((a*E)^2) (f^2) =
      a^2*f^2*(a^2*(4*E^2-1)-f^2) := by
  simp only [reducedGram]
  ring

lemma gram_SS (s E f : ℤ) :
    reducedGram ((s*E)^2) (s^2) (s^2) ((s*E)^2) ((s*E)^2) (f^2) =
      s^2*f^2*(s^2*(4*E^2-1)-E^2*f^2) := by
  simp only [reducedGram]
  ring

lemma gram_IS (s E f : ℤ) :
    reducedGram ((s*E)^2) ((s*E^2)^2) (s^2) ((s*E^2)^2) ((s*E)^2) (f^2) =
      -(s*E)^2 * (s^2*(E^4+2*E^2)-f^2) *
        (s^2*(E^2-1)^2-f^2) := by
  simp only [reducedGram]
  ring

lemma gram_LR (s E f : ℤ) :
    reducedGram ((s*E)^2) (s^2) ((s*E)^2) ((s*E)^2) (s^2) (f^2) =
      -s^2 * (s^2*(E^2+2)-f^2) *
        (s^2*(E^2-1)^2-E^2*f^2) := by
  simp only [reducedGram]
  ring

/-- Same long-leg type cannot occur for two distinct fourth points. -/
theorem diamond_II_impossible (a E f : ℤ) (ha : 0 < a) (hE : 1 ≤ E) (hf : 0 < f)
    (hg : reducedGram (a^2) ((a*E)^2) ((a*E)^2) ((a*E)^2) ((a*E)^2) (f^2) = 0) : False := by
  rw [gram_II] at hg
  have hn : a^2*f^2 ≠ 0 := by positivity
  have hroot := (mul_eq_zero.mp hg).resolve_left hn
  have hsq : a^2*(4*E^2-1) = f^2 := by linarith
  obtain ⟨w,hw⟩ := square_after_cancel_square_factor a _ f (by omega) hsq
  exact four_square_minus_one_nonsquare E w hE hw

/-- Same short-leg type also forces an irrational sixth distance. -/
theorem diamond_SS_impossible (s E f : ℤ) (hs : 0 < s) (hE : 1 ≤ E) (hf : 0 < f)
    (hg : reducedGram ((s*E)^2) (s^2) (s^2) ((s*E)^2) ((s*E)^2) (f^2) = 0) : False := by
  rw [gram_SS] at hg
  have hn : s^2*f^2 ≠ 0 := by positivity
  have hroot := (mul_eq_zero.mp hg).resolve_left hn
  have hsq : s^2*(4*E^2-1) = (E*f)^2 := by nlinarith [hroot]
  obtain ⟨w,hw⟩ := square_after_cancel_square_factor s _ (E*f) (by omega) hsq
  exact four_square_minus_one_nonsquare E w hE hw

/-- Mixed long/short types force a collinear triple or an irrational
sixth distance. -/
theorem diamond_IS_impossible (s E f : ℤ) (hs : 0 < s) (hE : 1 ≤ E) (hf : 0 < f)
    (hstrict : s*E^2 < s+f)
    (hg : reducedGram ((s*E)^2) ((s*E^2)^2) (s^2)
      ((s*E^2)^2) ((s*E)^2) (f^2) = 0) : False := by
  rw [gram_IS] at hg
  have hEp : 0 < E := by omega
  have hn : -(s*E)^2 ≠ 0 := neg_ne_zero.mpr
    (pow_ne_zero _ (mul_ne_zero (ne_of_gt hs) (ne_of_gt hEp)))
  have hroots := (mul_eq_zero.mp hg).resolve_left (mul_ne_zero hn (by
    intro hh
    have hsq : (s*E)^2*(E^2+2) = f^2 := by nlinarith [hh]
    obtain ⟨w,hw⟩ := square_after_cancel_square_factor (s*E) _ f (by positivity) hsq
    exact square_plus_two_nonsquare E w hE hw))
  have he2 : 0 ≤ E^2-1 := by nlinarith
  have hnon : 0 ≤ s*(E^2-1) := mul_nonneg (le_of_lt hs) he2
  have hlt : s*(E^2-1) < f := by nlinarith [hstrict]
  have hsquares : (s*(E^2-1))^2 < f^2 := (sq_lt_sq₀ hnon (le_of_lt hf)).mpr hlt
  have heq : (s*(E^2-1))^2 = f^2 := by nlinarith [hroots]
  omega

/-- Opposite short-leg types imply the exact cyclicity equation. -/
theorem diamond_LR_cyclic_equation (s E f : ℤ) (hs : 0 < s) (hE : 1 ≤ E)
    (hg : reducedGram ((s*E)^2) (s^2) ((s*E)^2) ((s*E)^2) (s^2) (f^2) = 0) :
    (s*E)^2*f^2 = ((s*E)^2-s^2)^2 := by
  rw [gram_LR] at hg
  have hn : -s^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (ne_of_gt hs))
  have hroots := (mul_eq_zero.mp hg).resolve_left (mul_ne_zero hn (by
    intro hh
    have hsq : s^2*(E^2+2) = f^2 := by linarith
    obtain ⟨w,hw⟩ := square_after_cancel_square_factor s _ f (by omega) hsq
    exact square_plus_two_nonsquare E w hE hw))
  have hid : (s*E)^2*f^2 - ((s*E)^2-s^2)^2 =
      -s^2*(s^2*(E^2-1)^2-E^2*f^2) := by ring
  rw [hroots] at hid
  nlinarith

/-- Ptolemy's symmetric cyclicity polynomial in the six distances. -/
def cyclicPoly (a b c d e f : ℤ) : ℤ :=
  4*(a^2*f^2)*(b^2*e^2) - (a^2*f^2+b^2*e^2-c^2*d^2)^2

lemma gram_swap_AB (a b c d e f : ℤ) :
    reducedGram a b c d e f = reducedGram a d e b c f := by
  simp only [reducedGram]; ring

lemma gram_swap_CD (a b c d e f : ℤ) :
    reducedGram a b c d e f = reducedGram a c b e d f := by
  simp only [reducedGram]; ring

/-- With two isosceles shapes of the same exponent gap and at least one
short-leg type, all integer noncollinear completions satisfy Ptolemy's
cyclicity polynomial. -/
theorem normal_form_diamond_cyclic (s E b c d e f : ℤ)
    (hs : 0 < s) (hE : 1 ≤ E) (hf : 0 < f)
    (hC : (b=s*E^2 ∧ d=s*E^2) ∨ (b=s ∧ d=s*E) ∨ (b=s*E ∧ d=s))
    (hD : (c=s*E^2 ∧ e=s*E^2) ∨ (c=s ∧ e=s*E) ∨ (c=s*E ∧ e=s))
    (hstrictBC : b < c+f) (hstrictCB : c < b+f)
    (hstrictDE : d < e+f) (hstrictED : e < d+f)
    (hg : reducedGram ((s*E)^2) (b^2) (c^2) (d^2) (e^2) (f^2) = 0) :
    cyclicPoly (s*E) b c d e f = 0 := by
  rcases hC with hC | hC | hC <;> rcases hD with hD | hD | hD <;>
    obtain ⟨hb,hd⟩ := hC <;> obtain ⟨hc,he⟩ := hD <;>
    subst b <;> subst d <;> subst c <;> subst e
  · exfalso
    apply diamond_II_impossible (s*E) E f (by positivity) (by omega) hf
    convert hg using 1 <;> simp only [mul_pow] <;> ring
  · exact False.elim (diamond_IS_impossible s E f hs hE hf hstrictBC hg)
  · exfalso
    apply diamond_IS_impossible s E f hs hE hf hstrictDE
    rw [gram_swap_AB] at hg
    exact hg
  · exfalso
    apply diamond_IS_impossible s E f hs hE hf hstrictCB
    rw [gram_swap_CD] at hg
    exact hg
  · exact False.elim (diamond_SS_impossible s E f hs (by omega) hf hg)
  · have hh := diamond_LR_cyclic_equation s E f hs hE hg
    simp only [cyclicPoly]
    rw [hh]
    ring
  · exfalso
    apply diamond_IS_impossible s E f hs hE hf hstrictED
    rw [gram_swap_CD,gram_swap_AB] at hg
    exact hg
  · rw [gram_swap_AB] at hg
    have hh := diamond_LR_cyclic_equation s E f hs hE hg
    simp only [cyclicPoly]
    rw [hh]
    ring
  · exfalso
    apply diamond_SS_impossible s E f hs (by omega) hf
    rw [gram_swap_AB] at hg
    exact hg

/-- Equal-gap two-power triangles on a common base force the Ptolemy
cyclicity polynomial.  Multiplying all distances by `2^j` gives an integral
normal form even when the common base is the shorter side. -/
theorem relative_gap_diamond_cyclic (a b c d e f : ℤ) (j : ℕ)
    (ha : 0 < a) (hf : 0 < f)
    (hC0 : (b=a*(2 : ℤ)^j ∧ d=a*(2 : ℤ)^j) ∨
      (a=b*(2 : ℤ)^j ∧ d=a) ∨ (a=d*(2 : ℤ)^j ∧ b=a))
    (hD0 : (c=a*(2 : ℤ)^j ∧ e=a*(2 : ℤ)^j) ∨
      (a=c*(2 : ℤ)^j ∧ e=a) ∨ (a=e*(2 : ℤ)^j ∧ c=a))
    (hstrictBC : b < c+f) (hstrictCB : c < b+f)
    (hstrictDE : d < e+f) (hstrictED : e < d+f)
    (hg : reducedGram (a^2) (b^2) (c^2) (d^2) (e^2) (f^2) = 0) :
    cyclicPoly a b c d e f = 0 := by
  let E : ℤ := (2 : ℤ)^j
  have hE : 1 ≤ E := by dsimp [E]; exact one_le_pow₀ (by norm_num)
  have hEp : 0 < E := by omega
  change (b=a*E ∧ d=a*E) ∨ (a=b*E ∧ d=a) ∨ (a=d*E ∧ b=a) at hC0
  have hC' : (b*E=a*E^2 ∧ d*E=a*E^2) ∨
      (b*E=a ∧ d*E=a*E) ∨ (b*E=a*E ∧ d*E=a) := by
    rcases hC0 with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left; constructor <;> first | rw [h1]; ring | rw [h2]; ring
    · right; left; exact ⟨h1.symm, by rw [h2]⟩
    · right; right; exact ⟨by rw [h2], h1.symm⟩
  change (c=a*E ∧ e=a*E) ∨ (a=c*E ∧ e=a) ∨ (a=e*E ∧ c=a) at hD0
  have hD' : (c*E=a*E^2 ∧ e*E=a*E^2) ∨
      (c*E=a ∧ e*E=a*E) ∨ (c*E=a*E ∧ e*E=a) := by
    rcases hD0 with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left; constructor <;> first | rw [h1]; ring | rw [h2]; ring
    · right; left; exact ⟨h1.symm, by rw [h2]⟩
    · right; right; exact ⟨by rw [h2], h1.symm⟩
  have hg' : reducedGram ((a*E)^2) ((b*E)^2) ((c*E)^2)
      ((d*E)^2) ((e*E)^2) ((f*E)^2) = 0 := by
    have hid : reducedGram ((a*E)^2) ((b*E)^2) ((c*E)^2)
        ((d*E)^2) ((e*E)^2) ((f*E)^2) =
        E^6 * reducedGram (a^2) (b^2) (c^2) (d^2) (e^2) (f^2) := by
      simp only [reducedGram]; ring
    rw [hid,hg,mul_zero]
  have hBC : b*E < c*E+f*E := by
    have hh := mul_lt_mul_of_pos_right hstrictBC hEp
    nlinarith
  have hCB : c*E < b*E+f*E := by
    have hh := mul_lt_mul_of_pos_right hstrictCB hEp
    nlinarith
  have hDE : d*E < e*E+f*E := by
    have hh := mul_lt_mul_of_pos_right hstrictDE hEp
    nlinarith
  have hED : e*E < d*E+f*E := by
    have hh := mul_lt_mul_of_pos_right hstrictED hEp
    nlinarith
  have hp := normal_form_diamond_cyclic a E (b*E) (c*E) (d*E) (e*E) (f*E)
    ha hE (mul_pos hf hEp) hC' hD' hBC hCB hDE hED hg'
  have hid : cyclicPoly (a*E) (b*E) (c*E) (d*E) (e*E) (f*E) =
      E^8*cyclicPoly a b c d e f := by simp only [cyclicPoly]; ring
  rw [hid] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (ne_of_gt hEp))

/-- The same statement for explicit two-power triangle certificates. -/
theorem equal_gap_diamond_cyclic (a b c d e f : ℤ) (m n j : ℕ)
    (ha : 0 < a) (hf : 0 < f)
    (hC : TwoPowerShape a b d m j) (hD : TwoPowerShape a c e n j)
    (hstrictBC : b < c+f) (hstrictCB : c < b+f)
    (hstrictDE : d < e+f) (hstrictED : e < d+f)
    (hg : reducedGram (a^2) (b^2) (c^2) (d^2) (e^2) (f^2) = 0) :
    cyclicPoly a b c d e f = 0 :=
  relative_gap_diamond_cyclic a b c d e f j ha hf hC.base_cases hD.base_cases
    hstrictBC hstrictCB hstrictDE hstrictED hg

#print axioms relative_gap_diamond_cyclic
#print axioms equal_gap_diamond_cyclic
#print axioms normal_form_diamond_cyclic
#print axioms diamond_II_impossible
#print axioms diamond_SS_impossible
#print axioms diamond_IS_impossible
#print axioms diamond_LR_cyclic_equation
end Erdos213PowerDiamondArithmetic
