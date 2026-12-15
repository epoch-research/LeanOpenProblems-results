import Submission.Erdos672TwoCenterCurve

/-!
# Reducing the grouped four-square obstruction to an elliptic point list

This module formalizes the conic parameterization and the exceptional cases
of the quartic-to-elliptic map. The exact rational-point list for the elliptic
curve is an explicit hypothesis; it is not introduced as an axiom. In
particular, this is not an unconditional Lean proof of Erdős 672.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos672TwoCenterElliptic
open Erdos672TwoCenterCurve

/-- A sufficient elliptic input: every rational affine point on the curve has
one of these five x-coordinates. This is a hypothesis, not a Lean axiom. -/
def EllipticXClassification : Prop := ∀ x y : ℚ,
  y^2 = x*(x+49)*(x+81) →
  x = 0 ∨ x = -49 ∨ x = -81 ∨ x = 63 ∨ x = -63

/-- The coordinate formulas also give inverse relations with denominators
cleared. These remain meaningful when the naive inverse degenerates. -/
lemma quarticX_relation (r z : ℚ) (hr : r ≠ 0) :
    r^2*(4*quarticX r z-126) = 18*(z+9)-576*r := by
  dsimp [quarticX]
  field_simp
  ring

lemma quarticY_relation (r z : ℚ) (hr : r ≠ 0) :
    288*quarticY r z =
      2*((4*quarticX r z-126)^2-15876)*r +
      1152*(4*quarticX r z-126)+145152 := by
  dsimp [quarticY, quarticX]
  field_simp
  ring

/-- Once the five x-coordinates are known, the quartic has no other
nonzero parameters. The singular inverse cases x=0 and x=63 are handled
separately, without assuming birationality. -/
theorem quartic_parameter_of_ellipticX (H : EllipticXClassification)
    (r z : ℚ) (hr : r ≠ 0) (hz : z^2=sevenNineQuartic r) :
    r = 1 ∨ r = 9/7 := by
  have he := quartic_to_elliptic r z hr hz
  have hx := quarticX_relation r z hr
  have hy := quarticY_relation r z hr
  rcases H (quarticX r z) (quarticY r z) he with h0 | h49 | h81 | h63 | hm63
  · rw [h0] at hx
    have hz0 : z = -7*r^2+32*r-9 := by nlinarith [hx]
    rw [hz0] at hz
    dsimp [sevenNineQuartic] at hz
    have hr0 : r^2 = 0 := by nlinarith [hz]
    exact False.elim ((pow_ne_zero 2 hr) hr0)
  · rw [h49] at he hy
    have hy0 : quarticY r z = 0 := by nlinarith [he, sq_nonneg (quarticY r z)]
    rw [hy0] at hy
    right
    nlinarith [hy]
  · rw [h81] at he hy
    have hy0 : quarticY r z = 0 := by nlinarith [he, sq_nonneg (quarticY r z)]
    rw [hy0] at hy
    left
    nlinarith [hy]
  · rw [h63] at hx
    have hz0 : z = 7*r^2+32*r-9 := by nlinarith [hx]
    rw [hz0] at hz
    dsimp [sevenNineQuartic] at hz
    have hr0 : r^3 = 0 := by nlinarith [hz]
    exact False.elim ((pow_ne_zero 3 hr) hr0)
  · rw [hm63] at he hy
    have hyfact : (quarticY r z-126)*(quarticY r z+126)=0 := by nlinarith [he]
    rcases mul_eq_zero.mp hyfact with hyp | hym
    · right
      nlinarith [hy,hyp]
    · left
      nlinarith [hy,hym]

/-- Every nonconstant normalized square configuration yields the quartic,
with the parameter tied to the first square by an explicit identity. -/
theorem normalized_configuration_to_quartic (b c e : ℚ)
    (hbc : 9*b^2-7*c^2=2) (hbe : 16*b^2-7*e^2=9)
    (hb : b^2 ≠ 1) :
    ∃ r z : ℚ, r ≠ 0 ∧ z^2=sevenNineQuartic r ∧
      (7*r^2-9)*b = 7*r^2-14*r+9 := by
  have hb1 : b-1 ≠ 0 := by intro h; apply hb; nlinarith [h]
  have hc1 : c-1 ≠ 0 := by intro h; apply hb; nlinarith [hbc,h]
  let r : ℚ := (c-1)/(b-1)
  have hr : r ≠ 0 := div_ne_zero hc1 hb1
  have hline : c = 1+r*(b-1) := by
    dsimp [r]
    field_simp
    ring
  have hfac : (b-1)*((7*r^2-9)*b-(7*r^2-14*r+9))=0 := by
    have hid : (b-1)*((7*r^2-9)*b-(7*r^2-14*r+9)) =
        -(9*b^2-7*(1+r*(b-1))^2-2) := by ring
    rw [hid, ← hline, hbc]
    ring
  have hdb : (7*r^2-9)*b = 7*r^2-14*r+9 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hb1)
  let z : ℚ := (7*r^2-9)*e
  have hid : 7*(z^2-sevenNineQuartic r) =
      (7*r^2-9)^2*(7*e^2-16*b^2+9) +
      16*(((7*r^2-9)*b)^2-(7*r^2-14*r+9)^2) := by
    dsimp [z, sevenNineQuartic]
    ring
  have he0 : 7*e^2-16*b^2+9=0 := by linarith
  rw [he0, hdb] at hid
  have hz : z^2 = sevenNineQuartic r := by nlinarith [hid]
  exact ⟨r,z,hr,hz,hdb⟩

theorem noSevenNineSquares_of_ellipticX (H : EllipticXClassification) :
    NoSevenNineSquares := by
  intro a b c e h1 h2
  by_contra hb
  have ha : a ≠ 0 := by
    intro ha0
    have hc : c ≠ 0 := by
      intro hc0
      apply hb
      rw [ha0, hc0] at h1
      rw [ha0]
      nlinarith [h1]
    have hq : (3*b/c)^2 = (7:ℚ) := by
      field_simp [hc]
      rw [ha0] at h1
      nlinarith [h1]
    have hns : ¬ IsSquare (7:ℚ) := by
      rw [Rat.isSquare_ofNat_iff]
      exact (by norm_num)
    apply hns
    refine ⟨3*b/c, ?_⟩
    nlinarith [hq]
  have hbc : 9*(b/a)^2-7*(c/a)^2=2 := by
    field_simp [ha]
    nlinarith [h1]
  have hbe : 16*(b/a)^2-7*(e/a)^2=9 := by
    field_simp [ha]
    nlinarith [h2]
  have hbn : (b/a)^2 ≠ 1 := by
    intro h
    field_simp [ha] at h
    apply hb
    nlinarith [h]
  obtain ⟨r,z,hr,hz,hdb⟩ := normalized_configuration_to_quartic (b/a) (c/a) (e/a)
    hbc hbe hbn
  rcases quartic_parameter_of_ellipticX H r z hr hz with hr1 | hr2
  · rw [hr1] at hdb
    apply hbn
    nlinarith [hdb]
  · rw [hr2] at hdb
    apply hbn
    norm_num at hdb
    nlinarith [hdb]

#print axioms quarticX_relation
#print axioms quarticY_relation
#print axioms quartic_parameter_of_ellipticX
#print axioms normalized_configuration_to_quartic
#print axioms noSevenNineSquares_of_ellipticX
end Erdos672TwoCenterElliptic
