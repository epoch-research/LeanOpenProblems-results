import Submission.Erdos213NoKite

/-!
# Three equidistant points force characteristic one

The center is itself a member of the integral-distance set.  The polynomial
identity is the circumradius formula, expressed using the planar Gram
relation; it does not assume a rational coordinate system.
-/
namespace Erdos213CircleCharacteristic
open EuclideanGeometry Erdos213ParityResearch Erdos213CharacteristicGap
  Erdos213GaussianSplit Erdos213NoKite
open scoped EuclideanGeometry

lemma equal_radius_gram_factor (R X Y Z : ℤ) :
    reducedGram (R^2) (R^2) (R^2) (X^2) (Y^2) (Z^2) =
      R^2 * heronSq (X^2) (Y^2) (Z^2) - (X*Y*Z)^2 := by
  simp only [reducedGram, heronSq]
  ring

/-- Three noncollinear members on an integral-radius circle whose center is
also in the set force the common triangle characteristic to be one. -/
theorem three_equal_radii_characteristic_one {S : Set ℝ²}
    (h : DistanceIntegral S) (htri : NonTrilinear S)
    {o a b c : ℝ²} (ho : o ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hoa : o ≠ a) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hob : dist o b = dist o a) (hoc : dist o c = dist o a) :
    CharacteristicOne S := by
  let R := intDist o a
  have hR : R ≠ 0 := by
    intro he
    have hr : (R : ℝ) = dist o a := intDist_cast h ho ha
    rw [he] at hr
    simp only [Int.cast_zero] at hr
    exact (ne_of_gt (dist_pos.mpr hoa)) hr.symm
  have hR1 : intDist o b = R := by
    apply Int.cast_injective (α := ℝ)
    dsimp [R]
    rw [intDist_cast h ho hb, intDist_cast h ho ha]
    exact hob
  have hR2 : intDist o c = R := by
    apply Int.cast_injective (α := ℝ)
    dsimp [R]
    rw [intDist_cast h ho hc, intDist_cast h ho ha]
    exact hoc
  have hg := intDist_reducedGram h ho ha hb hc
  change reducedGram (R^2) (intDist o b^2) (intDist o c^2)
    (intDist a b^2) (intDist a c^2) (intDist b c^2) = 0 at hg
  rw [hR1, hR2, equal_radius_gram_factor] at hg
  have hs : R^2 * heronSq (intDist a b^2) (intDist a c^2) (intDist b c^2) =
      (intDist a b * intDist a c * intDist b c)^2 := by linarith
  obtain ⟨w,hw⟩ := square_after_cancel_square_factor R _ _ hR hs
  have hposR := noncollinear_heron_positive a b c hab hac hbc
    (htri ha hb hc hab hbc hac)
  have hpos : (0 : ℤ) < heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) := by
    have hcast : (0 : ℝ) < (heronSq (intDist a b ^ 2) (intDist a c ^ 2)
        (intDist b c ^ 2) : ℤ) := by
      simp only [heronSq, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, intDist_cast h ha hb, intDist_cast h ha hc,
        intDist_cast h hb hc]
      exact hposR
    exact_mod_cast hcast
  have hwne : w ≠ 0 := by intro he; rw [he] at hw; norm_num at hw; omega
  exact ⟨a,ha,b,hb,c,hc,w,hwne,hw⟩

#print axioms equal_radius_gram_factor
#print axioms three_equal_radii_characteristic_one
end Erdos213CircleCharacteristic
