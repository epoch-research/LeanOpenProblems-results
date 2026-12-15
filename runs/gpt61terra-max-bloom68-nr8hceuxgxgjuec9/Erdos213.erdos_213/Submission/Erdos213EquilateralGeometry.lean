import Submission.Erdos213EquilateralTwoAdic

/-! Geometric and arithmetic lemmas for integral-distance sets containing
an equilateral triangle. -/
namespace Erdos213EquilateralGeometry
open EuclideanGeometry Erdos213ParityResearch Erdos213CharacteristicGap
  Erdos213InertPrime Erdos213EquilateralTwoAdic
open scoped EuclideanGeometry

lemma square_eq_three_square_impossible (x y : ℤ) (hy : y ≠ 0) (h : x^2 = 3*y^2) : False := by
  have hno : ¬ IsSquare (3 : ℚ) := by
    intro hs
    have hs' : IsSquare (3 : ℕ) := (Rat.isSquare_natCast_iff).mp (by simpa using hs)
    exact Nat.prime_three.not_isSquare hs'
  apply hno
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(x : ℚ)/(y : ℚ), ?_⟩
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h'
  field_simp [hy']
  nlinarith only [h']

/-- If an integral-distance point has equal distances to two vertices of an
integral equilateral triangle, it is the third vertex. -/
theorem equilateral_equal_distances_force_vertex {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c p : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hp : p ∈ S)
    (hab : a ≠ b) (heq1 : dist a b = dist a c) (heq2 : dist a b = dist b c)
    (heq : dist a p = dist b p) : p = c := by
  by_contra hpc
  let A := intDist a b
  let B := intDist a p
  let D := intDist c p
  have hA : A ≠ 0 := by
    intro hh
    have hh' : (A : ℝ) ≠ 0 := by
      dsimp [A]
      rw [intDist_cast h ha hb]
      exact ne_of_gt (dist_pos.mpr hab)
    exact hh' (by simp [hh])
  have hD : D ≠ 0 := by
    intro hh
    have hh' : (D : ℝ) ≠ 0 := by
      dsimp [D]
      rw [intDist_cast h hc hp]
      exact ne_of_gt (dist_pos.mpr (Ne.symm hpc))
    exact hh' (by simp [hh])
  have hac : intDist a c = A := by
    apply Int.cast_injective (α := ℝ)
    dsimp [A]
    rw [intDist_cast h ha hc, intDist_cast h ha hb]
    exact heq1.symm
  have hbc : intDist b c = A := by
    apply Int.cast_injective (α := ℝ)
    dsimp [A]
    rw [intDist_cast h hb hc, intDist_cast h ha hb]
    exact heq2.symm
  have hbp : intDist b p = B := by
    apply Int.cast_injective (α := ℝ)
    dsimp [B]
    rw [intDist_cast h hb hp, intDist_cast h ha hp]
    exact heq.symm
  have hgram := intDist_reducedGram h ha hb hc hp
  change reducedGram (A^2) (intDist a c^2) (B^2)
    (intDist b c^2) (intDist b p^2) (D^2) = 0 at hgram
  rw [hac,hbc,hbp] at hgram
  have hid : reducedGram (A^2) (A^2) (B^2) (A^2) (B^2) (D^2) =
      -A^2*((B^2-A^2-D^2)^2-3*(A*D)^2) := by
    simp only [reducedGram]
    ring
  rw [hid] at hgram
  have hsq : (B^2-A^2-D^2)^2 = 3*(A*D)^2 := by
    have hnon : -A^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hA)
    have hz := (mul_eq_zero.mp hgram).resolve_left hnon
    linarith only [hz]
  exact square_eq_three_square_impossible _ _ (mul_ne_zero hA hD) hsq

/-- Any triangle in an integral-distance set containing a nondegenerate
equilateral triangle has Heron discriminant in square class three. -/
theorem equilateral_common_characteristic_three {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c x y z : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hab : a ≠ b) (heq1 : dist a b = dist a c) (heq2 : dist a b = dist b c) :
    ∃ w : ℤ, 3*heronSq (intDist x y ^ 2) (intDist x z ^ 2) (intDist y z ^ 2) = w^2 := by
  let A := intDist a b
  have hA : A ≠ 0 := by
    intro hh
    have hh' : (A : ℝ) ≠ 0 := by
      dsimp [A]
      rw [intDist_cast h ha hb]
      exact ne_of_gt (dist_pos.mpr hab)
    exact hh' (by simp [hh])
  have hac : intDist a c = A := by
    apply Int.cast_injective (α := ℝ)
    dsimp [A]
    rw [intDist_cast h ha hc, intDist_cast h ha hb]
    exact heq1.symm
  have hbc : intDist b c = A := by
    apply Int.cast_injective (α := ℝ)
    dsimp [A]
    rw [intDist_cast h hb hc, intDist_cast h ha hb]
    exact heq2.symm
  have hchar : heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = 3*(A^2)^2 := by
    change heronSq (A^2) (intDist a c ^ 2) (intDist b c ^ 2) = 3*(A^2)^2
    rw [hac,hbc]
    simp only [heronSq]
    ring
  obtain ⟨w,hw⟩ := characteristic_normalized_product_square h ha hb hc hx hy hz
    3 (A^2) 1 (intDist x y) (intDist x z) (intDist y z)
    (pow_ne_zero 2 hA) (by norm_num) hchar (by simp) (by simp) (by simp)
  exact ⟨w,hw⟩

#print axioms square_eq_three_square_impossible
#print axioms equilateral_equal_distances_force_vertex
#print axioms equilateral_common_characteristic_three
end Erdos213EquilateralGeometry
