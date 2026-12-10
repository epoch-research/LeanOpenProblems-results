import FormalConjecturesUtil

/-!
# A seven-point integral planar set in general position

This file verifies an explicit integer-coordinate witness from arXiv:1312.2318.
The points are
`(0,0)`, `(374400,-2230800)`, `(1081600,-1488240)`,
`(-453024,-1630200)`, `(426725,-1630200)`, `(569088,-1291680)`,
and `(-439040,-1308720)`.

`Erdos213.FiniteWitness.exists_seven` has the existential body of the seven-point
case of Erdős problem 213: a finite set of cardinality seven, no collinear triple,
no cospherical four-element subset, and integer pairwise Euclidean distances.
It does not assert the all-cardinalities conjecture, and does not import `Spec.lean`.

The coordinate lemmas turn nonzero integer determinants into geometric certificates.
The finite arithmetic checks use kernel-reduced `decide`: they cover all 21 unordered
pairs, all 35 three-element subsets, and all 35 four-element subsets (indeed, every
ordering of each). The norm/distance identities are for Euclidean `ℝ²`, not the
sup-norm metric on a function space.
-/

open EuclideanGeometry

namespace Erdos213.FiniteWitness

section Coordinates
variable {R : Type*} [CommRing R]

/-- Squared coordinate norm. -/
def normSq (a : Fin 2 → R) : R := a 0 ^ 2 + a 1 ^ 2

/-- The orientation determinant of three plane points. -/
def orientation (a b c : Fin 2 → R) : R :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- The determinant of the three lifted difference vectors
`(x - a.x, y - a.y, x² + y² - a.x² - a.y²)`. -/
def circleDet (a b c d : Fin 2 → R) : R :=
  (b 0 - a 0) * ((c 1 - a 1) * (normSq d - normSq a) -
    (normSq c - normSq a) * (d 1 - a 1)) -
  (b 1 - a 1) * ((c 0 - a 0) * (normSq d - normSq a) -
    (normSq c - normSq a) * (d 0 - a 0)) +
  (normSq b - normSq a) * ((c 0 - a 0) * (d 1 - a 1) -
    (c 1 - a 1) * (d 0 - a 0))

/-- The orientation polynomial is a two-by-two determinant. -/
lemma orientation_eq_det (a b c : Fin 2 → R) :
    orientation a b c = Matrix.det !![b 0 - a 0, b 1 - a 1; c 0 - a 0, c 1 - a 1] := by
  simp [orientation, Matrix.det_fin_two]

/-- The circle polynomial is a three-by-three determinant of lifted differences. -/
lemma circleDet_eq_det (a b c d : Fin 2 → R) :
    circleDet a b c d = Matrix.det
      !![b 0 - a 0, b 1 - a 1, normSq b - normSq a;
         c 0 - a 0, c 1 - a 1, normSq c - normSq a;
         d 0 - a 0, d 1 - a 1, normSq d - normSq a] := by
  simp [circleDet, Matrix.det_fin_three]
  ring

end Coordinates

/-- The Euclidean norm square is the sum of coordinate squares. -/
lemma norm_sq_coordinates (p : ℝ²) : ‖p‖ ^ 2 = normSq p := by
  simp [EuclideanSpace.real_norm_sq_eq, normSq, Fin.sum_univ_two]

/-- The Euclidean distance square is the sum of the squared coordinate differences. -/
lemma dist_sq_coordinates (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Collinear triples have zero orientation determinant. -/
lemma orientation_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : orientation a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hs, ht]
  simp only [orientation, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A nonzero orientation certificate rules out collinearity. -/
lemma not_collinear_of_orientation_ne_zero {a b c : ℝ²}
    (h : orientation a b c ≠ 0) : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
  fun hc => h (orientation_eq_zero_of_collinear hc)

/-- Subtracting two equal-radius equations gives a linear equation in the center. -/
lemma normSq_sub_eq_of_dist_eq {a b o : ℝ²} (h : dist b o = dist a o) :
    normSq b - normSq a =
      2 * o 0 * (b 0 - a 0) + 2 * o 1 * (b 1 - a 1) := by
  have hs := congrArg (fun x : ℝ => x ^ 2) h
  rw [dist_sq_coordinates, dist_sq_coordinates] at hs
  dsimp [normSq]
  nlinarith only [hs]

/-- Four cospherical points have zero circle determinant. -/
lemma circleDet_eq_zero_of_cospherical {a b c d : ℝ²}
    (h : Cospherical ({a, b, c, d} : Set ℝ²)) : circleDet a b c d = 0 := by
  obtain ⟨o, r, hr⟩ := h
  have ha := hr a (by simp)
  have hb := normSq_sub_eq_of_dist_eq ((hr b (by simp)).trans ha.symm)
  have hc := normSq_sub_eq_of_dist_eq ((hr c (by simp)).trans ha.symm)
  have hd := normSq_sub_eq_of_dist_eq ((hr d (by simp)).trans ha.symm)
  unfold circleDet
  rw [hb, hc, hd]
  ring

/-- A nonzero circle determinant rules out a common center and radius. -/
lemma not_cospherical_of_circleDet_ne_zero {a b c d : ℝ²}
    (h : circleDet a b c d ≠ 0) : ¬ Cospherical ({a, b, c, d} : Set ℝ²) :=
  fun hc => h (circleDet_eq_zero_of_cospherical hc)

/-- Regard an integer-coordinate pair as a point of Euclidean `ℝ²`. -/
def ofIntCoordinates (a : Fin 2 → ℤ) : ℝ² :=
  WithLp.toLp 2 (fun i => (a i : ℝ))

@[simp] lemma ofIntCoordinates_apply (a : Fin 2 → ℤ) (i : Fin 2) :
    ofIntCoordinates a i = (a i : ℝ) := rfl

@[simp] lemma orientation_ofIntCoordinates (a b c : Fin 2 → ℤ) :
    orientation (ofIntCoordinates a) (ofIntCoordinates b) (ofIntCoordinates c) =
      ((orientation a b c : ℤ) : ℝ) := by
  simp [orientation]

@[simp] lemma circleDet_ofIntCoordinates (a b c d : Fin 2 → ℤ) :
    circleDet (ofIntCoordinates a) (ofIntCoordinates b) (ofIntCoordinates c)
      (ofIntCoordinates d) = ((circleDet a b c d : ℤ) : ℝ) := by
  simp [circleDet, normSq]

/-- An integer orientation certificate gives a genuinely noncollinear real triple. -/
lemma not_collinear_of_int_orientation {a b c : Fin 2 → ℤ}
    (h : orientation a b c ≠ 0) :
    ¬ Collinear ℝ ({ofIntCoordinates a, ofIntCoordinates b, ofIntCoordinates c} : Set ℝ²) := by
  apply not_collinear_of_orientation_ne_zero
  rw [orientation_ofIntCoordinates]
  exact_mod_cast h

/-- An integer circle determinant certifies that four real points are not cospherical. -/
lemma not_cospherical_of_int_circleDet {a b c d : Fin 2 → ℤ}
    (h : circleDet a b c d ≠ 0) :
    ¬ Cospherical ({ofIntCoordinates a, ofIntCoordinates b, ofIntCoordinates c,
      ofIntCoordinates d} : Set ℝ²) := by
  apply not_cospherical_of_circleDet_ne_zero
  rw [circleDet_ofIntCoordinates]
  exact_mod_cast h

/-- A nonnegative integer square-distance certificate determines the Euclidean distance. -/
lemma dist_of_integer_certificate (a b : Fin 2 → ℤ) (d : ℕ)
    (h : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = (d : ℤ) ^ 2) :
    dist (ofIntCoordinates a) (ofIntCoordinates b) = (d : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg d)).mp
  rw [dist_sq_coordinates]
  simp only [ofIntCoordinates_apply]
  exact_mod_cast h

/-- Integer coordinates of the published seven-point configuration. -/
def coordinates : Fin 7 → Fin 2 → ℤ :=
  ![![0, 0], ![374400, -2230800], ![1081600, -1488240],
    ![-453024, -1630200], ![426725, -1630200],
    ![569088, -1291680], ![-439040, -1308720]]

/-- The complete (symmetric) integer distance table. -/
def distanceTable : Fin 7 → Fin 7 → ℕ :=
  ![![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
    ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
    ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
    ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
    ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
    ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
    ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

set_option maxRecDepth 10000 in
/-- Distinct indices already have distinct first coordinates. -/
lemma x_coordinates_injective : Function.Injective (fun i => coordinates i 0) := by
  decide

set_option maxRecDepth 10000 in
/-- Exact integer square-distance checks, including the diagonal. -/
lemma distance_certificate : ∀ i j : Fin 7,
    (coordinates i 0 - coordinates j 0) ^ 2 +
      (coordinates i 1 - coordinates j 1) ^ 2 = (distanceTable i j : ℤ) ^ 2 := by
  decide

set_option maxRecDepth 10000 in
/-- Every ordered triple of distinct indices has nonzero integer orientation. -/
lemma orientation_certificate : ∀ i j k : Fin 7,
    i ≠ j → j ≠ k → i ≠ k →
      orientation (coordinates i) (coordinates j) (coordinates k) ≠ 0 := by
  decide

set_option maxRecDepth 10000 in
/-- Every ordered quadruple of distinct indices has nonzero integer circle determinant. -/
lemma circleDet_certificate : ∀ i j k l : Fin 7,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (coordinates i) (coordinates j) (coordinates k) (coordinates l) ≠ 0 := by
  decide

/-- The seven points, in the order in which their coordinates are listed above. -/
def point (i : Fin 7) : ℝ² := ofIntCoordinates (coordinates i)

/-- The explicit seven-point set. -/
def sevenPointSet : Set ℝ² := Set.range point

/-- The real Euclidean points are distinct. -/
lemma point_injective : Function.Injective point := by
  intro i j h
  apply x_coordinates_injective
  have hx : (coordinates i 0 : ℝ) = (coordinates j 0 : ℝ) :=
    congrArg (fun p : ℝ² => p 0) h
  exact_mod_cast hx

/-- The witness set is finite. -/
lemma sevenPointSet_finite : sevenPointSet.Finite := Set.finite_range point

/-- The witness has exactly seven points, counted using injectivity. -/
lemma sevenPointSet_ncard : sevenPointSet.ncard = 7 := by
  simpa [sevenPointSet] using Set.ncard_range_of_injective point_injective

/-- The entries in `distanceTable` are the actual Euclidean distances. -/
lemma point_dist (i j : Fin 7) : dist (point i) (point j) = (distanceTable i j : ℝ) :=
  dist_of_integer_certificate _ _ _ (distance_certificate i j)

/-- No three distinct points of the witness are collinear. -/
lemma sevenPointSet_nonTrilinear : NonTrilinear sevenPointSet := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩ hij hjk hik
  apply not_collinear_of_int_orientation
  exact orientation_certificate i j k (fun h => hij (congrArg point h))
    (fun h => hjk (congrArg point h)) (fun h => hik (congrArg point h))

/-- No four-element subset of the witness is cospherical. -/
lemma sevenPointSet_no_four_cospherical :
    ∀ Q : Set ℝ², Q ⊆ sevenPointSet ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  intro Q ⟨hQ, hcard⟩
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
  have ha := hQ (by simp : a ∈ ({a, b, c, d} : Set ℝ²))
  have hb := hQ (by simp : b ∈ ({a, b, c, d} : Set ℝ²))
  have hc := hQ (by simp : c ∈ ({a, b, c, d} : Set ℝ²))
  have hd := hQ (by simp : d ∈ ({a, b, c, d} : Set ℝ²))
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨l, rfl⟩ := hd
  apply not_cospherical_of_int_circleDet
  exact circleDet_certificate i j k l
    (fun h => hab (congrArg point h)) (fun h => hac (congrArg point h))
    (fun h => had (congrArg point h)) (fun h => hbc (congrArg point h))
    (fun h => hbd (congrArg point h)) (fun h => hcd (congrArg point h))

/-- All pairwise distances belong to the image of the integer cast into the reals. -/
lemma sevenPointSet_integer_distances :
    sevenPointSet.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ _
  refine ⟨(distanceTable i j : ℤ), ?_⟩
  simpa using (point_dist i j).symm

/-- The finite seven-point case of the existential body in Erdős problem 213.
This theorem makes no assertion about arbitrary cardinalities. -/
theorem exists_seven : ∃ S : Set ℝ², S.Finite ∧ S.ncard = 7 ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast) := by
  exact ⟨sevenPointSet, sevenPointSet_finite, sevenPointSet_ncard,
    sevenPointSet_nonTrilinear, sevenPointSet_no_four_cospherical,
    sevenPointSet_integer_distances⟩

end Erdos213.FiniteWitness

