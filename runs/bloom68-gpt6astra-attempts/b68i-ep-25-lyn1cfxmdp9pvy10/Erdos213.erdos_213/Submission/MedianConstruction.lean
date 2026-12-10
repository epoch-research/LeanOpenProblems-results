import Submission.FiniteWitness

/-!
# The quadratic construction from rational side and median lengths

For `u v w : ℂ` with `u + v + w = 0`, define the indexed family

`sevenPoints u v w = ![0, 2*u^2, 2*v^2, 2*w^2, -(u*v), -(v*w), -(w*u)]`.

`sevenPoints_rational_distances` proves that every distance in this family is rational
if the six norms of `u`, `v`, `w`, `u-v`, `v-w`, and `w-u` are rational. In triangle
language, the last three norms are twice the median lengths. The proof does not
assume a nondegenerate triangle or rational real and imaginary coordinates.

The mechanism is algebraic: three identities valid in any commutative ring with
`u + v + w = 0`, together with the difference of two products, factor every edge.
Complex norm multiplicativity gives `norm_sevenPoints_sub`, an exact distance table
in the six input norms. Evaluating the same table in `ℚ` supplies rational witnesses.

`sevenPointsEuclidean` transports the construction to Euclidean `ℝ²` via the linear
isometry `Complex.orthonormalBasisOneI.repr`. It does not use the sup norm on a
coordinate function space.

**Scope.** The general result is rationality of distances, not seven distinct points
or general position. For example, `sevenPoints_zero` shows that the zero seed collapses
the entire family to one point. The separate theorem
`sevenPointSetEuclidean_configuration_of_certificates` requires all distinct-index
orientation and circle determinants to be nonzero; only then does it conclude
cardinality seven, no collinear triple, and no cospherical four-element subset.
There is no explicit numerical seed or infinite-family assertion in this file.
-/

open EuclideanGeometry

namespace MedianConstruction

/- ## The factor identities -/

section Factorizations
variable {R : Type*} [CommRing R] {u v w : R}

/-- A difference of squared vertices factors using the third seed vector. -/
lemma two_sq_sub_two_sq (h : u + v + w = 0) :
    2 * u ^ 2 - 2 * v ^ 2 = -2 * w * (u - v) := by
  linear_combination 2 * (u - v) * h

/-- A squared vertex minus an incident product vertex. -/
lemma two_sq_add_mul (h : u + v + w = 0) :
    2 * u ^ 2 + u * v = u * (u - w) := by
  linear_combination u * h

/-- A squared vertex minus the opposite product vertex. -/
lemma two_sq_add_other_mul (h : u + v + w = 0) :
    2 * u ^ 2 + v * w = (u - v) * (u - w) := by
  linear_combination u * h

/-- Differences between product vertices need no sum-zero assumption. -/
lemma neg_mul_sub_neg_mul (u v w : R) :
    -(u * v) - -(v * w) = v * (w - u) := by ring

end Factorizations

/-- The norm identity for two squared vertices. -/
lemma norm_two_sq_sub_two_sq {u v w : ℂ} (h : u + v + w = 0) :
    ‖2 * u ^ 2 - 2 * v ^ 2‖ = 2 * ‖w‖ * ‖u - v‖ := by
  rw [two_sq_sub_two_sq h]
  norm_num [norm_mul]

/-- The norm identity for a squared vertex and an incident product vertex. -/
lemma norm_two_sq_add_mul {u v w : ℂ} (h : u + v + w = 0) :
    ‖2 * u ^ 2 + u * v‖ = ‖u‖ * ‖u - w‖ := by
  rw [two_sq_add_mul h, norm_mul]

/-- The norm identity for a squared vertex and the opposite product vertex. -/
lemma norm_two_sq_add_other_mul {u v w : ℂ} (h : u + v + w = 0) :
    ‖2 * u ^ 2 + v * w‖ = ‖u - v‖ * ‖u - w‖ := by
  rw [two_sq_add_other_mul h, norm_mul]

/-- The norm identity for two product vertices. -/
lemma norm_neg_mul_sub_neg_mul (u v w : ℂ) :
    ‖-(u * v) - -(v * w)‖ = ‖v‖ * ‖w - u‖ := by
  rw [neg_mul_sub_neg_mul, norm_mul]

/- ## The indexed construction and its exact distance table -/

/-- The seven indexed complex points. Their distinctness is not part of this definition. -/
noncomputable def sevenPoints (u v w : ℂ) : Fin 7 → ℂ :=
  ![0, 2 * u ^ 2, 2 * v ^ 2, 2 * w ^ 2, -(u * v), -(v * w), -(w * u)]

/-- The symmetric distance table, with
`a = ‖u‖`, `b = ‖v‖`, `c = ‖w‖`, `p = ‖v-w‖`, `q = ‖w-u‖`, `r = ‖u-v‖`.
The semiring-polymorphic definition can be evaluated in either `ℚ` or `ℝ`. -/
def distanceTable {R : Type*} [CommSemiring R] (a b c p q r : R) : Fin 7 → Fin 7 → R :=
  ![![0, 2 * a ^ 2, 2 * b ^ 2, 2 * c ^ 2, a * b, b * c, c * a],
    ![2 * a ^ 2, 0, 2 * c * r, 2 * b * q, a * q, q * r, a * r],
    ![2 * b ^ 2, 2 * c * r, 0, 2 * a * p, b * p, b * r, p * r],
    ![2 * c ^ 2, 2 * b * q, 2 * a * p, 0, p * q, c * q, c * p],
    ![a * b, a * q, b * p, p * q, 0, b * q, a * p],
    ![b * c, q * r, b * r, c * q, b * q, 0, c * r],
    ![c * a, a * r, p * r, c * p, a * p, c * r, 0]]

/-- The symbolic table is symmetric, even without assumptions on its six arguments. -/
lemma distanceTable_symm {R : Type*} [CommSemiring R] (a b c p q r : R)
    (i j : Fin 7) : distanceTable a b c p q r i j = distanceTable a b c p q r j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Every actual distance equals the corresponding polynomial in the six seed norms.
This identity requires only `u + v + w = 0`, not rationality or nondegeneracy. -/
lemma norm_sevenPoints_sub {u v w : ℂ} (h : u + v + w = 0) (i j : Fin 7) :
    ‖sevenPoints u v w i - sevenPoints u v w j‖ =
      distanceTable ‖u‖ ‖v‖ ‖w‖ ‖v - w‖ ‖w - u‖ ‖u - v‖ i j := by
  have hvwu : v + w + u = 0 := by linear_combination h
  have hwuv : w + u + v = 0 := by linear_combination h
  have huwv : u + w + v = 0 := by linear_combination h
  have hvuw : v + u + w = 0 := by linear_combination h
  have hwvu : w + v + u = 0 := by linear_combination h
  have upper : ∀ i j : Fin 7, i ≤ j →
      ‖sevenPoints u v w i - sevenPoints u v w j‖ =
        distanceTable ‖u‖ ‖v‖ ‖w‖ ‖v - w‖ ‖w - u‖ ‖u - v‖ i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def] at hij <;>
      norm_num [sevenPoints, distanceTable, norm_mul, norm_pow]
    · exact norm_two_sq_sub_two_sq h
    · simpa only [norm_sub_rev] using norm_two_sq_sub_two_sq huwv
    · simpa only [norm_sub_rev] using norm_two_sq_add_mul h
    · simpa only [norm_sub_rev, mul_comm] using norm_two_sq_add_other_mul h
    · simpa only [mul_comm] using norm_two_sq_add_mul huwv
    · exact norm_two_sq_sub_two_sq hvwu
    · simpa only [mul_comm] using norm_two_sq_add_mul hvuw
    · simpa only [norm_sub_rev] using norm_two_sq_add_mul hvwu
    · simpa only [norm_sub_rev] using norm_two_sq_add_other_mul hvwu
    · simpa only [norm_sub_rev, mul_comm] using norm_two_sq_add_other_mul hwuv
    · simpa only [mul_comm] using norm_two_sq_add_mul hwvu
    · simpa only [norm_sub_rev] using norm_two_sq_add_mul hwuv
    · simpa only [sub_neg_eq_add] using norm_neg_mul_sub_neg_mul u v w
    · simpa only [sub_neg_eq_add, mul_comm, norm_sub_rev] using
        norm_neg_mul_sub_neg_mul v u w
    · simpa only [sub_neg_eq_add] using norm_neg_mul_sub_neg_mul v w u
  rcases le_total i j with hij | hji
  · exact upper i j hij
  · rw [norm_sub_rev, distanceTable_symm]
    exact upper j i hji

/-- Casting a rational distance table to `ℝ` commutes with evaluation. -/
lemma ratCast_distanceTable (a b c p q r : ℚ) (i j : Fin 7) :
    ((distanceTable a b c p q r i j : ℚ) : ℝ) =
      distanceTable (a : ℝ) (b : ℝ) (c : ℝ) (p : ℝ) (q : ℝ) (r : ℝ) i j := by
  fin_cases i <;> fin_cases j <;> simp [distanceTable]

/-- The underlying complex set; repeated indexed points are counted only once. -/
def sevenPointSet (u v w : ℂ) : Set ℂ := Set.range (sevenPoints u v w)

/-- The range definition is the stated seven-entry set expression. -/
lemma sevenPointSet_eq (u v w : ℂ) :
    sevenPointSet u v w =
      {0, 2 * u ^ 2, 2 * v ^ 2, 2 * w ^ 2, -(u * v), -(v * w), -(w * u)} := by
  ext z
  simp [sevenPointSet, sevenPoints, or_comm, or_left_comm, or_assoc]

/-- Finiteness does not require the indexed points to be distinct. -/
lemma sevenPointSet_finite (u v w : ℂ) : (sevenPointSet u v w).Finite :=
  Set.finite_range _

/-- Degenerate seeds are allowed: at the zero seed every indexed point is zero. -/
@[simp] lemma sevenPoints_zero (i : Fin 7) : sevenPoints 0 0 0 i = 0 := by
  fin_cases i <;> norm_num [sevenPoints]

/- ## Transport to the Euclidean plane -/

/-- The same points in Euclidean `ℝ²`, using the standard real-linear isometry. -/
noncomputable def sevenPointsEuclidean (u v w : ℂ) (i : Fin 7) : ℝ² :=
  Complex.orthonormalBasisOneI.repr (sevenPoints u v w i)

/-- The first Euclidean coordinate is the real part. -/
@[simp] lemma sevenPointsEuclidean_zero (u v w : ℂ) (i : Fin 7) :
    sevenPointsEuclidean u v w i 0 = (sevenPoints u v w i).re := rfl

/-- The second Euclidean coordinate is the imaginary part. -/
@[simp] lemma sevenPointsEuclidean_one (u v w : ℂ) (i : Fin 7) :
    sevenPointsEuclidean u v w i 1 = (sevenPoints u v w i).im := rfl

/-- Transport preserves the actual metric distances, not just their squares. -/
lemma dist_sevenPointsEuclidean (u v w : ℂ) (i j : Fin 7) :
    dist (sevenPointsEuclidean u v w i) (sevenPointsEuclidean u v w j) =
      ‖sevenPoints u v w i - sevenPoints u v w j‖ := by
  exact (Complex.orthonormalBasisOneI.repr.dist_map _ _).trans (dist_eq_norm _ _)

/-- The underlying Euclidean set. -/
def sevenPointSetEuclidean (u v w : ℂ) : Set ℝ² :=
  Set.range (sevenPointsEuclidean u v w)

/-- The Euclidean set is finite for every seed. -/
lemma sevenPointSetEuclidean_finite (u v w : ℂ) : (sevenPointSetEuclidean u v w).Finite :=
  Set.finite_range _

/- ## Rational distances, including degenerate seeds -/

section Rationality

variable {u v w : ℂ} (hsum : u + v + w = 0)
    (hu : ‖u‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hv : ‖v‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hw : ‖w‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (huv : ‖u - v‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hvw : ‖v - w‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hwu : ‖w - u‖ ∈ Set.range (Rat.cast : ℚ → ℝ))

include hsum hu hv hw huv hvw hwu

/-- Rationality of the six seed norms implies rationality of all 49 indexed distances,
including the diagonal. No distinctness or general-position assumption is needed. -/
theorem sevenPoints_rational_distances (i j : Fin 7) :
    ‖sevenPoints u v w i - sevenPoints u v w j‖ ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨c, hc⟩ := hw
  obtain ⟨p, hp⟩ := hvw
  obtain ⟨q, hq⟩ := hwu
  obtain ⟨r, hr⟩ := huv
  refine ⟨distanceTable a b c p q r i j, ?_⟩
  rw [ratCast_distanceTable, ha, hb, hc, hp, hq, hr]
  exact (norm_sevenPoints_sub hsum i j).symm

/-- Setwise rational distances for the complex construction. -/
theorem sevenPointSet_rational_distances :
    (sevenPointSet u v w).Pairwise fun x y => dist x y ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  rw [dist_eq_norm]
  exact sevenPoints_rational_distances hsum hu hv hw huv hvw hwu i j

/-- All indexed distances are also rational in Euclidean `ℝ²`. -/
theorem sevenPointsEuclidean_rational_distances (i j : Fin 7) :
    dist (sevenPointsEuclidean u v w i) (sevenPointsEuclidean u v w j) ∈
      Set.range (Rat.cast : ℚ → ℝ) := by
  rw [dist_sevenPointsEuclidean]
  exact sevenPoints_rational_distances hsum hu hv hw huv hvw hwu i j

/-- Setwise rational distances in the Euclidean plane. -/
theorem sevenPointSetEuclidean_rational_distances :
    (sevenPointSetEuclidean u v w).Pairwise fun x y =>
      dist x y ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact sevenPointsEuclidean_rational_distances hsum hu hv hw huv hvw hwu i j

end Rationality

/- ## General position requires additional certificates -/

section Geometry

open Erdos213.FiniteWitness

/-- Nonzero orientations on all distinct index triples already force seven distinct points. -/
lemma injective_of_orientation_certificate {P : Fin 7 → ℝ²}
    (h : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      orientation (P i) (P j) (P k) ≠ 0) : Function.Injective P := by
  intro i j hij
  by_contra hne
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i, j} : Finset (Fin 7)).card < (Finset.univ : Finset (Fin 7)).card by
      simp [hne])
  have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
  apply h i j k hne hk'.2.symm hk'.1.symm
  rw [hij]
  simp [orientation]

variable {u v w : ℂ} (hsum : u + v + w = 0)
    (hu : ‖u‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hv : ‖v‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hw : ‖w‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (huv : ‖u - v‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hvw : ‖v - w‖ ∈ Set.range (Rat.cast : ℚ → ℝ))
    (hwu : ‖w - u‖ ∈ Set.range (Rat.cast : ℚ → ℝ))

include hsum hu hv hw huv hvw hwu

/-- With additional finite orientation and circle certificates, the constructed Euclidean
set has exactly seven points, no collinear triple, no cospherical four-element subset,
and rational pairwise distances. The certificates are hypotheses, not consequences of
the six rational seed norms. A separate injectivity assumption is unnecessary. -/
theorem sevenPointSetEuclidean_configuration_of_certificates
    (horientation : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      orientation (sevenPointsEuclidean u v w i) (sevenPointsEuclidean u v w j)
        (sevenPointsEuclidean u v w k) ≠ 0)
    (hcircle : ∀ i j k l : Fin 7,
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (sevenPointsEuclidean u v w i) (sevenPointsEuclidean u v w j)
        (sevenPointsEuclidean u v w k) (sevenPointsEuclidean u v w l) ≠ 0) :
    (sevenPointSetEuclidean u v w).Finite ∧
    (sevenPointSetEuclidean u v w).ncard = 7 ∧
    NonTrilinear (sevenPointSetEuclidean u v w) ∧
    (∀ Q : Set ℝ², Q ⊆ sevenPointSetEuclidean u v w ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    ((sevenPointSetEuclidean u v w).Pairwise fun x y =>
      dist x y ∈ Set.range (Rat.cast : ℚ → ℝ)) := by
  refine ⟨Set.finite_range _, ?_, ?_, ?_,
    sevenPointSetEuclidean_rational_distances hsum hu hv hw huv hvw hwu⟩
  · simpa [sevenPointSetEuclidean] using
      Set.ncard_range_of_injective (injective_of_orientation_certificate horientation)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
    apply not_collinear_of_orientation_ne_zero
    exact horientation i j k
      (fun h => hij (congrArg (sevenPointsEuclidean u v w) h))
      (fun h => hjk (congrArg (sevenPointsEuclidean u v w) h))
      (fun h => hik (congrArg (sevenPointsEuclidean u v w) h))
  · intro Q ⟨hQ, hcard⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
    have ha := hQ (by simp : a ∈ ({a, b, c, d} : Set ℝ²))
    have hb := hQ (by simp : b ∈ ({a, b, c, d} : Set ℝ²))
    have hc := hQ (by simp : c ∈ ({a, b, c, d} : Set ℝ²))
    have hd := hQ (by simp : d ∈ ({a, b, c, d} : Set ℝ²))
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨l, rfl⟩ := hd
    apply not_cospherical_of_circleDet_ne_zero
    exact hcircle i j k l
      (fun h => hab (congrArg (sevenPointsEuclidean u v w) h))
      (fun h => hac (congrArg (sevenPointsEuclidean u v w) h))
      (fun h => had (congrArg (sevenPointsEuclidean u v w) h))
      (fun h => hbc (congrArg (sevenPointsEuclidean u v w) h))
      (fun h => hbd (congrArg (sevenPointsEuclidean u v w) h))
      (fun h => hcd (congrArg (sevenPointsEuclidean u v w) h))

end Geometry

end MedianConstruction
