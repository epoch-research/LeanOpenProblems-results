import FormalConjecturesUtil

/-!
# Finite integral configurations in the Euclidean plane

This file supplies exact, reusable certificates for finite sets with no three
collinear points, no four cospherical points, and integer pairwise distances.
It does not import `Submission.Spec` and does not address the arbitrary-cardinality
assertion in Erdős problem 213.

The computations take place in `ℤ`; their interpretation in the actual Euclidean
plane uses the squared Euclidean distance formula. No floating-point computation
or native decision procedure is used in any proof.
-/

open EuclideanGeometry

namespace Erdos213.FiniteConfigurations

section Determinants

variable {R : Type*} [CommRing R]

/-- The squared length of a coordinate pair, viewed as a polynomial. -/
def normSq (p : R × R) : R := p.1 ^ 2 + p.2 ^ 2

/-- The squared distance polynomial. -/
def distanceSq (a b : R × R) : R := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- The signed twice-area determinant of three coordinate pairs. -/
def areaDet (a b c : R × R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The circle determinant, expanded along the squared-norm column after
subtracting the first row. Its nonvanishing excludes four points on a circle. -/
def circleDet (a b c d : R × R) : R :=
  (normSq b - normSq a) * areaDet a c d -
  (normSq c - normSq a) * areaDet a b d +
  (normSq d - normSq a) * areaDet a b c

/-- The area polynomial is the usual homogeneous-coordinate determinant. -/
theorem areaDet_eq_det (a b c : R × R) :
    areaDet a b c = Matrix.det !![a.1, a.2, 1; b.1, b.2, 1; c.1, c.2, 1] := by
  simp [areaDet, Matrix.det_fin_three]
  ring

/-- A three-by-three determinant for the lifted displacement vectors. -/
theorem circleDet_eq_det (a b c d : R × R) :
    circleDet a b c d = Matrix.det
      !![b.1 - a.1, b.2 - a.2, normSq b - normSq a;
         c.1 - a.1, c.2 - a.2, normSq c - normSq a;
         d.1 - a.1, d.2 - a.2, normSq d - normSq a] := by
  simp [circleDet, areaDet, Matrix.det_fin_three]
  ring

end Determinants

/-- Extract the two coordinates of a Euclidean point. -/
def coords (p : ℝ²) : ℝ × ℝ := (p 0, p 1)

/-- The actual Euclidean point with the given integer coordinates. -/
def intPoint (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

@[simp] theorem intPoint_zero (p : ℤ × ℤ) : intPoint p 0 = (p.1 : ℝ) := rfl
@[simp] theorem intPoint_one (p : ℤ × ℤ) : intPoint p 1 = (p.2 : ℝ) := rfl

theorem intPoint_injective : Function.Injective intPoint := by
  intro a b h
  have hx := congrArg (fun p : ℝ² => p 0) h
  have hy := congrArg (fun p : ℝ² => p 1) h
  simp only [intPoint_zero, intPoint_one] at hx hy
  exact Prod.ext (Int.cast_injective hx) (Int.cast_injective hy)

/-- Squared Euclidean distance is the coordinate distance polynomial. -/
theorem dist_sq_eq_coordinates (a b : ℝ²) :
    dist a b ^ 2 = distanceSq (coords a) (coords b) := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq,
    distanceSq, coords, sq_abs]

/-- Collinearity forces the signed area determinant to vanish. -/
theorem areaDet_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    areaDet (coords a) (coords b) (coords c) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hs, ht]
  simp [areaDet, coords]
  ring

/-- Equal distances to a center give a linear equation for the squared norms. -/
theorem normSq_sub_eq_of_dist_eq (a b o : ℝ²) (h : dist a o = dist b o) :
    normSq (coords b) - normSq (coords a) =
      2 * o 0 * (b 0 - a 0) + 2 * o 1 * (b 1 - a 1) := by
  have hh := congrArg (fun r : ℝ => r ^ 2) h
  rw [dist_sq_eq_coordinates, dist_sq_eq_coordinates] at hh
  dsimp [distanceSq, coords] at hh
  dsimp [normSq, coords]
  nlinarith only [hh]

/-- Four cospherical points have zero circle determinant, with no assumptions
about distinctness or noncollinearity. -/
theorem circleDet_eq_zero_of_cospherical {a b c d : ℝ²}
    (h : Cospherical ({a, b, c, d} : Set ℝ²)) :
    circleDet (coords a) (coords b) (coords c) (coords d) = 0 := by
  obtain ⟨o, r, hr⟩ := h
  have ha := hr a (by simp)
  have hb := hr b (by simp)
  have hc := hr c (by simp)
  have hd := hr d (by simp)
  unfold circleDet
  rw [normSq_sub_eq_of_dist_eq a b o (ha.trans hb.symm),
    normSq_sub_eq_of_dist_eq a c o (ha.trans hc.symm),
    normSq_sub_eq_of_dist_eq a d o (ha.trans hd.symm)]
  dsimp [areaDet, coords]
  ring

@[simp] theorem areaDet_intPoint (a b c : ℤ × ℤ) :
    areaDet (coords (intPoint a)) (coords (intPoint b)) (coords (intPoint c)) =
      ((areaDet a b c : ℤ) : ℝ) := by
  simp [areaDet, coords]

@[simp] theorem circleDet_intPoint (a b c d : ℤ × ℤ) :
    circleDet (coords (intPoint a)) (coords (intPoint b))
      (coords (intPoint c)) (coords (intPoint d)) = ((circleDet a b c d : ℤ) : ℝ) := by
  simp [circleDet, normSq, areaDet, coords]

@[simp] theorem distanceSq_intPoint (a b : ℤ × ℤ) :
    distanceSq (coords (intPoint a)) (coords (intPoint b)) =
      ((distanceSq a b : ℤ) : ℝ) := by
  simp [distanceSq, coords]

/-- A nonzero integer area certificate excludes collinearity in `ℝ²`. -/
theorem not_collinear_intPoint {a b c : ℤ × ℤ} (h : areaDet a b c ≠ 0) :
    ¬ Collinear ℝ ({intPoint a, intPoint b, intPoint c} : Set ℝ²) := by
  intro hc
  have hh := areaDet_eq_zero_of_collinear hc
  rw [areaDet_intPoint] at hh
  exact h (Int.cast_eq_zero.mp hh)

/-- A nonzero integer circle certificate excludes ordinary cosphericity. -/
theorem not_cospherical_intPoint {a b c d : ℤ × ℤ} (h : circleDet a b c d ≠ 0) :
    ¬ Cospherical ({intPoint a, intPoint b, intPoint c, intPoint d} : Set ℝ²) := by
  intro hc
  have hh := circleDet_eq_zero_of_cospherical hc
  rw [circleDet_intPoint] at hh
  exact h (Int.cast_eq_zero.mp hh)

/-- A nonnegative integer whose square is the distance polynomial is the
Euclidean distance itself. -/
theorem dist_intPoint_eq {a b : ℤ × ℤ} {d : ℤ} (hd : 0 ≤ d)
    (h : distanceSq a b = d ^ 2) : dist (intPoint a) (intPoint b) = (d : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (by exact_mod_cast hd : (0 : ℝ) ≤ (d : ℝ))).mp
  rw [dist_sq_eq_coordinates, distanceSq_intPoint, h, Int.cast_pow]

section IndexedCertificates

variable {ι : Type*} (p : ι → ℤ × ℤ)

/-- An integer area certificate for each distinct triple certifies the whole range. -/
theorem nonTrilinear_range_of_areaDet
    (h : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → areaDet (p i) (p j) (p k) ≠ 0) :
    NonTrilinear (Set.range (fun i => intPoint (p i))) := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩ hab hbc hac
  apply not_collinear_intPoint
  exact h i j k (fun e => hab (congrArg (fun i => intPoint (p i)) e))
    (fun e => hbc (congrArg (fun i => intPoint (p i)) e))
    (fun e => hac (congrArg (fun i => intPoint (p i)) e))

/-- An integer circle certificate for each distinct quadruple excludes every
four-element cospherical subset of the range. -/
theorem no_four_cospherical_range_of_circleDet
    (h : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (p i) (p j) (p k) (p l) ≠ 0) :
    ∀ Q : Set ℝ², Q ⊆ Set.range (fun i => intPoint (p i)) ∧ Q.ncard = 4 →
      ¬ Cospherical Q := by
  rintro Q ⟨hQ, hcard⟩
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
  obtain ⟨i, rfl⟩ := hQ (by simp : a ∈ ({a, b, c, d} : Set ℝ²))
  obtain ⟨j, rfl⟩ := hQ (by simp : b ∈ ({intPoint (p i), b, c, d} : Set ℝ²))
  obtain ⟨k, rfl⟩ := hQ (by simp : c ∈ ({intPoint (p i), intPoint (p j), c, d} : Set ℝ²))
  obtain ⟨l, rfl⟩ := hQ (by simp : d ∈
    ({intPoint (p i), intPoint (p j), intPoint (p k), d} : Set ℝ²))
  apply not_cospherical_intPoint
  exact h i j k l
    (fun e => hab (congrArg (fun i => intPoint (p i)) e))
    (fun e => hac (congrArg (fun i => intPoint (p i)) e))
    (fun e => had (congrArg (fun i => intPoint (p i)) e))
    (fun e => hbc (congrArg (fun i => intPoint (p i)) e))
    (fun e => hbd (congrArg (fun i => intPoint (p i)) e))
    (fun e => hcd (congrArg (fun i => intPoint (p i)) e))

/-- An integer squared-distance table certifies all distances in the range. -/
theorem integer_distances_range_of_distanceSq (D : ι → ι → ℤ)
    (h : ∀ i j, 0 ≤ D i j ∧ distanceSq (p i) (p j) = D i j ^ 2) :
    (Set.range (fun i => intPoint (p i))).Pairwise
      (fun a b => dist a b ∈ Set.range Int.cast) := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ _
  exact ⟨D i j, (dist_intPoint_eq (h i j).1 (h i j).2).symm⟩

end IndexedCertificates

/-- A reusable finite checker: injective integer coordinates, nonzero area and
circle determinants, and an integer squared-distance table suffice. -/
theorem configuration_of_integer_certificates {n : ℕ} (p : Fin n → ℤ × ℤ)
    (hinj : Function.Injective p)
    (harea : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → areaDet (p i) (p j) (p k) ≠ 0)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (p i) (p j) (p k) (p l) ≠ 0)
    (D : Fin n → Fin n → ℤ)
    (hdist : ∀ i j, 0 ≤ D i j ∧ distanceSq (p i) (p j) = D i j ^ 2) :
    let S := Set.range (fun i => intPoint (p i))
    S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  refine ⟨Set.finite_range _, ?_, nonTrilinear_range_of_areaDet p harea,
    no_four_cospherical_range_of_circleDet p hcircle,
    integer_distances_range_of_distanceSq p D hdist⟩
  simpa only [Function.comp_def, Nat.card_fin] using
    Set.ncard_range_of_injective (intPoint_injective.comp hinj)

/-- The three geometric/arithmetic requirements pass to subsets. -/
theorem configuration_subset {S T : Set ℝ²} (hTS : T ⊆ S)
    (hline : NonTrilinear S)
    (hcircle : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast)) :
    NonTrilinear T ∧
      (∀ Q : Set ℝ², Q ⊆ T ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      T.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  refine ⟨Set.Triplewise.mono hTS hline, ?_, hdist.mono hTS⟩
  exact fun Q hQ => hcircle Q ⟨hQ.1.trans hTS, hQ.2⟩

/-- Every smaller cardinality can be obtained without losing any of the
requirements. This is only downward closure, not an extension theorem. -/
theorem exists_subset_configuration {S : Set ℝ²} (hfinite : S.Finite)
    (hline : NonTrilinear S)
    (hcircle : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast))
    {m : ℕ} (hm : m ≤ S.ncard) :
    ∃ T : Set ℝ², T ⊆ S ∧ T.Finite ∧ T.ncard = m ∧ NonTrilinear T ∧
      (∀ Q : Set ℝ², Q ⊆ T ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      T.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  obtain ⟨T, hTS, hcard⟩ := Set.exists_subset_card_eq hm
  exact ⟨T, hTS, hfinite.subset hTS, hcard,
    configuration_subset hTS hline hcircle hdist⟩

/- The seven-point example. -/

/-- Integer coordinates for the seven-point example, in the displayed order. -/
def sevenCoords : Fin 7 → ℤ × ℤ :=
  ![(0, 0),
    (327990000, 0),
    (238776720, 118951040),
    (222246024, -103907232),
    (243360000, 21896875),
    (198368352, 50379264),
    (176610000, -94192000)]

/-- The full symmetric distance table. Its correctness is proved below by
squaring, entirely in the integers. -/
def sevenDistances : Fin 7 → Fin 7 → ℤ :=
  ![![0, 327990000, 266765200, 245336520, 244343125, 204665760, 200158000],
    ![327990000, 0, 148688800, 148251480, 87416875, 139067760, 178292000],
    ![266765200, 148688800, 0, 223470520, 97162325, 79592240, 222024000],
    ![245336520, 148251480, 223470520, 0, 127563605, 156123240, 46658680],
    ![244343125, 87416875, 97162325, 127563605, 0, 53249365, 133911125],
    ![204665760, 139067760, 79592240, 156123240, 53249365, 0, 146199440],
    ![200158000, 178292000, 222024000, 46658680, 133911125, 146199440, 0]]

/-- There are seven distinct coordinate pairs. -/
theorem sevenCoords_injective : Function.Injective sevenCoords := by
  change ∀ i j : Fin 7, sevenCoords i = sevenCoords j → i = j
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Kernel-checked certificate covering every ordered triple of distinct indices. -/
theorem seven_area_certificate :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      areaDet (sevenCoords i) (sevenCoords j) (sevenCoords k) ≠ 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Kernel-checked certificate covering every ordered quadruple of distinct indices. -/
theorem seven_circle_certificate :
    ∀ i j k l : Fin 7, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (sevenCoords i) (sevenCoords j) (sevenCoords k) (sevenCoords l) ≠ 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Kernel-checked nonnegative integer squared-distance certificate, including
all diagonal entries. -/
theorem seven_distance_certificate :
    ∀ i j : Fin 7, 0 ≤ sevenDistances i j ∧
      distanceSq (sevenCoords i) (sevenCoords j) = sevenDistances i j ^ 2 := by
  decide

/-- The seven supplied points, interpreted in Euclidean rather than sup-norm space. -/
def sevenPointSet : Set ℝ² := Set.range (fun i => intPoint (sevenCoords i))

/-- All requirements for the explicit seven-point set. -/
theorem sevenPointSet_spec :
    sevenPointSet.Finite ∧ sevenPointSet.ncard = 7 ∧ NonTrilinear sevenPointSet ∧
      (∀ Q : Set ℝ², Q ⊆ sevenPointSet ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      sevenPointSet.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  exact configuration_of_integer_certificates sevenCoords sevenCoords_injective
    seven_area_certificate seven_circle_certificate sevenDistances seven_distance_certificate

theorem sevenPointSet_finite : sevenPointSet.Finite := sevenPointSet_spec.1

theorem sevenPointSet_ncard : sevenPointSet.ncard = 7 := sevenPointSet_spec.2.1

theorem sevenPointSet_nonTrilinear : NonTrilinear sevenPointSet := sevenPointSet_spec.2.2.1

theorem sevenPointSet_no_four_cospherical :
    ∀ Q : Set ℝ², Q ⊆ sevenPointSet ∧ Q.ncard = 4 → ¬ Cospherical Q :=
  sevenPointSet_spec.2.2.2.1

theorem sevenPointSet_integer_distances :
    sevenPointSet.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) :=
  sevenPointSet_spec.2.2.2.2

/-- The seven-point instance of the existence question, without importing or
modifying the problem statement. This is not the arbitrary-`n` assertion. -/
theorem exists_seven_point_configuration :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = 7 ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) :=
  ⟨sevenPointSet, sevenPointSet_spec⟩

/-- Every cardinality up to seven is also realized, by taking subsets. -/
theorem exists_configuration_of_le_seven (n : ℕ) (hn : n ≤ 7) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  have hn' : n ≤ sevenPointSet.ncard := by rwa [sevenPointSet_ncard]
  obtain ⟨S, _, hfinite, hcard, hconfig⟩ := exists_subset_configuration
    sevenPointSet_finite sevenPointSet_nonTrilinear sevenPointSet_no_four_cospherical
    sevenPointSet_integer_distances hn'
  exact ⟨S, hfinite, hcard, hconfig⟩

/- Reproducible verification command (Lean 4.33.1):

  cd /workspace/leanproject
  lake env lean -DautoImplicit=false Submission/FiniteConfigurations.lean

Dependency audit: only Lean's standard logical axioms occur in these results;
there are no additional assumed axioms or unproved dependencies. The commands
below print the exact axiom sets on every compilation. -/
#print axioms sevenCoords_injective
#print axioms seven_area_certificate
#print axioms seven_circle_certificate
#print axioms seven_distance_certificate
#print axioms configuration_of_integer_certificates
#print axioms exists_subset_configuration
#print axioms exists_seven_point_configuration
#print axioms exists_configuration_of_le_seven

end Erdos213.FiniteConfigurations
