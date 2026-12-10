import FormalConjecturesUtil

/-!
# A verified finite-case foundation for Erdős problem 213

Only the cases `n ≤ 7` are established here. The predicate is copied literally
from the specification, in an independent namespace. No specification file or
unproved statement is imported.

The coordinate polynomials below are valid over any commutative ring. Their
integer evaluations give finite, kernel-checkable certificates for Euclidean
integer distances, non-collinearity, and non-cosphericity in `ℝ²`.
-/

open EuclideanGeometry

namespace Erdos213Finite

/-- The exact predicate from the specification, in an independent namespace. -/
def Erdos213For (n : ℕ) : Prop := ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

namespace CoordinateCertificate

/-- Squared Euclidean norm, as a coordinate polynomial. -/
def normSq {R : Type*} [CommRing R] (a : R × R) : R := a.1 ^ 2 + a.2 ^ 2

/-- Squared Euclidean distance, as a coordinate polynomial. -/
def sqDist {R : Type*} [CommRing R] (a b : R × R) : R :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- The determinant with rows `(1, x, y)` for three points. -/
def areaDet {R : Type*} [CommRing R] (a b c : R × R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

/-- The determinant with rows `(1, x, y, x²+y²)` for four points,
expanded along the last column after subtracting the first row. -/
def circleDet {R : Type*} [CommRing R] (a b c d : R × R) : R :=
  areaDet a b c * (normSq d - normSq a) -
  areaDet a b d * (normSq c - normSq a) +
  areaDet a c d * (normSq b - normSq a)

/-- Extract the two real coordinates of a Euclidean point. -/
def coords (p : ℝ²) : ℝ × ℝ := (p 0, p 1)

/-- Embed an integer coordinate pair in Euclidean (not sup-norm) space. -/
noncomputable def point (a : ℤ × ℤ) : ℝ² := !₂[(a.1 : ℝ), (a.2 : ℝ)]

@[simp] theorem point_zero (a : ℤ × ℤ) : point a 0 = (a.1 : ℝ) := rfl
@[simp] theorem point_one (a : ℤ × ℤ) : point a 1 = (a.2 : ℝ) := rfl

theorem point_injective : Function.Injective point := by
  intro a b h
  apply Prod.ext
  · exact Int.cast_injective (congrArg (fun p : ℝ² => p 0) h)
  · exact Int.cast_injective (congrArg (fun p : ℝ² => p 1) h)

/-- This is specifically the Euclidean metric identity. -/
theorem dist_sq (p q : ℝ²) : dist p q ^ 2 = sqDist (coords p) (coords q) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [sqDist, coords, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem sqDist_cast (a b : ℤ × ℤ) :
    sqDist (coords (point a)) (coords (point b)) = ((sqDist a b : ℤ) : ℝ) := by
  simp [sqDist, coords]

theorem areaDet_cast (a b c : ℤ × ℤ) :
    areaDet (coords (point a)) (coords (point b)) (coords (point c)) =
      ((areaDet a b c : ℤ) : ℝ) := by
  simp [areaDet, coords]

theorem circleDet_cast (a b c d : ℤ × ℤ) :
    circleDet (coords (point a)) (coords (point b)) (coords (point c))
      (coords (point d)) = ((circleDet a b c d : ℤ) : ℝ) := by
  simp [circleDet, areaDet, normSq, coords]

/-- A nonnegative integer square-distance certificate gives the exact distance. -/
theorem dist_eq_of_sqDist {a b : ℤ × ℤ} {d : ℤ}
    (hd : 0 ≤ d) (hsq : sqDist a b = d ^ 2) : dist (point a) (point b) = (d : ℝ) := by
  have hs : dist (point a) (point b) ^ 2 = (d : ℝ) ^ 2 := by
    rw [dist_sq, sqDist_cast, hsq, Int.cast_pow]
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [dist_nonneg (x := point a) (y := point b)]

/-- Every collinear triple has zero area determinant. -/
theorem areaDet_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    areaDet (coords a) (coords b) (coords c) = 0 := by
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨r, rfl⟩ := hv a (by simp)
  obtain ⟨s, rfl⟩ := hv b (by simp)
  obtain ⟨t, rfl⟩ := hv c (by simp)
  simp only [areaDet, coords, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The equation of a Euclidean sphere, expressed by the two coordinates. -/
theorem normSq_eq_of_dist_eq {p center : ℝ²} {r : ℝ} (h : dist p center = r) :
    normSq (coords p) = 2 * center 0 * p 0 + 2 * center 1 * p 1 +
      (r ^ 2 - center 0 ^ 2 - center 1 ^ 2) := by
  have hs := congrArg (fun x : ℝ => x ^ 2) h
  rw [dist_sq] at hs
  dsimp [sqDist, coords] at hs
  dsimp [normSq, coords]
  nlinarith [hs]

/-- Every cospherical quadruple has zero circle determinant. -/
theorem circleDet_eq_zero_of_cospherical {a b c d : ℝ²}
    (h : Cospherical ({a, b, c, d} : Set ℝ²)) :
    circleDet (coords a) (coords b) (coords c) (coords d) = 0 := by
  obtain ⟨center, r, hr⟩ := h
  have ha := normSq_eq_of_dist_eq (hr a (by simp))
  have hb := normSq_eq_of_dist_eq (hr b (by simp))
  have hc := normSq_eq_of_dist_eq (hr c (by simp))
  have hd := normSq_eq_of_dist_eq (hr d (by simp))
  unfold circleDet
  rw [ha, hb, hc, hd]
  dsimp [areaDet, coords]
  ring

/-- An integer determinant certificate rules out collinearity. -/
theorem not_collinear_of_areaDet_ne_zero {a b c : ℤ × ℤ}
    (h : areaDet a b c ≠ 0) : ¬ Collinear ℝ ({point a, point b, point c} : Set ℝ²) := by
  intro hc
  have hz := areaDet_eq_zero_of_collinear hc
  rw [areaDet_cast] at hz
  apply h
  exact_mod_cast hz

/-- An integer determinant certificate rules out cosphericity. -/
theorem not_cospherical_of_circleDet_ne_zero {a b c d : ℤ × ℤ}
    (h : circleDet a b c d ≠ 0) :
    ¬ Cospherical ({point a, point b, point c, point d} : Set ℝ²) := by
  intro hc
  have hz := circleDet_eq_zero_of_cospherical hc
  rw [circleDet_cast] at hz
  apply h
  exact_mod_cast hz

/-- A reusable, entirely integer-arithmetic certificate for a configuration.
The determinant conditions quantify over ordered distinct indices, so no
unverified sorting or permutation argument is needed. -/
structure Certificate {ι : Type*} (p : ι → ℤ × ℤ) : Prop where
  injective : Function.Injective p
  distances : ∀ i j, ∃ d : ℤ, 0 ≤ d ∧ sqDist (p i) (p j) = d ^ 2
  triangles : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → areaDet (p i) (p j) (p k) ≠ 0
  circles : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    circleDet (p i) (p j) (p k) (p l) ≠ 0

namespace Certificate

variable {ι : Type*} {p : ι → ℤ × ℤ} (h : Certificate p)

include h

theorem nonTrilinear : NonTrilinear (Set.range fun i => point (p i)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
  apply not_collinear_of_areaDet_ne_zero
  exact h.triangles i j k (ne_of_apply_ne (fun i => point (p i)) hij) (ne_of_apply_ne (fun i => point (p i)) hjk) (ne_of_apply_ne (fun i => point (p i)) hik)

theorem noFourCospherical : ∀ Q : Set ℝ²,
    Q ⊆ Set.range (fun i => point (p i)) ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQ, hQn⟩
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hQn
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hQ
  rcases hQ with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, rfl⟩⟩
  apply not_cospherical_of_circleDet_ne_zero
  exact h.circles i j k l (ne_of_apply_ne (fun i => point (p i)) hab) (ne_of_apply_ne (fun i => point (p i)) hac)
    (ne_of_apply_ne (fun i => point (p i)) had) (ne_of_apply_ne (fun i => point (p i)) hbc) (ne_of_apply_ne (fun i => point (p i)) hbd) (ne_of_apply_ne (fun i => point (p i)) hcd)

theorem integralDistances :
    (Set.range fun i => point (p i)).Pairwise fun a b => dist a b ∈ Set.range Int.cast := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  obtain ⟨d, hd, hsq⟩ := h.distances i j
  exact ⟨d, (dist_eq_of_sqDist hd hsq).symm⟩

/-- Any finite coordinate certificate supplies the exact specified predicate. -/
theorem realizes [Finite ι] : Erdos213For (Nat.card ι) := by
  refine ⟨Set.range (fun i => point (p i)), Set.finite_range _, ?_,
    h.nonTrilinear, h.noFourCospherical, h.integralDistances⟩
  exact Set.ncard_range_of_injective (point_injective.comp h.injective)

end Certificate
end CoordinateCertificate

open CoordinateCertificate

/-- The seven integer-coordinate points used in this finite proof. -/
def sevenCoords : Fin 7 → ℤ × ℤ :=
  ![(0, 0), (374400, -2230800), (1081600, -1488240), (-453024, -1630200),
    (426725, -1630200), (569088, -1291680), (-439040, -1308720)]

/-- Exact nonnegative integer distances; no floating-point computation is used. -/
def sevenDistances : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400;
     2262000, 0, 1025440, 1022424, 602875, 959088, 1229600;
     1839760, 1025440, 0, 1541176, 670085, 548912, 1531200;
     1691976, 1022424, 1541176, 0, 879749, 1076712, 321784;
     1685125, 602875, 670085, 879749, 0, 367237, 923525;
     1411488, 959088, 548912, 1076712, 367237, 0, 1008272;
     1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sevenCoords_injective : Function.Injective sevenCoords := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem seven_distances_certificate : ∀ i j : Fin 7,
    (0 : ℤ) ≤ sevenDistances i j ∧ sqDist (sevenCoords i) (sevenCoords j) = sevenDistances i j ^ 2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem seven_triangles_certificate : ∀ i j k : Fin 7,
    i ≠ j → j ≠ k → i ≠ k → areaDet (sevenCoords i) (sevenCoords j) (sevenCoords k) ≠ 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem seven_circles_certificate : ∀ i j k l : Fin 7,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (sevenCoords i) (sevenCoords j) (sevenCoords k) (sevenCoords l) ≠ 0 := by
  decide

/-- All computational certificates are proved by ordinary kernel reduction. -/
theorem sevenCertificate : Certificate sevenCoords where
  injective := sevenCoords_injective
  distances := fun i j => ⟨sevenDistances i j, seven_distances_certificate i j⟩
  triangles := seven_triangles_certificate
  circles := seven_circles_certificate

/-- The actual seven-point set in Euclidean space. -/
def sevenPoints : Set ℝ² := Set.range fun i => point (sevenCoords i)

/-- The distance table is the exact Euclidean distance table, including the diagonal. -/
theorem seven_dist (i j : Fin 7) :
    dist (point (sevenCoords i)) (point (sevenCoords j)) = (sevenDistances i j : ℝ) :=
  dist_eq_of_sqDist (seven_distances_certificate i j).1 (seven_distances_certificate i j).2

theorem sevenPoints_finite : sevenPoints.Finite := Set.finite_range _

theorem sevenPoints_ncard : sevenPoints.ncard = 7 := by
  simpa [sevenPoints, Function.comp_def] using
    Set.ncard_range_of_injective (point_injective.comp sevenCoords_injective)

theorem sevenPoints_nonTrilinear : NonTrilinear sevenPoints := sevenCertificate.nonTrilinear

theorem sevenPoints_noFourCospherical :
    ∀ Q : Set ℝ², Q ⊆ sevenPoints ∧ Q.ncard = 4 → ¬ Cospherical Q :=
  sevenCertificate.noFourCospherical

theorem sevenPoints_integralDistances :
    sevenPoints.Pairwise fun a b => dist a b ∈ Set.range Int.cast :=
  sevenCertificate.integralDistances

/-- The full specification is realized by the displayed seven-point set. -/
theorem erdos213For_seven : Erdos213For 7 :=
  ⟨sevenPoints, sevenPoints_finite, sevenPoints_ncard, sevenPoints_nonTrilinear,
    sevenPoints_noFourCospherical, sevenPoints_integralDistances⟩

/-- The specified property is hereditary: take a subset of the desired cardinality. -/
theorem erdos213For_downward {m n : ℕ} (hmn : m ≤ n) (h : Erdos213For n) :
    Erdos213For m := by
  obtain ⟨S, hSf, hSn, hS3, hS4, hSd⟩ := h
  obtain ⟨T, hTS, hTn⟩ := Set.exists_subset_card_eq (hSn ▸ hmn)
  refine ⟨T, hSf.subset hTS, hTn, hS3.mono hTS, ?_, hSd.mono hTS⟩
  intro Q hQ
  exact hS4 Q ⟨hQ.1.trans hTS, hQ.2⟩

/-- The finite-case conclusion, including `n = 0, 1, 2, 3`.
This makes no assertion for `n > 7`. -/
theorem erdos213For_le_seven : ∀ n : ℕ, n ≤ 7 → Erdos213For n := by
  intro n hn
  exact erdos213For_downward hn erdos213For_seven

end Erdos213Finite
