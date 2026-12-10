import FormalConjecturesUtil

/-!
# A seven-point integral-distance set in strict general position

This is the Kreisel–Kurz seven-point example (arXiv:0804.1303), scaled by
2227 to clear the denominators.  The coordinates are `(x i, y i * √2002)`.
The distance matrix below is the unscaled one; the actual distances are
2227 times its entries.

All finite certificates are proved by ordinary kernel-checked `decide`.
The geometric implications are proved separately over `ℝ`.  In particular,
this file proves only the seven-point example and its subsets, not the
universal assertion in Erdős problem 213.  It does not import `Submission.Spec`.
-/

open EuclideanGeometry

namespace Erdos213Aux

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The usual three-by-three determinant, written as a polynomial. -/
def det3 {R : Type*} [CommRing R] (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Squared Euclidean norm in two coordinates. -/
def normSq (p : ℝ²) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- The circle determinant after subtracting the first point's row.
It is the determinant with columns `x`, `y`, `x² + y²`, and `1`, up to sign. -/
def circleDet (a b c d : ℝ²) : ℝ :=
  det3 (b 0 - a 0) (b 1 - a 1) (normSq b - normSq a)
    (c 0 - a 0) (c 1 - a 1) (normSq c - normSq a)
    (d 0 - a 0) (d 1 - a 1) (normSq d - normSq a)

lemma sqdist (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Collinearity forces the two-dimensional area determinant to vanish. -/
lemma collinear_det {a b c : ℝ²} (h : Collinear ℝ {a, b, c}) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  have hr0 := congrArg (fun p : ℝ² => p 0) hr
  have hr1 := congrArg (fun p : ℝ² => p 1) hr
  have hs0 := congrArg (fun p : ℝ² => p 0) hs
  have hs1 := congrArg (fun p : ℝ² => p 1) hs
  simp at hr0 hr1 hs0 hs1
  rw [hr0, hr1, hs0, hs1]
  ring

/-- Four points on a common circle have zero circle determinant. -/
lemma cospherical_det {S : Set ℝ²} (h : Cospherical S) {a b c d : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    circleDet a b c d = 0 := by
  obtain ⟨p, r, hp⟩ := h
  have hA := congrArg (· ^ 2) (hp a ha)
  have hB := congrArg (· ^ 2) (hp b hb)
  have hC := congrArg (· ^ 2) (hp c hc)
  have hD := congrArg (· ^ 2) (hp d hd)
  simp only [sqdist] at hA hB hC hD
  have hBA : normSq b - normSq a =
      2 * p 0 * (b 0 - a 0) + 2 * p 1 * (b 1 - a 1) := by
    dsimp [normSq]
    nlinarith [hA, hB]
  have hCA : normSq c - normSq a =
      2 * p 0 * (c 0 - a 0) + 2 * p 1 * (c 1 - a 1) := by
    dsimp [normSq]
    nlinarith [hA, hC]
  have hDA : normSq d - normSq a =
      2 * p 0 * (d 0 - a 0) + 2 * p 1 * (d 1 - a 1) := by
    dsimp [normSq]
    nlinarith [hA, hD]
  rw [circleDet, hBA, hCA, hDA]
  unfold det3
  ring

/-- First coordinates, after multiplication by 2227. -/
def x : Fin 7 → ℤ :=
  ![0, 49595290, 26127018, 32142553, 17615968, 7344908, 19079044]

/-- Coefficients of `√2002` in the second coordinates, after scaling by 2227. -/
def y : Fin 7 → ℤ := ![0, 0, 932064, 411864, 238464, 411864, -54168]

/-- The published, unscaled distance matrix. -/
def distanceMatrix : Fin 7 → Fin 7 → ℤ :=
  ![![0, 22270, 22098, 16637, 9248, 8908, 8636],
    ![22270, 0, 21488, 11397, 15138, 20698, 13746],
    ![22098, 21488, 0, 10795, 14450, 13430, 20066],
    ![16637, 11397, 10795, 0, 7395, 11135, 11049],
    ![9248, 15138, 14450, 7395, 0, 5780, 5916],
    ![8908, 20698, 13430, 11135, 5780, 0, 10744],
    ![8636, 13746, 20066, 11049, 5916, 10744, 0]]

/-- Integer squared norms, with the factor 2002 accounting for the radical. -/
def integerNormSq (i : Fin 7) : ℤ := x i ^ 2 + 2002 * y i ^ 2

/-- Integer area determinant, before the common factor `√2002`. -/
def integerArea (i j k : Fin 7) : ℤ :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

/-- Integer circle determinant, before the common factor `√2002`. -/
def integerCircle (i j k l : Fin 7) : ℤ :=
  det3 (x j - x i) (y j - y i) (integerNormSq j - integerNormSq i)
    (x k - x i) (y k - y i) (integerNormSq k - integerNormSq i)
    (x l - x i) (y l - y i) (integerNormSq l - integerNormSq i)

lemma x_injective : Function.Injective x := by decide

lemma distanceMatrix_nonneg : ∀ i j, 0 ≤ distanceMatrix i j := by decide

/-- Checks all 21 distances (as well as their reversals and the diagonal). -/
lemma distance_certificate : ∀ i j,
    (x i - x j) ^ 2 + 2002 * (y i - y j) ^ 2 =
      (2227 * distanceMatrix i j) ^ 2 := by decide

/-- Checks the 35 unordered triples, represented by increasing indices. -/
lemma area_certificate : ∀ i j k, i < j → j < k → integerArea i j k ≠ 0 := by
  decide

/-- Checks the 35 unordered quadruples, represented by increasing indices. -/
lemma circle_certificate : ∀ i j k l,
    i < j → j < k → k < l → integerCircle i j k l ≠ 0 := by
  decide

noncomputable section

/-- The seven points of the scaled published configuration. -/
def point (i : Fin 7) : ℝ² := !₂[(x i : ℝ), (y i : ℝ) * Real.sqrt 2002]

/-- Our explicit seven-element witness. -/
def sevenPoints : Set ℝ² := Set.range point

lemma sqrt2002_sq : Real.sqrt 2002 ^ 2 = 2002 := Real.sq_sqrt (by norm_num)

lemma sqrt2002_ne_zero : Real.sqrt 2002 ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.2 (by norm_num))

lemma point_injective : Function.Injective point := by
  intro i j h
  apply x_injective
  have hx : (x i : ℝ) = (x j : ℝ) := congrArg (fun p : ℝ² => p 0) h
  exact_mod_cast hx

lemma point_area (i j k : Fin 7) :
    (point j 0 - point i 0) * (point k 1 - point i 1) -
      (point j 1 - point i 1) * (point k 0 - point i 0) =
      (integerArea i j k : ℝ) * Real.sqrt 2002 := by
  simp [point, integerArea]
  ring

lemma point_circle (i j k l : Fin 7) :
    circleDet (point i) (point j) (point k) (point l) =
      (integerCircle i j k l : ℝ) * Real.sqrt 2002 := by
  simp [circleDet, point, normSq, mul_pow, integerCircle, integerNormSq, det3]
  ring

/-- Every distance is exactly the claimed nonnegative integer. -/
lemma point_distance (i j : Fin 7) :
    dist (point i) (point j) = ((2227 * distanceMatrix i j : ℤ) : ℝ) := by
  have hsq : dist (point i) (point j) ^ 2 =
      (((2227 * distanceMatrix i j : ℤ) : ℝ)) ^ 2 := by
    calc
      dist (point i) (point j) ^ 2 =
          (((x i - x j) ^ 2 + 2002 * (y i - y j) ^ 2 : ℤ) : ℝ) := by
        rw [sqdist]
        simp [point, ← sub_mul, mul_pow]
        ring
      _ = (((2227 * distanceMatrix i j : ℤ) : ℝ)) ^ 2 := by
        rw [distance_certificate]
        norm_cast
  have hn : (0 : ℝ) ≤ ((2227 * distanceMatrix i j : ℤ) : ℝ) := by
    exact_mod_cast mul_nonneg (by norm_num : (0 : ℤ) ≤ 2227) (distanceMatrix_nonneg i j)
  nlinarith [dist_nonneg (x := point i) (y := point j)]

/-- A finite subset of an injectively indexed family can be enumerated in
increasing index order.  Only membership, rather than a choice of ordering
on the ambient point space, is needed for the determinant certificates. -/
lemma ordered_indices {α : Type*} {n k : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) {Q : Set α} (hQ : Q ⊆ Set.range f)
    (hcard : Q.ncard = k) :
    ∃ e : Fin k ↪o Fin n, ∀ i, f (e i) ∈ Q := by
  classical
  let t : Finset (Fin n) := (f ⁻¹' Q).toFinset
  have ht : t.card = k := by
    rw [← Set.ncard_eq_toFinset_card']
    rw [Set.ncard_preimage_of_injective_subset_range hf hQ, hcard]
  refine ⟨t.orderEmbOfFin ht, ?_⟩
  intro i
  have hm := t.orderEmbOfFin_mem ht i
  simpa only [t, Set.mem_toFinset, Set.mem_preimage] using hm

lemma sevenPoints_finite : sevenPoints.Finite := Set.finite_range point

lemma sevenPoints_ncard : sevenPoints.ncard = 7 := by
  rw [sevenPoints, Set.ncard_range_of_injective point_injective]
  simp

/-- No increasing triple of the indexed points is collinear. -/
lemma point_noncollinear {i j k : Fin 7} (hij : i < j) (hjk : j < k) :
    ¬ Collinear ℝ {point i, point j, point k} := by
  intro h
  have hd := collinear_det h
  rw [point_area] at hd
  have hn : (integerArea i j k : ℝ) ≠ 0 := by
    exact_mod_cast area_certificate i j k hij hjk
  exact (mul_ne_zero hn sqrt2002_ne_zero) hd

/-- The circle determinant does not vanish on an increasing quadruple. -/
lemma point_circle_ne_zero {i j k l : Fin 7}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    circleDet (point i) (point j) (point k) (point l) ≠ 0 := by
  rw [point_circle]
  apply mul_ne_zero _ sqrt2002_ne_zero
  exact_mod_cast circle_certificate i j k l hij hjk hkl

lemma sevenPoints_nontrilinear : NonTrilinear sevenPoints := by
  intro a ha b hb c hc hab hbc hac hcol
  have hsub : ({a, b, c} : Set ℝ²) ⊆ sevenPoints := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Set ℝ²).ncard = 3 := by
    simp [Set.ncard_insert_of_notMem, hab, hbc, hac]
  obtain ⟨e, he⟩ := ordered_indices point_injective hsub hcard
  apply point_noncollinear (e.strictMono (by decide : (0 : Fin 3) < 1))
    (e.strictMono (by decide : (1 : Fin 3) < 2))
  apply hcol.subset
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact he 0
  · exact he 1
  · exact he 2

lemma sevenPoints_no_four_cospherical (Q : Set ℝ²)
    (hQ : Q ⊆ sevenPoints ∧ Q.ncard = 4) : ¬ Cospherical Q := by
  intro hcos
  obtain ⟨e, he⟩ := ordered_indices point_injective hQ.1 hQ.2
  have hd := cospherical_det hcos (he 0) (he 1) (he 2) (he 3)
  exact point_circle_ne_zero
    (e.strictMono (by decide : (0 : Fin 4) < 1))
    (e.strictMono (by decide : (1 : Fin 4) < 2))
    (e.strictMono (by decide : (2 : Fin 4) < 3)) hd

lemma sevenPoints_integer_distances :
    sevenPoints.Pairwise (fun p q => dist p q ∈ Set.range Int.cast) := by
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ _
  exact ⟨2227 * distanceMatrix i j, (point_distance i j).symm⟩

/-- The published seven-point integral-distance example in strict general position.
This is an existential auxiliary result, independent of the open universal problem. -/
theorem seven_point_example :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = 7 ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun p q => dist p q ∈ Set.range Int.cast) := by
  exact ⟨sevenPoints, sevenPoints_finite, sevenPoints_ncard,
    sevenPoints_nontrilinear, sevenPoints_no_four_cospherical,
    sevenPoints_integer_distances⟩

/-- Every cardinality at most seven is realized by a subset of the same witness. -/
theorem seven_point_subset (n : ℕ) (hn : n ≤ 7) :
    ∃ S : Set ℝ², S ⊆ sevenPoints ∧ S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun p q => dist p q ∈ Set.range Int.cast) := by
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_card_eq (s := sevenPoints)
    (by simpa only [sevenPoints_ncard] using hn)
  refine ⟨S, hS, sevenPoints_finite.subset hS, hcard,
    sevenPoints_nontrilinear.mono hS, ?_, sevenPoints_integer_distances.mono hS⟩
  intro Q hQ
  exact sevenPoints_no_four_cospherical Q ⟨hQ.1.trans hS, hQ.2⟩

/-- The same conclusion as `seven_point_example`, for any `n ≤ 7`. -/
theorem integral_distance_example_of_le_seven (n : ℕ) (hn : n ≤ 7) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun p q => dist p q ∈ Set.range Int.cast) := by
  obtain ⟨S, _, hS⟩ := seven_point_subset n hn
  exact ⟨S, hS⟩

end

end Erdos213Aux
