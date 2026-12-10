import FormalConjecturesUtil

/-!
# A verified seven-point checkpoint

The only unconditional point-configuration existence assertion proved here is
the seven-point case. The coordinates and distance matrix are the
characteristic-1 example in arXiv:1312.2318, Section 2.

The geometric part is separated from the finite integer certificate.  Triangle
checks use a 2-by-2 determinant.  Circle checks use the expansion of the
4-by-4 determinant with rows `[1, x, y, x^2 + y^2]`.
-/

namespace Seven213

open EuclideanGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The signed doubled area of three points, in coordinate form. -/
def areaDet {ι R : Type*} [CommRing R] (x y : ι → R) (i j k : ι) : R :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

lemma areaDet_eq_det_two {ι R : Type*} [CommRing R]
    (x y : ι → R) (i j k : ι) :
    areaDet x y i j k = Matrix.det !![
      x j - x i, y j - y i;
      x k - x i, y k - y i] := by
  simp [areaDet]

/-- The circle determinant, after subtracting its first row from the other rows. -/
def circleDet {ι R : Type*} [CommRing R] (x y : ι → R) (i j k l : ι) : R :=
  let X a := x a - x i
  let Y a := y a - y i
  let N a := x a ^ 2 + y a ^ 2 - (x i ^ 2 + y i ^ 2)
  X j * (Y k * N l - N k * Y l) -
    Y j * (X k * N l - N k * X l) +
    N j * (X k * Y l - Y k * X l)

lemma circleDet_eq_det_four {ι R : Type*} [CommRing R]
    (x y : ι → R) (i j k l : ι) :
    circleDet x y i j k l = Matrix.det !![
      1, x i, y i, x i ^ 2 + y i ^ 2;
      1, x j, y j, x j ^ 2 + y j ^ 2;
      1, x k, y k, x k ^ 2 + y k ^ 2;
      1, x l, y l, x l ^ 2 + y l ^ 2] := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, circleDet,
    show (1 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (2 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (3 : Fin 4).succAbove (2 : Fin 3) = 2 from rfl]
  ring

lemma distance_squared (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

lemma collinear_areaDet_zero {p q r : Plane}
    (h : Collinear ℝ ({p, q, r} : Set Plane)) :
    areaDet (fun a : Plane => a 0) (fun a => a 1) p q r = 0 := by
  obtain ⟨v, hv⟩ :=
    (collinear_iff_of_mem (show p ∈ ({p, q, r} : Set Plane) by simp)).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  have ha0 := congrArg (fun u : Plane => u 0) ha
  have ha1 := congrArg (fun u : Plane => u 1) ha
  have hb0 := congrArg (fun u : Plane => u 0) hb
  have hb1 := congrArg (fun u : Plane => u 1) hb
  change q 0 = a * v 0 + p 0 at ha0
  change q 1 = a * v 1 + p 1 at ha1
  change r 0 = b * v 0 + p 0 at hb0
  change r 1 = b * v 1 + p 1 at hb1
  simp only [areaDet, ha0, ha1, hb0, hb1]
  ring

/-- Squared distance equations force the circle determinant to vanish. -/
lemma cospherical_circleDet_zero {p q r s : Plane}
    (h : Cospherical ({p, q, r, s} : Set Plane)) :
    circleDet (fun a : Plane => a 0) (fun a => a 1) p q r s = 0 := by
  obtain ⟨c, t, hc⟩ := h
  have hp := congrArg (fun z : ℝ => z ^ 2) (hc p (by simp))
  rw [distance_squared] at hp
  have hN (u : Plane) (hu : u ∈ ({p, q, r, s} : Set Plane)) :
      u 0 ^ 2 + u 1 ^ 2 - (p 0 ^ 2 + p 1 ^ 2) =
        2 * c 0 * (u 0 - p 0) + 2 * c 1 * (u 1 - p 1) := by
    have hu' := congrArg (fun z : ℝ => z ^ 2) (hc u hu)
    rw [distance_squared] at hu'
    nlinarith [hp]
  dsimp [circleDet]
  rw [hN q (by simp), hN r (by simp), hN s (by simp)]
  ring

/-- The same circle obstruction expressed as an actual 4-by-4 matrix determinant. -/
lemma cospherical_det_four_zero {p q r s : Plane}
    (h : Cospherical ({p, q, r, s} : Set Plane)) :
    Matrix.det !![
      1, p 0, p 1, p 0 ^ 2 + p 1 ^ 2;
      1, q 0, q 1, q 0 ^ 2 + q 1 ^ 2;
      1, r 0, r 1, r 0 ^ 2 + r 1 ^ 2;
      1, s 0, s 1, s 0 ^ 2 + s 1 ^ 2] = 0 := by
  rw [← circleDet_eq_det_four (fun a : Plane => a 0) (fun a => a 1) p q r s]
  exact cospherical_circleDet_zero h

/-- An ordered enumeration of a finite subset of an injective finite range. -/
lemma sorted_subset {n k : ℕ} {β : Type*} {f : Fin n → β}
    (hf : Function.Injective f) {S : Set β}
    (hS : S ⊆ Set.range f) (hcard : S.ncard = k) :
    ∃ e : Fin k ↪o Fin n, Set.range (f ∘ e) = S := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter (fun i => f i ∈ S)
  have himg : f '' (T : Set (Fin n)) = S := by
    ext b
    constructor
    · rintro ⟨i, hi, rfl⟩
      simpa [T] using hi
    · intro hb
      obtain ⟨i, rfl⟩ := hS hb
      exact ⟨i, by simpa [T] using hb, rfl⟩
  have hTcard : T.card = k := by
    calc
      T.card = (f '' (T : Set (Fin n))).ncard := by
        rw [Set.ncard_image_of_injective _ hf]
        simp
      _ = k := himg ▸ hcard
  refine ⟨T.orderEmbOfFin hTcard, ?_⟩
  rw [Set.range_comp, Finset.range_orderEmbOfFin]
  exact himg

/-- Embed integer coordinates into the Euclidean plane. -/
noncomputable def intPoint {ι : Type*} (x y : ι → ℤ) (i : ι) : Plane :=
  !₂[(x i : ℝ), (y i : ℝ)]

lemma intPoint_injective {ι : Type*} {x y : ι → ℤ}
    (hxy : Function.Injective (fun i => (x i, y i))) :
    Function.Injective (intPoint x y) := by
  intro i j h
  apply hxy
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  change (x i : ℝ) = (x j : ℝ) at h0
  change (y i : ℝ) = (y j : ℝ) at h1
  apply Prod.ext
  · exact_mod_cast h0
  · exact_mod_cast h1

lemma collinear_intPoint_areaDet_zero {ι : Type*} {x y : ι → ℤ} {i j k : ι}
    (h : Collinear ℝ ({intPoint x y i, intPoint x y j, intPoint x y k} : Set Plane)) :
    areaDet x y i j k = 0 := by
  have hz : ((areaDet x y i j k : ℤ) : ℝ) = 0 := by
    simpa [areaDet, intPoint] using collinear_areaDet_zero h
  exact_mod_cast hz

lemma cospherical_intPoint_circleDet_zero {ι : Type*} {x y : ι → ℤ} {i j k l : ι}
    (h : Cospherical
      ({intPoint x y i, intPoint x y j, intPoint x y k, intPoint x y l} : Set Plane)) :
    circleDet x y i j k l = 0 := by
  have hz : ((circleDet x y i j k l : ℤ) : ℝ) = 0 := by
    simpa [circleDet, intPoint] using cospherical_circleDet_zero h
  exact_mod_cast hz

lemma integral_distance_of_squared {ι : Type*} {x y : ι → ℤ}
    {i j : ι} {d : ℕ}
    (hsq : (x i - x j) ^ 2 + (y i - y j) ^ 2 = (d : ℤ) ^ 2) :
    dist (intPoint x y i) (intPoint x y j) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  have hs : dist (intPoint x y i) (intPoint x y j) ^ 2 = (d : ℝ) ^ 2 := by
    rw [distance_squared]
    change ((x i : ℝ) - x j) ^ 2 + ((y i : ℝ) - y j) ^ 2 = (d : ℝ) ^ 2
    exact_mod_cast hsq
  have hd : dist (intPoint x y i) (intPoint x y j) = (d : ℝ) :=
    (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg d)).mp hs
  exact ⟨(d : ℤ), by simpa using hd.symm⟩

/-- All the hypotheses of the geometric realization theorem are finite integer
checks. Only increasing triples and quadruples need be checked. -/
structure IntegerCertificate {n : ℕ} (x y : Fin n → ℤ)
    (d : Fin n → Fin n → ℕ) : Prop where
  injective_coordinates : Function.Injective (fun i => (x i, y i))
  squared_distances : ∀ i j, (x i - x j) ^ 2 + (y i - y j) ^ 2 = (d i j : ℤ) ^ 2
  area_ne_zero : ∀ i j k, i < j → j < k → areaDet x y i j k ≠ 0
  circle_ne_zero : ∀ i j k l, i < j → j < k → k < l → circleDet x y i j k l ≠ 0

/-- A reusable, conditional certificate theorem; it makes no assertion that
certificates exist for any other cardinality. -/
theorem IntegerCertificate.realize {n : ℕ} {x y : Fin n → ℤ}
    {d : Fin n → Fin n → ℕ} (h : IntegerCertificate x y d) :
    (Set.range (intPoint x y)).Finite ∧
    (Set.range (intPoint x y)).ncard = n ∧
    NonTrilinear (Set.range (intPoint x y)) ∧
    (∀ Q : Set Plane, Q ⊆ Set.range (intPoint x y) ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (Set.range (intPoint x y)).Pairwise
      (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  have hi : Function.Injective (intPoint x y) := intPoint_injective h.injective_coordinates
  refine ⟨Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · simpa using Set.ncard_range_of_injective hi
  · apply (Set.triplewise_set_pred_iff (P := fun T : Set Plane => ¬ Collinear ℝ T)).mpr
    intro T hT hcard hc
    obtain ⟨e, he⟩ := sorted_subset hi hT hcard
    have hemem (a : Fin 3) : intPoint x y (e a) ∈ T := by
      rw [← he]
      exact ⟨a, rfl⟩
    have hsub : ({intPoint x y (e 0), intPoint x y (e 1), intPoint x y (e 2)} :
        Set Plane) ⊆ T := by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hemem 0, hemem 1, hemem 2⟩
    exact h.area_ne_zero (e 0) (e 1) (e 2)
      (e.strictMono (by decide)) (e.strictMono (by decide))
      (collinear_intPoint_areaDet_zero (Collinear.subset hsub hc))
  · intro Q hQ hc
    obtain ⟨e, he⟩ := sorted_subset hi hQ.1 hQ.2
    have hemem (a : Fin 4) : intPoint x y (e a) ∈ Q := by
      rw [← he]
      exact ⟨a, rfl⟩
    have hsub : ({intPoint x y (e 0), intPoint x y (e 1),
        intPoint x y (e 2), intPoint x y (e 3)} : Set Plane) ⊆ Q := by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hemem 0, hemem 1, hemem 2, hemem 3⟩
    exact h.circle_ne_zero (e 0) (e 1) (e 2) (e 3)
      (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide))
      (cospherical_intPoint_circleDet_zero (Cospherical.subset hsub hc))
  · rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ _
    exact integral_distance_of_squared (h.squared_distances i j)

/- The seven-point integer certificate. -/

/-- Horizontal coordinates of the characteristic-1 seven-point example. -/
def sevenX : Fin 7 → ℤ :=
  ![0, 374400, 1081600, -453024, 426725, 569088, -439040]

/-- Vertical coordinates, in the same order as `sevenX`. -/
def sevenY : Fin 7 → ℤ :=
  ![0, -2230800, -1488240, -1630200, -1630200, -1291680, -1308720]

/-- The exact distance matrix. -/
def sevenDistance : Fin 7 → Fin 7 → ℕ :=
  ![![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
    ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
    ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
    ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
    ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
    ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
    ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

/-- Kernel-reduced finite computations: 49 squared-distance equations,
35 increasing triples, and 35 increasing quadruples. -/
theorem seven_certificate : IntegerCertificate sevenX sevenY sevenDistance where
  injective_coordinates := by decide
  squared_distances := by decide
  area_ne_zero := by decide
  circle_ne_zero := by decide

/-- The requested raw existential predicate, for cardinality seven only. -/
theorem seven :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      S.Finite ∧ S.ncard = 7 ∧ EuclideanGeometry.NonTrilinear S ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)),
        Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
      S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  exact ⟨Set.range (intPoint sevenX sevenY), seven_certificate.realize⟩


end Seven213
