import Submission.Certificate

/-!
# Exact arithmetic normalization of integral-distance configurations

This file proves the converse to the certificate construction in
`Submission.Certificate`. For `n ≥ 3`, `ExistsConfiguration n` is equivalent to
existence of an `ExactCertificate` with a positive rational radicand. It does not
assert existence of configurations at any previously unknown cardinality, and
it does not import `Submission.Spec`.

The main geometric lemma, `exists_rational_normalization`, applies even to an
infinite indexed family: given three noncollinear anchors and natural-valued
pairwise distances, an affine isometry realizes all points as `(x, y * sqrt D)`
with rational `x,y,D` and `D > 0`. Translation and an orthogonal coordinate change
put the first two anchors on the horizontal axis. The distance equations make
all abscissae rational; polarization against the third anchor makes all
ordinates rational multiples of its ordinate.

The converse area and circle-determinant tests transfer nondegeneracy to the
rational coordinates. All arguments are exact; there are no numerical checks,
additional axioms, or unproved lemmas.
-/

namespace Erdos213Certificate
open EuclideanGeometry

/-- The ordinary coordinate determinant detects collinearity in the real plane. -/
theorem collinear_of_area_eq_zero {p q r : Plane}
    (h : (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1) = 0) :
    Collinear ℝ {p, q, r} := by
  by_cases hpq : p = q
  · subst q
    simpa using collinear_pair ℝ p r
  have hv : ∃ t : ℝ, r = t • (q - p) + p := by
    by_cases hx : q 0 - p 0 = 0
    · have hy : q 1 - p 1 ≠ 0 := by
        intro hy
        apply hpq
        ext i
        fin_cases i <;> dsimp <;> linarith
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i
      fin_cases i
      · change r 0 = (r 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0
        rw [hx, mul_zero, zero_add]
        have : (r 0 - p 0) * (q 1 - p 1) = 0 := by simpa only [hx, zero_mul, zero_sub, neg_eq_zero] using h
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hy)
      · change r 1 = (r 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1
        field_simp
        ring
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i
      fin_cases i
      · change r 0 = (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0
        field_simp
        ring
      · change r 1 = (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1
        field_simp
        nlinarith [h]
  obtain ⟨t, ht⟩ := hv
  apply (collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set Plane))).2
  refine ⟨q - p, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨t, ht⟩

/-- Zero rational area implies collinearity of the realized points. -/
theorem collinear_point_of_area_eq_zero (D : ℚ) (p q r : RationalPoint)
    (h : area p q r = 0) : Collinear ℝ {point D p, point D q, point D r} := by
  apply collinear_of_area_eq_zero
  have hc : (area p q r : ℝ) = 0 := by exact_mod_cast h
  simp only [point_zero, point_one]
  calc
    _ = (area p q r : ℝ) * Real.sqrt (D : ℝ) := by
      simp only [area, Rat.cast_sub, Rat.cast_mul]
      ring
    _ = 0 := by rw [hc, zero_mul]

/-- When the first three points are noncollinear, a vanishing circle determinant
makes the squared norm affine-linear on the four points. -/
theorem exists_circle_coefficients {D : ℚ} {p q r s : RationalPoint}
    (ha : area p q r ≠ 0) (hc : circleDet D p q r s = 0) :
    ∃ A B C : ℚ, ∀ t ∈ ({p, q, r, s} : Set RationalPoint),
      squaredNorm D t = A * t.1 + B * t.2 + C := by
  let A := ((squaredNorm D q - squaredNorm D p) * (r.2 - p.2) -
    (squaredNorm D r - squaredNorm D p) * (q.2 - p.2)) / area p q r
  let B := ((q.1 - p.1) * (squaredNorm D r - squaredNorm D p) -
    (r.1 - p.1) * (squaredNorm D q - squaredNorm D p)) / area p q r
  let C := squaredNorm D p - A * p.1 - B * p.2
  refine ⟨A, B, C, ?_⟩
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · dsimp [C]; ring
  · dsimp [A, B, C]
    field_simp
    simp only [area]
    ring
  · dsimp [A, B, C]
    field_simp
    simp only [area]
    ring
  · dsimp [A, B, C]
    field_simp
    simp only [area, circleDet] at *
    linear_combination hc

/-- The converse circle test, with the necessary noncollinearity hypothesis. -/
theorem cospherical_of_circleDet_eq_zero {D : ℚ} (hD : 0 < D)
    {p q r s : RationalPoint} (ha : area p q r ≠ 0)
    (hc : circleDet D p q r s = 0) :
    Cospherical {point D p, point D q, point D r, point D s} := by
  obtain ⟨A, B, C, habc⟩ := exists_circle_coefficients ha hc
  let c : Plane := WithLp.toLp 2 ![(A : ℝ) / 2, (B : ℝ) / (2 * Real.sqrt (D : ℝ))]
  have hs : Real.sqrt (D : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hD)
  have hdist : ∀ t ∈ ({p, q, r, s} : Set RationalPoint),
      dist (point D t) c ^ 2 = (C : ℝ) + (c 0) ^ 2 + (c 1) ^ 2 := by
    intro t ht
    rw [dist_point_sq hD.le, habc t ht]
    simp only [Rat.cast_add, Rat.cast_mul]
    change _ - 2 * (t.1 : ℝ) * ((A : ℝ) / 2) -
      2 * (t.2 : ℝ) * Real.sqrt (D : ℝ) * ((B : ℝ) / (2 * Real.sqrt (D : ℝ))) +
      ((A : ℝ) / 2) ^ 2 + ((B : ℝ) / (2 * Real.sqrt (D : ℝ))) ^ 2 =
      (C : ℝ) + ((A : ℝ) / 2) ^ 2 + ((B : ℝ) / (2 * Real.sqrt (D : ℝ))) ^ 2
    field_simp
    ring
  refine ⟨c, dist (point D p) c, ?_⟩
  intro z hz
  have heq (t : RationalPoint) (ht : t ∈ ({p, q, r, s} : Set RationalPoint)) :
      dist (point D t) c = dist (point D p) c := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hdist t ht, hdist p (by simp)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> apply heq <;> simp

namespace Normalization

/-- Coordinate formula for squared Euclidean distance in the plane. -/
theorem plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The affine map with origin `o` and columns `v,w`. -/
noncomputable def frame (o v w : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun x := o + x 0 • v + x 1 • w
  linear := {
    toFun x := x 0 • v + x 1 • w
    map_add' := by
      intro x y
      ext k
      change (x 0 + y 0) * v k + (x 1 + y 1) * w k =
        (x 0 * v k + x 1 * w k) + (y 0 * v k + y 1 * w k)
      ring
    map_smul' := by
      intro a x
      ext k
      change (a * x 0) * v k + (a * x 1) * w k = a * (x 0 * v k + x 1 * w k)
      ring }
  map_vadd' := by
    intro x y
    ext k
    change o k + (y 0 + x 0) * v k + (y 1 + x 1) * w k =
      (y 0 * v k + y 1 * w k) + (o k + x 0 * v k + x 1 * w k)
    ring

@[simp] theorem frame_apply (o v w x : Plane) (k : Fin 2) :
    frame o v w x k = o k + x 0 * v k + x 1 * w k := rfl

/-- Orthogonal unit columns give an isometry. -/
theorem frame_isometry (o v w : Plane)
    (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (hw : w 0 ^ 2 + w 1 ^ 2 = 1)
    (hvw : v 0 * w 0 + v 1 * w 1 = 0) : Isometry (frame o v w) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [plane_dist_sq, plane_dist_sq]
  simp only [frame_apply]
  calc
    _ = (x 0 - y 0) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
      (x 1 - y 1) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) +
      2 * (x 0 - y 0) * (x 1 - y 1) * (v 0 * w 0 + v 1 * w 1) := by ring
    _ = _ := by rw [hv, hw, hvw]; ring

/-- Affine maps preserve collinearity (used only in the forward direction). -/
theorem collinear_image (f : Plane →ᵃ[ℝ] Plane) {s : Set Plane} (hs : Collinear ℝ s) :
    Collinear ℝ (f '' s) := by
  obtain ⟨o, v, h⟩ := (collinear_iff_exists_forall_eq_smul_vadd s).mp hs
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨f o, f.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨t, rfl⟩ := h p hp
  exact ⟨t, by rw [f.map_vadd, f.linear.map_smul]⟩

/-- A quarter-turn of a vector. -/
noncomputable def perp (v : Plane) : Plane := WithLp.toLp 2 ![-v 1, v 0]

/-- Coordinates relative to a unit vector and its quarter-turn, based at `o`. -/
noncomputable def coordinates (o v p : Plane) : Plane :=
  WithLp.toLp 2 ![(p 0 - o 0) * v 0 + (p 1 - o 1) * v 1,
    -(p 0 - o 0) * v 1 + (p 1 - o 1) * v 0]

theorem frame_coordinates (o v p : Plane) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    frame o v (perp v) (coordinates o v p) = p := by
  ext k
  fin_cases k
  · change o 0 + ((p 0 - o 0) * v 0 + (p 1 - o 1) * v 1) * v 0 +
      (-(p 0 - o 0) * v 1 + (p 1 - o 1) * v 0) * (-v 1) = p 0
    calc
      _ = o 0 + (p 0 - o 0) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = p 0 := by rw [hv]; ring
  · change o 1 + ((p 0 - o 0) * v 0 + (p 1 - o 1) * v 1) * v 1 +
      (-(p 0 - o 0) * v 1 + (p 1 - o 1) * v 0) * v 0 = p 1
    calc
      _ = o 1 + (p 1 - o 1) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = p 1 := by rw [hv]; ring

/-- Once two anchors are at `(0,0)` and `(L,0)`, polarization makes all the
abscissae rational, and all ordinates rational multiples of the third ordinate.
The only remaining coordinate change is a possible reflection. -/
theorem rationalize {ι : Type*} (q : ι → Plane) (d : ι → ι → ℕ)
    (a b c : ι) (L : ℚ) (hL : L ≠ 0)
    (ha0 : q a 0 = 0) (ha1 : q a 1 = 0)
    (hb0 : q b 0 = (L : ℝ)) (hb1 : q b 1 = 0) (hc : q c 1 ≠ 0)
    (hd : ∀ i j, dist (q i) (q j) = (d i j : ℝ)) :
    ∃ (D : ℚ) (p : ι → RationalPoint), 0 < D ∧
      ∃ F : Plane →ᵃ[ℝ] Plane, Isometry F ∧ ∀ i, F (point D (p i)) = q i := by
  let N (i : ι) : ℚ := (d i a : ℚ) ^ 2
  let X (i : ι) : ℚ := (N i + L ^ 2 - (d i b : ℚ) ^ 2) / (2 * L)
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have hN (i : ι) : (N i : ℝ) = q i 0 ^ 2 + q i 1 ^ 2 := by
    calc
      _ = dist (q i) (q a) ^ 2 := by rw [hd]; simp [N]
      _ = _ := by rw [plane_dist_sq, ha0, ha1]; ring
  have hB (i : ι) : (d i b : ℝ) ^ 2 = (q i 0 - (L : ℝ)) ^ 2 + q i 1 ^ 2 := by
    rw [← hd, plane_dist_sq, hb0, hb1, sub_zero]
  have hX (i : ι) : (X i : ℝ) = q i 0 := by
    dsimp only [X]
    push_cast
    apply (div_eq_iff (mul_ne_zero (by norm_num) hLr)).2
    rw [hN]
    nlinarith [hB i]
  let D : ℚ := N c - X c ^ 2
  have hDr : (D : ℝ) = q c 1 ^ 2 := by
    simp only [D, Rat.cast_sub, Rat.cast_pow, hN, hX]
    ring
  have hD : 0 < D := by
    have : (0 : ℝ) < (D : ℝ) := by rw [hDr]; exact sq_pos_of_ne_zero hc
    exact_mod_cast this
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  let Y (i : ι) : ℚ := ((N i + N c - (d i c : ℚ) ^ 2) / 2 - X i * X c) / D
  have hY (i : ι) : (Y i : ℝ) * q c 1 = q i 1 := by
    apply mul_right_cancel₀ hc
    calc
      (Y i : ℝ) * q c 1 * q c 1 = (Y i : ℝ) * (D : ℝ) := by rw [hDr]; ring
      _ = ((N i : ℝ) + (N c : ℝ) - (d i c : ℝ) ^ 2) / 2 -
          (X i : ℝ) * (X c : ℝ) := by
        simp only [Y, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_pow,
          Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_mul, div_mul_cancel₀ _ hDne]
      _ = q i 1 * q c 1 := by
        rw [hN, hN, hX, hX]
        have hi := congrArg (fun t : ℝ => t ^ 2) (hd i c)
        rw [plane_dist_sq] at hi
        nlinarith [hi]
  let s : ℝ := q c 1 / Real.sqrt (D : ℝ)
  have hs0 : Real.sqrt (D : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hD)
  have hs : s ^ 2 = 1 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt (by exact_mod_cast hD.le), ← hDr, div_self hDne]
  let v : Plane := WithLp.toLp 2 ![1, 0]
  let w : Plane := WithLp.toLp 2 ![0, s]
  refine ⟨D, fun i => (X i, Y i), hD, frame 0 v w, ?_, ?_⟩
  · apply frame_isometry
    · norm_num [v]
    · simpa [w] using hs
    · simp [v, w]
  · intro i
    ext k
    fin_cases k
    · change 0 + (X i : ℝ) * 1 + ((Y i : ℝ) * Real.sqrt (D : ℝ)) * 0 = q i 0
      simpa using hX i
    · change 0 + (X i : ℝ) * 0 + ((Y i : ℝ) * Real.sqrt (D : ℝ)) * s = q i 1
      calc
        _ = (Y i : ℝ) * q c 1 := by dsimp only [s]; field_simp; ring
        _ = _ := hY i

end Normalization

/-- An integral-distance family containing a noncollinear triple admits rational
coordinates in one positive quadratic radicand, up to an affine isometry.
The index type need not be finite. -/
theorem exists_rational_normalization {ι : Type*} (f : ι → Plane) (d : ι → ι → ℕ)
    (hd : ∀ i j, dist (f i) (f j) = (d i j : ℝ))
    (a b c : ι) (habc : ¬ Collinear ℝ {f a, f b, f c}) :
    ∃ (D : ℚ) (p : ι → RationalPoint), 0 < D ∧
      ∃ F : Plane →ᵃ[ℝ] Plane, Isometry F ∧ ∀ i, F (point D (p i)) = f i := by
  have hab : f a ≠ f b := ne₁₂_of_not_collinear habc
  let L : ℚ := d b a
  have hdist : dist (f b) (f a) = (L : ℝ) := by simpa [L] using hd b a
  have hLr : (L : ℝ) ≠ 0 := by rw [← hdist]; exact dist_ne_zero.mpr hab.symm
  have hL : L ≠ 0 := by exact_mod_cast hLr
  let v : Plane := WithLp.toLp 2 ![(f b 0 - f a 0) / (L : ℝ),
    (f b 1 - f a 1) / (L : ℝ)]
  have hvsq : (f b 0 - f a 0) ^ 2 + (f b 1 - f a 1) ^ 2 = (L : ℝ) ^ 2 := by
    rw [← Normalization.plane_dist_sq, hdist]
  have hv : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    change ((f b 0 - f a 0) / (L : ℝ)) ^ 2 + ((f b 1 - f a 1) / (L : ℝ)) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, hvsq, div_self (pow_ne_zero _ hLr)]
  let F := Normalization.frame (f a) v (Normalization.perp v)
  have hF : Isometry F := by
    apply Normalization.frame_isometry _ _ _ hv
    · change (-v 1) ^ 2 + v 0 ^ 2 = 1
      nlinarith [hv]
    · change v 0 * (-v 1) + v 1 * v 0 = 0
      ring
  let q (i : ι) := Normalization.coordinates (f a) v (f i)
  have hq (i : ι) : F (q i) = f i := Normalization.frame_coordinates _ _ _ hv
  have ha0 : q a 0 = 0 := by simp [q, Normalization.coordinates]
  have ha1 : q a 1 = 0 := by simp [q, Normalization.coordinates]
  have hb : F (WithLp.toLp 2 ![(L : ℝ), 0]) = f b := by
    ext k
    fin_cases k
    · change f a 0 + (L : ℝ) * ((f b 0 - f a 0) / (L : ℝ)) + 0 * _ = f b 0
      field_simp
      ring
    · change f a 1 + (L : ℝ) * ((f b 1 - f a 1) / (L : ℝ)) + 0 * _ = f b 1
      field_simp
      ring
  have hqb : q b = WithLp.toLp 2 ![(L : ℝ), 0] := hF.injective ((hq b).trans hb.symm)
  have hb0 : q b 0 = (L : ℝ) := by rw [hqb]; rfl
  have hb1 : q b 1 = 0 := by rw [hqb]; rfl
  have hc : q c 1 ≠ 0 := by
    intro hz
    have hcol : Collinear ℝ {q a, q b, q c} := by
      apply collinear_of_area_eq_zero
      rw [ha0, ha1, hb1, hz]
      ring
    apply habc
    simpa only [Set.image_insert_eq, Set.image_singleton, hq] using
      Normalization.collinear_image F hcol
  have hdq (i j : ι) : dist (q i) (q j) = (d i j : ℝ) := by
    rw [← hF.dist_eq, hq, hq, hd]
  obtain ⟨D, p, hD, G, hG, hp⟩ :=
    Normalization.rationalize q d a b c L hL ha0 ha1 hb0 hb1 hc hdq
  refine ⟨D, p, hD, F.comp G, hF.comp hG, ?_⟩
  intro i
  change F (G (point D (p i))) = f i
  rw [hp, hq]

/-- Exact arithmetic normalization of an indexed configuration. -/
theorem exists_exactCertificate_of_family {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → Plane) (hf : Function.Injective f) (d : Fin n → Fin n → ℕ)
    (hd : ∀ i j, dist (f i) (f j) = (d i j : ℝ))
    (ht : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ {f i, f j, f k})
    (hq : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ Cospherical {f i, f j, f k, f l}) :
    ∃ (D : ℚ) (p : Fin n → RationalPoint), ExactCertificate D p d := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have habc : ¬ Collinear ℝ {f a, f b, f c} :=
    ht a b c (by simp [a, b]) (by simp [b, c]) (by simp [a, c])
  obtain ⟨D, p, hD, F, hF, hp⟩ := exists_rational_normalization f d hd a b c habc
  have ha : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (p i) (p j) (p k) ≠ 0 := by
    intro i j k hij hjk hik hzero
    apply ht i j k hij hjk hik
    simpa only [Set.image_insert_eq, Set.image_singleton, hp] using
      Normalization.collinear_image F (collinear_point_of_area_eq_zero D (p i) (p j) (p k) hzero)
  refine ⟨D, p, hD, ?_, ?_, ha, ?_⟩
  · intro i j hij
    apply hf
    rw [← hp i, ← hp j, hij]
  · intro i j
    have heq : (squaredDistance D (p i) (p j) : ℝ) = (d i j : ℝ) ^ 2 := by
      rw [← dist_sq hD.le, ← hF.dist_eq, hp, hp, hd]
    exact_mod_cast heq
  · intro i j k l hij hik hil hjk hjl hkl hzero
    apply hq i j k l hij hik hil hjk hjl hkl
    simpa only [Set.image_insert_eq, Set.image_singleton, hp] using
      hF.cospherical (cospherical_of_circleDet_eq_zero hD (ha i j k hij hjk hik) hzero)

/-- The converse to certificate soundness for at least three points.
This is a normalization theorem, not an assertion that configurations exist. -/
theorem ExistsConfiguration.exactCertificate {n : ℕ} (h : ExistsConfiguration n) (hn : 3 ≤ n) :
    ∃ (D : ℚ) (p : Fin n → RationalPoint) (d : Fin n → Fin n → ℕ),
      ExactCertificate D p d := by
  classical
  obtain ⟨S, hfin, hcard, htri, hcircle, hint⟩ := h
  let : Fintype S := hfin.fintype
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq
    (show Fintype.card S = n by rw [Set.fintypeCard_eq_ncard, hcard])).symm
  let f (i : Fin n) : Plane := e i
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hmem (i : Fin n) : f i ∈ S := (e i).property
  have hnat : ∀ i j, ∃ m : ℕ, dist (f i) (f j) = (m : ℝ) := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact ⟨0, by simp⟩
    · obtain ⟨z, hz⟩ := hint (hmem i) (hmem j) (hf.ne hij)
      have hz0 : (0 : ℤ) ≤ z := by
        have : (0 : ℝ) ≤ (z : ℝ) := by rw [hz]; exact dist_nonneg
        exact_mod_cast this
      refine ⟨z.toNat, ?_⟩
      calc
        dist (f i) (f j) = (z : ℝ) := hz.symm
        _ = (z.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz0).symm
  choose d hd using hnat
  have ht : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ {f i, f j, f k} := by
    intro i j k hij hjk hik
    exact htri (hmem i) (hmem j) (hmem k) (hf.ne hij) (hf.ne hjk) (hf.ne hik)
  have hq : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ Cospherical {f i, f j, f k, f l} := by
    intro i j k l hij hik hil hjk hjl hkl
    apply hcircle {f i, f j, f k, f l}
    refine ⟨?_, ?_⟩
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hmem i, hmem j, hmem k, hmem l⟩
    · exact Set.ncard_eq_four.mpr ⟨f i, f j, f k, f l, hf.ne hij, hf.ne hik, hf.ne hil,
        hf.ne hjk, hf.ne hjl, hf.ne hkl, rfl⟩
  obtain ⟨D, p, hcert⟩ := exists_exactCertificate_of_family hn f hf d hd ht hq
  exact ⟨D, p, d, hcert⟩

/-- For `n ≥ 3`, the geometric problem is equivalent to the existence of an exact
rational certificate. Neither direction asserts existence at unknown sizes. -/
theorem existsConfiguration_iff_exactCertificate {n : ℕ} (hn : 3 ≤ n) :
    ExistsConfiguration n ↔
      ∃ (D : ℚ) (p : Fin n → RationalPoint) (d : Fin n → Fin n → ℕ),
        ExactCertificate D p d := by
  refine ⟨fun h => h.exactCertificate hn, ?_⟩
  rintro ⟨D, p, d, h⟩
  exact h.exists_configuration

end Erdos213Certificate
