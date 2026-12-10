import Submission.FiniteCases

/-!
# Arithmetic normal forms for finite integral-distance configurations

For `n ≥ 3`, `goodConfig_iff_integerNormalForm` is a necessary-and-sufficient
criterion for the exact predicate `Erdos213Finite.GoodConfig`.  The integer data
are a positive parameter `q`, injective coordinate **pairs**, nonnegative integer
distances satisfying the diagonal quadratic form, and nonvanishing triple-area
and quadruple-circle determinants.  The first two points are `(0,0)`, `(a,0)`
with `a > 0`, and the third has positive second coefficient.

The converse starts with an arbitrary configuration, explicitly translates and
rotates its first two points, and derives rational coefficients by Gram identities.
The determinant converses transfer general position from the actual geometry.
Replacing `q` by `q.num*q.den`, followed by a common positive integral dilation,
clears all denominators.  This is a normal-form equivalence, not a proof that
configurations exist for unbounded cardinalities.

This file imports only `Submission.FiniteCases`, not `Submission.Spec` or the
parallel hyperbola development.  First-coordinate injectivity is neither assumed
nor asserted.  `goodConfig_iff_rationalRealization` also gives the equivalence
with rational-distance configurations.
-/

open EuclideanGeometry Erdos213Finite

namespace Erdos213NormalForm

/-- A certificate using the full pair of coordinates for injectivity. -/
structure IntegerCertificate (n : ℕ) where
  q : ℤ
  q_pos : 0 < q
  c : Fin n → ℤ × ℤ
  d : Fin n → Fin n → ℤ
  injective : Function.Injective c
  nonneg : ∀ i j, 0 ≤ d i j
  sq_dist : ∀ i j, ((c i).1 - (c j).1) ^ 2 + q * ((c i).2 - (c j).2) ^ 2 =
    (d i j) ^ 2
  area_ne : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (c i) (c j) (c k) ≠ 0
  circle_ne : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    circleDet q (c i) (c j) (c k) (c l) ≠ 0

/-- Sufficiency does not require the first coordinates to be distinct. -/
theorem IntegerCertificate.goodConfig {n : ℕ} (C : IntegerCertificate n) : GoodConfig n := by
  let s : ℝ := Real.sqrt (C.q : ℝ)
  have hs : s ^ 2 = (C.q : ℝ) := Real.sq_sqrt (by exact_mod_cast C.q_pos.le)
  have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast C.q_pos))
  apply goodConfig_of_points (fun i => point s (C.c i))
  · intro i j h
    apply C.injective
    apply Prod.ext
    · have h0 := congrArg (fun p : ℝ² => p 0) h
      simp only [point_zero] at h0
      exact_mod_cast h0
    · have h1 := congrArg (fun p : ℝ² => p 1) h
      simp only [point_one] at h1
      exact_mod_cast (mul_right_cancel₀ hs0 h1)
  · intro i j k hij hjk hik
    exact not_collinear_of_area s hs0 _ _ _ (C.area_ne i j k hij hjk hik)
  · intro i j k l hij hik hil hjk hjl hkl
    exact not_cospherical_of_circleDet s C.q hs _ _ _ _
      (C.circle_ne i j k l hij hik hil hjk hjl hkl)
  · intro i j
    exact ⟨C.d i j, (dist_eq_of_sq s C.q hs _ _ _ (C.nonneg i j) (C.sq_dist i j)).symm⟩

/-- Coordinate pair of a Euclidean point. -/
def coords (p : ℝ²) : ℝ × ℝ := (p 0, p 1)

/-- A Euclidean point from two real coordinates. -/
noncomputable def plane (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] theorem plane_zero (x y : ℝ) : plane x y 0 = x := rfl
@[simp] theorem plane_one (x y : ℝ) : plane x y 1 = y := rfl

/-- The missing converse to the elementary cross-product collinearity test. -/
theorem collinear_of_area_eq_zero (a b c : ℝ²)
    (h : area (coords a) (coords b) (coords c) = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  change (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 at h
  by_cases hab : a = b
  · subst b
    simpa using collinear_pair ℝ a c
  have hv : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra! hn
    apply hab
    ext i
    fin_cases i <;> dsimp <;> linarith [hn.1, hn.2]
  apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
  refine ⟨b - a, ?_⟩
  intro p hp
  rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp :
    p = a ∨ p = b ∨ p = c) with hp | hp | hp
  · subst p; exact ⟨0, by simp⟩
  · subst p; exact ⟨1, by simp⟩
  · subst p
    rcases hv with hv | hv
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        field_simp
        ring
      · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp
        nlinarith
    · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · change c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        field_simp
        nlinarith
      · change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        field_simp
        ring

/-- Solving the two independent lift equations proves the converse circle test.
The hypothesis on the first three points excludes the collinear degeneracy. -/
theorem exists_lift_of_circleDet_eq_zero {K : Type*} [Field K]
    (q : K) (a b c d : K × K) (ha : area a b c ≠ 0)
    (hd : circleDet q a b c d = 0) :
    ∃ u v w : K, liftNorm q a = u * a.1 + v * a.2 + w ∧
      liftNorm q b = u * b.1 + v * b.2 + w ∧
      liftNorm q c = u * c.1 + v * c.2 + w ∧
      liftNorm q d = u * d.1 + v * d.2 + w := by
  let u := ((liftNorm q b - liftNorm q a) * (c.2 - a.2) -
    (liftNorm q c - liftNorm q a) * (b.2 - a.2)) / area a b c
  let v := ((b.1 - a.1) * (liftNorm q c - liftNorm q a) -
    (c.1 - a.1) * (liftNorm q b - liftNorm q a)) / area a b c
  refine ⟨u, v, liftNorm q a - u * a.1 - v * a.2, ?_, ?_, ?_, ?_⟩
  · ring
  · dsimp only [u, v]
    field_simp
    simp only [area]
    ring
  · dsimp only [u, v]
    field_simp
    simp only [area]
    ring
  · dsimp only [u, v]
    field_simp
    simp only [area, circleDet] at *
    linear_combination hd

/-- Zero circle determinant and a noncollinear initial triple give a circle. -/
theorem cospherical_of_circleDet_eq_zero (a b c d : ℝ²)
    (ha : area (coords a) (coords b) (coords c) ≠ 0)
    (hd : circleDet 1 (coords a) (coords b) (coords c) (coords d) = 0) :
    Cospherical ({a, b, c, d} : Set ℝ²) := by
  obtain ⟨u, v, w, ha, hb, hc, hd⟩ :=
    exists_lift_of_circleDet_eq_zero 1 (coords a) (coords b) (coords c) (coords d) ha hd
  let o := plane (u / 2) (v / 2)
  have heq (p : ℝ²) (hp : liftNorm 1 (coords p) = u * p 0 + v * p 1 + w) :
      dist p o = dist a o := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    have hp' := plane_dist_sq p o
    have ha' := plane_dist_sq a o
    dsimp [o, liftNorm, coords] at *
    nlinarith [hp', ha']
  refine ⟨o, dist a o, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp | hp <;> subst p
  · rfl
  · exact heq b hb
  · exact heq c hc
  · exact heq d hd

/-- Scaling just the second coordinate. -/
def scaleY {R : Type*} [CommRing R] (t : R) (a : R × R) : R × R :=
  (a.1, t * a.2)

/-- Area changes by the vertical scale. -/
theorem area_scaleY {R : Type*} [CommRing R] (t : R) (a b c : R × R) :
    area (scaleY t a) (scaleY t b) (scaleY t c) = t * area a b c := by
  simp only [area, scaleY]
  ring

/-- The lift parameter absorbs the square of a vertical scale. -/
theorem circleDet_scaleY {R : Type*} [CommRing R]
    (q t : R) (a b c d : R × R) :
    circleDet q (scaleY t a) (scaleY t b) (scaleY t c) (scaleY t d) =
      t * circleDet (q * t ^ 2) a b c d := by
  simp only [circleDet, liftNorm, scaleY]
  ring

/-- The elementary rotation with matrix `[[u,v],[-v,u]]`. -/
noncomputable def rotate (u v : ℝ) (p : ℝ²) : ℝ² :=
  plane (u * p 0 + v * p 1) (-v * p 0 + u * p 1)

/-- Rotations preserve the cross product up to their determinant. -/
theorem area_rotate (u v : ℝ) (a b c : ℝ²) :
    area (coords (rotate u v a)) (coords (rotate u v b)) (coords (rotate u v c)) =
      (u ^ 2 + v ^ 2) * area (coords a) (coords b) (coords c) := by
  simp only [area, coords, rotate, plane_zero, plane_one]
  ring

/-- A unit rotation is an actual surjective isometry of the whole plane. -/
noncomputable def rotation (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) : ℝ² ≃ᵢ ℝ² where
  toFun := rotate u v
  invFun := rotate u (-v)
  left_inv p := by
    ext i
    fin_cases i <;> dsimp [rotate, plane]
    · linear_combination (p 0) * huv
    · linear_combination (p 1) * huv
  right_inv p := by
    ext i
    fin_cases i <;> dsimp [rotate, plane]
    · linear_combination (p 0) * huv
    · linear_combination (p 1) * huv
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [plane_dist_sq, plane_dist_sq]
    simp only [rotate, plane_zero, plane_one]
    calc
      _ = (u ^ 2 + v ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
      _ = _ := by rw [huv]; ring

/-- Translate the first anchor to zero and rotate the second onto the positive axis. -/
noncomputable def align (A B : ℝ²) (hAB : A ≠ B) : ℝ² ≃ᵢ ℝ² :=
  (IsometryEquiv.vaddConst A).symm.trans
    (rotation ((B 0 - A 0) / dist A B) ((B 1 - A 1) / dist A B) (by
      have hd : dist A B ≠ 0 := ne_of_gt (dist_pos.mpr hAB)
      field_simp
      linear_combination -(plane_dist_sq A B)))

@[simp] theorem align_apply (A B : ℝ²) (hAB : A ≠ B) (p : ℝ²) :
    align A B hAB p = rotate ((B 0 - A 0) / dist A B)
      ((B 1 - A 1) / dist A B) (p - A) := rfl

@[simp] theorem align_left (A B : ℝ²) (hAB : A ≠ B) :
    align A B hAB A = plane 0 0 := by
  ext i
  fin_cases i <;> simp [align_apply, rotate]

@[simp] theorem align_right (A B : ℝ²) (hAB : A ≠ B) :
    align A B hAB B = plane (dist A B) 0 := by
  have hd : dist A B ≠ 0 := ne_of_gt (dist_pos.mpr hAB)
  ext i
  fin_cases i
  · change (B 0 - A 0) / dist A B * (B 0 - A 0) +
      (B 1 - A 1) / dist A B * (B 1 - A 1) = dist A B
    field_simp
    linear_combination -(plane_dist_sq A B)
  · change -((B 1 - A 1) / dist A B) * (B 0 - A 0) +
      (B 0 - A 0) / dist A B * (B 1 - A 1) = 0
    ring

/-- The alignment preserves every signed area, not only anchor areas. -/
theorem area_align (A B : ℝ²) (hAB : A ≠ B) (a b c : ℝ²) :
    area (coords (align A B hAB a)) (coords (align A B hAB b))
      (coords (align A B hAB c)) = area (coords a) (coords b) (coords c) := by
  simp only [align_apply, area_rotate]
  have hd : dist A B ≠ 0 := ne_of_gt (dist_pos.mpr hAB)
  have hu : ((B 0 - A 0) / dist A B) ^ 2 + ((B 1 - A 1) / dist A B) ^ 2 = 1 := by
    field_simp
    linear_combination -(plane_dist_sq A B)
  rw [hu, one_mul]
  simp only [area, coords]
  change ((b 0 - A 0) - (a 0 - A 0)) * ((c 1 - A 1) - (a 1 - A 1)) -
    ((b 1 - A 1) - (a 1 - A 1)) * ((c 0 - A 0) - (a 0 - A 0)) = _
  ring

/-- A labelled real configuration with rational distances and full general position. -/
structure RationalRealization (n : ℕ) where
  p : Fin n → ℝ²
  d : Fin n → Fin n → ℚ
  injective : Function.Injective p
  dist_eq : ∀ i j, dist (p i) (p j) = (d i j : ℝ)
  noncollinear : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    ¬ Collinear ℝ ({p i, p j, p k} : Set ℝ²)
  noncospherical : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ¬ Cospherical ({p i, p j, p k, p l} : Set ℝ²)

/-- Enumerating the finite set in `GoodConfig` loses none of its conditions. -/
theorem realization_of_goodConfig {n : ℕ} (h : GoodConfig n) :
    Nonempty (RationalRealization n) := by
  classical
  obtain ⟨S, hfin, hcard, htri, hquad, hdist⟩ := h
  let := hfin.fintype
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard S).trans hcard)).symm
  let p : Fin n → ℝ² := fun i => (e i).val
  have hinj : Function.Injective p := fun _ _ hij => e.injective (Subtype.ext hij)
  have hd : ∀ i j, ∃ z : ℤ, dist (p i) (p j) = (z : ℝ) := by
    intro i j
    by_cases hij : i = j
    · subst j; exact ⟨0, by simp⟩
    · obtain ⟨z, hz⟩ := hdist (e i).property (e j).property (hinj.ne hij)
      exact ⟨z, hz.symm⟩
  choose d hd using hd
  refine ⟨⟨p, (fun i j => (d i j : ℚ)), hinj, ?_, ?_, ?_⟩⟩
  · intro i j
    simpa using hd i j
  · intro i j k hij hjk hik
    exact htri (e i).property (e j).property (e k).property
      (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik)
  · intro i j k l hij hik hil hjk hjl hkl
    apply hquad {p i, p j, p k, p l}
    refine ⟨?_, Set.ncard_eq_four.mpr ?_⟩
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (e i).property
      · exact (e j).property
      · exact (e k).property
      · exact (e l).property
    · exact ⟨p i, p j, p k, p l, hinj.ne hij, hinj.ne hik, hinj.ne hil,
        hinj.ne hjk, hinj.ne hjl, hinj.ne hkl, rfl⟩

/-- Apply an alignment to every point, retaining all rational distances. -/
noncomputable def RationalRealization.aligned {n : ℕ} (P : RationalRealization n)
    (A B : ℝ²) (hAB : A ≠ B) : RationalRealization n where
  p i := align A B hAB (P.p i)
  d := P.d
  injective := (align A B hAB).injective.comp P.injective
  dist_eq i j := ((align A B hAB).dist_eq _ _).trans (P.dist_eq i j)
  noncollinear i j k hij hjk hik hcol := by
    apply P.noncollinear i j k hij hjk hik
    apply collinear_of_area_eq_zero
    rw [← area_align A B hAB]
    exact cross_eq_zero_of_collinear _ _ _ hcol
  noncospherical i j k l hij hik hil hjk hjl hkl hcos := by
    apply P.noncospherical i j k l hij hik hil hjk hjl hkl
    have h := (align A B hAB).symm.isometry.cospherical hcos
    simpa only [Set.image_insert_eq, Set.image_singleton,
      IsometryEquiv.symm_apply_apply] using h

/-- **Rational Gram normalization.**  After two anchors are on the horizontal
axis, every first coordinate is rational, and every second coordinate is a
rational multiple of the third anchor's height.  The square of that height is
a positive rational.  No finiteness or distinct-first-coordinate hypothesis is
needed for this lemma, and it preserves all the given distances exactly. -/
theorem rational_gram_coordinates {ι : Type*} (p : ι → ℝ²) (d : ι → ι → ℚ)
    (hd : ∀ i j, dist (p i) (p j) = (d i j : ℝ))
    (i0 i1 i2 : ι) (a : ℚ) (ha : 0 < a)
    (hp0 : p i0 = plane 0 0) (hp1 : p i1 = plane (a : ℝ) 0)
    (hs : p i2 1 ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ ∃ c : ι → ℚ × ℚ,
      (∀ i, p i = plane ((c i).1 : ℝ) ((c i).2 * p i2 1)) ∧
      (p i2 1) ^ 2 = (q : ℝ) ∧ c i0 = (0, 0) ∧ c i1 = (a, 0) ∧ (c i2).2 = 1 := by
  let x (i : ι) : ℚ := (a ^ 2 + (d i i0) ^ 2 - (d i i1) ^ 2) / (2 * a)
  have h0 (i : ι) : (d i i0 : ℝ) ^ 2 = (p i 0) ^ 2 + (p i 1) ^ 2 := by
    rw [← hd]
    simpa only [hp0, plane_zero, plane_one, sub_zero] using plane_dist_sq (p i) (p i0)
  have h1 (i : ι) : (d i i1 : ℝ) ^ 2 = (p i 0 - (a : ℝ)) ^ 2 + (p i 1) ^ 2 := by
    rw [← hd]
    simpa only [hp1, plane_zero, plane_one, sub_zero] using plane_dist_sq (p i) (p i1)
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hx (i : ι) : (x i : ℝ) = p i 0 := by
    dsimp only [x]
    push_cast
    apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num) haR))).mpr
    nlinarith [h0 i, h1 i]
  let q : ℚ := (d i2 i0) ^ 2 - (x i2) ^ 2
  have hq : (q : ℝ) = (p i2 1) ^ 2 := by
    dsimp only [q]
    push_cast
    rw [hx]
    linarith [h0 i2]
  have hqposR : 0 < (q : ℝ) := by rw [hq]; exact sq_pos_of_ne_zero hs
  have hqpos : 0 < q := by exact_mod_cast hqposR
  let y (i : ι) : ℚ := ((d i i0) ^ 2 + (d i2 i0) ^ 2 - (d i i2) ^ 2 -
    2 * x i * x i2) / (2 * q)
  have hy (i : ι) : (y i : ℝ) * p i2 1 = p i 1 := by
    have hc := plane_dist_sq (p i) (p i2)
    rw [hd] at hc
    have hn : (d i i0 : ℝ) ^ 2 + (d i2 i0 : ℝ) ^ 2 - (d i i2 : ℝ) ^ 2 -
        2 * p i 0 * p i2 0 = 2 * p i 1 * p i2 1 := by
      nlinarith [h0 i, h0 i2, hc]
    dsimp only [y]
    push_cast
    rw [hx, hx, hq, hn]
    field_simp
  refine ⟨q, hqpos, (fun i => (x i, y i)), ?_, hq.symm, ?_, ?_, ?_⟩
  · intro i
    ext k
    fin_cases k
    · exact (hx i).symm
    · exact (hy i).symm
  · apply Prod.ext
    · have hh := hx i0
      rw [hp0, plane_zero] at hh
      exact_mod_cast hh
    · have hh := hy i0
      rw [hp0, plane_one] at hh
      exact_mod_cast (mul_eq_zero.mp hh).resolve_right hs
  · apply Prod.ext
    · have hh := hx i1
      rw [hp1, plane_zero] at hh
      exact_mod_cast hh
    · have hh := hy i1
      rw [hp1, plane_one] at hh
      exact_mod_cast (mul_eq_zero.mp hh).resolve_right hs
  · have hh : (y i2 : ℝ) = 1 := mul_right_cancel₀ hs (by simpa using hy i2)
    exact_mod_cast hh

/-- Rational arithmetic data, before clearing denominators. -/
structure RationalCertificate (n : ℕ) where
  q : ℚ
  q_pos : 0 < q
  c : Fin n → ℚ × ℚ
  d : Fin n → Fin n → ℚ
  injective : Function.Injective c
  nonneg : ∀ i j, 0 ≤ d i j
  sq_dist : ∀ i j, ((c i).1 - (c j).1) ^ 2 + q * ((c i).2 - (c j).2) ^ 2 =
    (d i j) ^ 2
  area_ne : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (c i) (c j) (c k) ≠ 0
  circle_ne : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    circleDet q (c i) (c j) (c k) (c l) ≠ 0

/-- Cast a rational coordinate pair into the reals. -/
def ratCoords (a : ℚ × ℚ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

@[simp] theorem area_ratCoords (a b c : ℚ × ℚ) :
    area (ratCoords a) (ratCoords b) (ratCoords c) = ((area a b c : ℚ) : ℝ) := by
  simp [area, ratCoords]

@[simp] theorem circleDet_ratCoords (q : ℚ) (a b c d : ℚ × ℚ) :
    circleDet (q : ℝ) (ratCoords a) (ratCoords b) (ratCoords c) (ratCoords d) =
      ((circleDet q a b c d : ℚ) : ℝ) := by
  simp [circleDet, liftNorm, ratCoords]

/-- All determinant conditions follow from actual general position, not additional
arithmetic assumptions, once Gram coordinates have been obtained. -/
theorem certificate_of_gram {n : ℕ} (P : RationalRealization n)
    (q : ℚ) (hq : 0 < q) (c : Fin n → ℚ × ℚ) (s : ℝ) (hs : s ^ 2 = (q : ℝ))
    (hp : ∀ i, P.p i = plane ((c i).1 : ℝ) ((c i).2 * s)) :
    ∃ C : RationalCertificate n, C.q = q ∧ C.c = c ∧ C.d = P.d := by
  have hcoords (i : Fin n) : coords (P.p i) = scaleY s (ratCoords (c i)) := by
    rw [hp]
    simp [coords, scaleY, ratCoords, mul_comm]
  have harea (i j k : Fin n) : area (coords (P.p i)) (coords (P.p j)) (coords (P.p k)) =
      s * ((area (c i) (c j) (c k) : ℚ) : ℝ) := by
    rw [hcoords, hcoords, hcoords, area_scaleY, area_ratCoords]
  have hcircle (i j k l : Fin n) :
      circleDet 1 (coords (P.p i)) (coords (P.p j)) (coords (P.p k)) (coords (P.p l)) =
        s * ((circleDet q (c i) (c j) (c k) (c l) : ℚ) : ℝ) := by
    rw [hcoords, hcoords, hcoords, hcoords, circleDet_scaleY, one_mul, hs, circleDet_ratCoords]
  have hinj : Function.Injective c := by
    intro i j hij
    apply P.injective
    rw [hp i, hp j, hij]
  have hnonneg (i j : Fin n) : 0 ≤ P.d i j := by
    have hh : 0 ≤ (P.d i j : ℝ) := (P.dist_eq i j) ▸ dist_nonneg
    exact_mod_cast hh
  have hsq (i j : Fin n) :
      ((c i).1 - (c j).1) ^ 2 + q * ((c i).2 - (c j).2) ^ 2 = (P.d i j) ^ 2 := by
    have hh := plane_dist_sq (P.p i) (P.p j)
    rw [P.dist_eq, hp i, hp j] at hh
    simp only [plane_zero, plane_one] at hh
    have hr : ((c i).1 - (c j).1 : ℝ) ^ 2 +
        (q : ℝ) * ((c i).2 - (c j).2 : ℝ) ^ 2 = (P.d i j : ℝ) ^ 2 := by
      rw [← hs]
      nlinarith [hh]
    exact_mod_cast hr
  have htri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (c i) (c j) (c k) ≠ 0 := by
    intro i j k hij hjk hik hh
    apply P.noncollinear i j k hij hjk hik
    apply collinear_of_area_eq_zero
    rw [harea, hh]
    simp
  have hquad : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet q (c i) (c j) (c k) (c l) ≠ 0 := by
    intro i j k l hij hik hil hjk hjl hkl hh
    apply P.noncospherical i j k l hij hik hil hjk hjl hkl
    apply cospherical_of_circleDet_eq_zero
    · intro ht
      exact P.noncollinear i j k hij hjk hik (collinear_of_area_eq_zero _ _ _ ht)
    · rw [hcircle, hh]
      simp
  exact ⟨⟨q, hq, c, P.d, hinj, hnonneg, hsq, htri, hquad⟩, rfl, rfl, rfl⟩

/-- The three initial indices, valid when `n ≥ 3`. -/
def anchor {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) : Fin n := Fin.castLE hn i

theorem anchor_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (anchor hn) := by
  intro i j hij
  exact Fin.ext (congrArg (fun k : Fin n => k.val) hij)

/-- Rational normal form: the initial points are `(0,0)`, `(a,0)`, `(x,1)`
in coefficient coordinates.  The actual last height is a square root of `q`,
possibly with its sign reversed by a reflection. -/
structure RationalNormalForm (n : ℕ) (hn : 3 ≤ n) extends RationalCertificate n where
  a : ℚ
  a_pos : 0 < a
  origin : c (anchor hn 0) = (0, 0)
  base : c (anchor hn 1) = (a, 0)
  third : (c (anchor hn 2)).2 = 1

/-- **Converse normalization for arbitrary rational-distance realizations.** -/
theorem rational_normalForm_of_realization {n : ℕ} (hn : 3 ≤ n)
    (P : RationalRealization n) : Nonempty (RationalNormalForm n hn) := by
  have h01 : anchor hn 0 ≠ anchor hn 1 := (anchor_injective hn).ne (by decide)
  have h02 : anchor hn 0 ≠ anchor hn 2 := (anchor_injective hn).ne (by decide)
  have h12 : anchor hn 1 ≠ anchor hn 2 := (anchor_injective hn).ne (by decide)
  let A := P.p (anchor hn 0)
  let B := P.p (anchor hn 1)
  have hAB : A ≠ B := P.injective.ne h01
  let Q := P.aligned A B hAB
  let a := P.d (anchor hn 0) (anchor hn 1)
  have haR : 0 < (a : ℝ) := by
    change 0 < (P.d (anchor hn 0) (anchor hn 1) : ℝ)
    rw [← P.dist_eq]
    exact dist_pos.mpr hAB
  have ha : 0 < a := by exact_mod_cast haR
  have hp0 : Q.p (anchor hn 0) = plane 0 0 := align_left A B hAB
  have hp1 : Q.p (anchor hn 1) = plane (a : ℝ) 0 := by
    change align A B hAB B = _
    rw [align_right]
    exact congrArg (fun t => plane t 0) (P.dist_eq (anchor hn 0) (anchor hn 1))
  have hs : Q.p (anchor hn 2) 1 ≠ 0 := by
    intro hh
    apply Q.noncollinear _ _ _ h01 h12 h02
    apply collinear_of_area_eq_zero
    simp [area, coords, hp0, hp1, hh]
  obtain ⟨q, hq, c, hp, hsq, h0, h1, h2⟩ :=
    rational_gram_coordinates Q.p Q.d Q.dist_eq (anchor hn 0) (anchor hn 1) (anchor hn 2)
      a ha hp0 hp1 hs
  obtain ⟨C, _, hc, _⟩ := certificate_of_gram Q q hq c (Q.p (anchor hn 2) 1) hsq hp
  refine ⟨{ toRationalCertificate := C
            a := a
            a_pos := ha
            origin := ?_
            base := ?_
            third := ?_ }⟩
  · rw [hc]; exact h0
  · rw [hc]; exact h1
  · rw [hc]; exact h2

/-- In particular, every configuration in the original predicate has this
rational Gram normal form. -/
theorem rational_normalForm_of_goodConfig {n : ℕ} (hn : 3 ≤ n) (h : GoodConfig n) :
    Nonempty (RationalNormalForm n hn) := by
  obtain ⟨P⟩ := realization_of_goodConfig h
  exact rational_normalForm_of_realization hn P

/-- Uniform scaling of a coefficient pair. -/
def scale {R : Type*} [CommRing R] (t : R) (a : R × R) : R × R :=
  (t * a.1, t * a.2)

/-- Scaling just the first coefficient, while changing the quadratic parameter. -/
def scaleX {R : Type*} [CommRing R] (t : R) (a : R × R) : R × R :=
  (t * a.1, a.2)

theorem area_scale {R : Type*} [CommRing R] (t : R) (a b c : R × R) :
    area (scale t a) (scale t b) (scale t c) = t ^ 2 * area a b c := by
  simp only [area, scale]
  ring

theorem circleDet_scale {R : Type*} [CommRing R] (q t : R) (a b c d : R × R) :
    circleDet q (scale t a) (scale t b) (scale t c) (scale t d) =
      t ^ 4 * circleDet q a b c d := by
  simp only [circleDet, liftNorm, scale]
  ring

theorem area_scaleX {R : Type*} [CommRing R] (t : R) (a b c : R × R) :
    area (scaleX t a) (scaleX t b) (scaleX t c) = t * area a b c := by
  simp only [area, scaleX]
  ring

theorem circleDet_scaleX {R : Type*} [CommRing R] (q t : R) (a b c d : R × R) :
    circleDet (t ^ 2 * q) (scaleX t a) (scaleX t b) (scaleX t c) (scaleX t d) =
      t ^ 3 * circleDet q a b c d := by
  simp only [circleDet, liftNorm, scaleX]
  ring

/-- Multiplying all coordinates and distances by a positive rational preserves
all the certificate conditions. -/
def RationalCertificate.dilate {n : ℕ} (C : RationalCertificate n) (t : ℚ) (ht : 0 < t) :
    RationalCertificate n where
  q := C.q
  q_pos := C.q_pos
  c i := scale t (C.c i)
  d i j := t * C.d i j
  injective := by
    intro i j hij
    apply C.injective
    exact Prod.ext (mul_left_cancel₀ (ne_of_gt ht) (congrArg Prod.fst hij))
      (mul_left_cancel₀ (ne_of_gt ht) (congrArg Prod.snd hij))
  nonneg i j := mul_nonneg ht.le (C.nonneg i j)
  sq_dist i j := by
    dsimp only [scale]
    calc
      _ = t ^ 2 * (((C.c i).1 - (C.c j).1) ^ 2 +
          C.q * ((C.c i).2 - (C.c j).2) ^ 2) := by ring
      _ = _ := by rw [C.sq_dist]; ring
  area_ne i j k hij hjk hik := by
    rw [area_scale]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt ht)) (C.area_ne i j k hij hjk hik)
  circle_ne i j k l hij hik hil hjk hjl hkl := by
    rw [circleDet_scale]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt ht)) (C.circle_ne i j k l hij hik hil hjk hjl hkl)

/-- Replacing `q` by `t²*q` and `x` by `t*x` also multiplies actual distances
by `t`.  In particular, `t = q.den` makes the parameter integral. -/
def RationalCertificate.rescaleX {n : ℕ} (C : RationalCertificate n) (t : ℚ) (ht : 0 < t) :
    RationalCertificate n where
  q := t ^ 2 * C.q
  q_pos := mul_pos (sq_pos_of_pos ht) C.q_pos
  c i := scaleX t (C.c i)
  d i j := t * C.d i j
  injective := by
    intro i j hij
    apply C.injective
    have h2 := congrArg Prod.snd hij
    exact Prod.ext (mul_left_cancel₀ (ne_of_gt ht) (congrArg Prod.fst hij)) h2
  nonneg i j := mul_nonneg ht.le (C.nonneg i j)
  sq_dist i j := by
    dsimp only [scaleX]
    calc
      _ = t ^ 2 * (((C.c i).1 - (C.c j).1) ^ 2 +
          C.q * ((C.c i).2 - (C.c j).2) ^ 2) := by ring
      _ = _ := by rw [C.sq_dist]; ring
  area_ne i j k hij hjk hik := by
    rw [area_scaleX]
    exact mul_ne_zero (ne_of_gt ht) (C.area_ne i j k hij hjk hik)
  circle_ne i j k l hij hik hil hjk hjl hkl := by
    rw [circleDet_scaleX]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt ht)) (C.circle_ne i j k l hij hik hil hjk hjl hkl)

/-- A common positive integer denominator for an arbitrary finite rational family. -/
theorem common_denominator {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∀ i, ∃ z : ℤ, (L : ℚ) * f i = (z : ℚ) := by
  classical
  refine ⟨∏ i, (f i).den, Finset.prod_pos (fun i _ => (f i).den_pos), ?_⟩
  intro i
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  refine ⟨(m : ℤ) * (f i).num, ?_⟩
  rw [hm, Nat.cast_mul]
  calc
    _ = (m : ℚ) * ((f i).den * f i) := by ring
    _ = _ := by simp

/-- Cast an integer coefficient pair into the rationals. -/
def intCoords (a : ℤ × ℤ) : ℚ × ℚ := ((a.1 : ℚ), (a.2 : ℚ))

/-- If all entries in a rational certificate are integers, it is an integer
certificate.  This lemma records all casts, including the determinant casts. -/
def integerCertificate_of_cast {n : ℕ} (C : RationalCertificate n)
    (q : ℤ) (c : Fin n → ℤ × ℤ) (d : Fin n → Fin n → ℤ)
    (hq : (q : ℚ) = C.q) (hc : ∀ i, intCoords (c i) = C.c i)
    (hd : ∀ i j, (d i j : ℚ) = C.d i j) : IntegerCertificate n where
  q := q
  q_pos := by have hh := C.q_pos; rw [← hq] at hh; exact_mod_cast hh
  c := c
  d := d
  injective := by
    intro i j hij
    apply C.injective
    rw [← hc i, ← hc j, hij]
  nonneg i j := by have hh := C.nonneg i j; rw [← hd] at hh; exact_mod_cast hh
  sq_dist i j := by
    have hh := C.sq_dist i j
    rw [← hc i, ← hc j, ← hq, ← hd] at hh
    dsimp only [intCoords] at hh
    exact_mod_cast hh
  area_ne i j k hij hjk hik := by
    have hh := C.area_ne i j k hij hjk hik
    rw [← hc i, ← hc j, ← hc k] at hh
    dsimp only [area, intCoords] at hh ⊢
    exact_mod_cast hh
  circle_ne i j k l hij hik hil hjk hjl hkl := by
    have hh := C.circle_ne i j k l hij hik hil hjk hjl hkl
    rw [← hc i, ← hc j, ← hc k, ← hc l, ← hq] at hh
    dsimp only [circleDet, liftNorm, intCoords] at hh ⊢
    exact_mod_cast hh

/-- Clear both coordinate denominators and every distance denominator at once.
The explicit positive scale and coordinate equations retain normalized anchors. -/
theorem RationalCertificate.clear_denominators {n : ℕ} (C : RationalCertificate n)
    (q : ℤ) (hq : (q : ℚ) = C.q) :
    ∃ D : IntegerCertificate n, ∃ L : ℕ, 0 < L ∧ D.q = q ∧
      (∀ i, intCoords (D.c i) = scale (L : ℚ) (C.c i)) ∧
      (∀ i j, (D.d i j : ℚ) = (L : ℚ) * C.d i j) := by
  classical
  let f : (Fin n × Fin 2) ⊕ (Fin n × Fin n) → ℚ := fun w =>
    match w with
    | Sum.inl (i, k) => if k = 0 then (C.c i).1 else (C.c i).2
    | Sum.inr (i, j) => C.d i j
  obtain ⟨L, hL, hh⟩ := common_denominator f
  choose z hz using hh
  let c : Fin n → ℤ × ℤ := fun i => (z (Sum.inl (i, 0)), z (Sum.inl (i, 1)))
  let d : Fin n → Fin n → ℤ := fun i j => z (Sum.inr (i, j))
  have hc (i : Fin n) : intCoords (c i) = scale (L : ℚ) (C.c i) := by
    apply Prod.ext
    · simpa [intCoords, c, scale, f] using (hz (Sum.inl (i, 0))).symm
    · simpa [intCoords, c, scale, f] using (hz (Sum.inl (i, 1))).symm
  have hd (i j : Fin n) : (d i j : ℚ) = (L : ℚ) * C.d i j := by
    simpa [d, f] using (hz (Sum.inr (i, j))).symm
  let C' := C.dilate (L : ℚ) (by exact_mod_cast hL)
  let D := integerCertificate_of_cast C' q c d hq hc hd
  exact ⟨D, L, hL, rfl, hc, hd⟩

/-- The integral parameter is `q.num*q.den`, not a presupposed rational square. -/
theorem integer_parameter (q : ℚ) :
    ((q.num * (q.den : ℤ) : ℤ) : ℚ) = (q.den : ℚ) ^ 2 * q := by
  push_cast
  rw [← Rat.mul_den_eq_num q]
  ring

/-- Every rational certificate can be made completely integral. -/
theorem RationalCertificate.integer_certificate {n : ℕ} (C : RationalCertificate n) :
    Nonempty (IntegerCertificate n) := by
  let C' := C.rescaleX (C.q.den : ℚ) (by exact_mod_cast C.q.den_pos)
  obtain ⟨D, _⟩ := C'.clear_denominators (C.q.num * C.q.den) (integer_parameter C.q)
  exact ⟨D⟩

/-- The anchored integer normal form.  Its third height is strictly positive;
no condition is imposed on the other first coordinates. -/
structure IntegerNormalForm (n : ℕ) (hn : 3 ≤ n) extends IntegerCertificate n where
  a : ℤ
  a_pos : 0 < a
  origin : c (anchor hn 0) = (0, 0)
  base : c (anchor hn 1) = (a, 0)
  third_pos : 0 < (c (anchor hn 2)).2

/-- Clearing denominators preserves the anchor normalizations. -/
theorem RationalNormalForm.integer_normalForm {n : ℕ} {hn : 3 ≤ n}
    (C : RationalNormalForm n hn) : Nonempty (IntegerNormalForm n hn) := by
  let t : ℚ := C.q.den
  have ht : 0 < t := by
    change (0 : ℚ) < (C.q.den : ℚ)
    exact_mod_cast C.q.den_pos
  let C' := C.toRationalCertificate.rescaleX t ht
  obtain ⟨D, L, hL, _, hc, _⟩ := C'.clear_denominators
    (C.q.num * C.q.den) (integer_parameter C.q)
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hc' (i : Fin n) : intCoords (D.c i) =
      ((L : ℚ) * (t * (C.c i).1), (L : ℚ) * (C.c i).2) := hc i
  have h0 := hc' (anchor hn 0)
  have h1 := hc' (anchor hn 1)
  have h2 := congrArg Prod.snd (hc' (anchor hn 2))
  rw [C.origin] at h0
  rw [C.base] at h1
  have hthird : (0 : ℚ) < (D.c (anchor hn 2)).2 := by
    change ((D.c (anchor hn 2)).2 : ℚ) = (L : ℚ) * (C.c (anchor hn 2)).2 at h2
    rw [C.third, mul_one] at h2
    exact h2 ▸ hLq
  have hbase : (0 : ℚ) < (D.c (anchor hn 1)).1 := by
    have hh := congrArg Prod.fst h1
    change ((D.c (anchor hn 1)).1 : ℚ) = (L : ℚ) * (t * C.a) at hh
    rw [hh]
    exact mul_pos hLq (mul_pos ht C.a_pos)
  refine ⟨{ toIntegerCertificate := D
            a := (D.c (anchor hn 1)).1
            a_pos := by exact_mod_cast hbase
            origin := ?_
            base := ?_
            third_pos := by exact_mod_cast hthird }⟩
  · apply Prod.ext
    · have hh := congrArg Prod.fst h0
      simp only [intCoords, mul_zero] at hh
      exact_mod_cast hh
    · have hh := congrArg Prod.snd h0
      simp only [intCoords, mul_zero] at hh
      exact_mod_cast hh
  · apply Prod.ext
    · rfl
    · have hh := congrArg Prod.snd h1
      simp only [intCoords, mul_zero] at hh
      exact_mod_cast hh

/-- **Necessary integer normal form for the original predicate.** -/
theorem integer_normalForm_of_goodConfig {n : ℕ} (hn : 3 ≤ n) (h : GoodConfig n) :
    Nonempty (IntegerNormalForm n hn) := by
  obtain ⟨C⟩ := rational_normalForm_of_goodConfig hn h
  exact C.integer_normalForm

/-- **Necessary and sufficient, entirely integer arithmetic normal form.** -/
theorem goodConfig_iff_integerNormalForm {n : ℕ} (hn : 3 ≤ n) :
    GoodConfig n ↔ Nonempty (IntegerNormalForm n hn) := by
  constructor
  · exact integer_normalForm_of_goodConfig hn
  · rintro ⟨C⟩
    exact C.toIntegerCertificate.goodConfig

/-- Dropping the optional anchor normalization still gives an equivalence.
The injectivity here is of full coordinate pairs, not of first coordinates. -/
theorem goodConfig_iff_integerCertificate {n : ℕ} (hn : 3 ≤ n) :
    GoodConfig n ↔ Nonempty (IntegerCertificate n) := by
  constructor
  · intro h
    obtain ⟨C⟩ := integer_normalForm_of_goodConfig hn h
    exact ⟨C.toIntegerCertificate⟩
  · rintro ⟨C⟩
    exact C.goodConfig

/-- Rational-distance configurations of size at least three have exactly the
same existence problem: the proof uses normalization and positive dilation. -/
theorem goodConfig_iff_rationalRealization {n : ℕ} (hn : 3 ≤ n) :
    GoodConfig n ↔ Nonempty (RationalRealization n) := by
  constructor
  · exact realization_of_goodConfig
  · rintro ⟨P⟩
    obtain ⟨C⟩ := rational_normalForm_of_realization hn P
    obtain ⟨D⟩ := C.integer_normalForm
    exact D.toIntegerCertificate.goodConfig

end Erdos213NormalForm
