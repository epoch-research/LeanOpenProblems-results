import Submission.Scaling

/-!
# Necessity of a quadratic-coordinate normal form

The starting points in this file are arbitrary real points of the Euclidean
plane, not lattice points.  A rational-distance noncollinear anchor triple
provides rational horizontal coordinates and rational multiples of one common
vertical coordinate.  This file is independent of `Submission.Spec` and of the
quadratic-coordinate sufficiency bridge.

Main interfaces:
* `exists_rational_anchor_coordinates`: the unrestricted fixed-anchor lemma,
  without even a finiteness assumption.
* `exists_integral_model_of_set`: a similarity model for a finite rational-distance
  set with at least three points and no three collinear.
* `rationalConfiguration_normalForm`: a cardinality-preserving similarity model
  with physical coordinates `(x, sqrt D * y)` and all general-position certificates.
* `rationalConfiguration_arithmetic` and `configuration_arithmetic`: the purely
  integer-arithmetic necessity statements for each `n ≥ 3`.

The local `weightedCircle` has the usual weighted determinant definition and can
be identified definitionally with the sufficiency bridge's polynomial at integration.
No instance of the Erdős conjecture is assumed or proved here.
-/

set_option autoImplicit false

open EuclideanGeometry

namespace Support.NormalForm

noncomputable section

/-- The converse of the elementary orientation obstruction, in dimension two. -/
theorem collinear_of_orient_eq_zero {a b c : Plane}
    (h : orient (fun p : Plane => p 0) (fun p : Plane => p 1) a b c = 0) :
    Collinear ℝ ({a, b, c} : Set Plane) := by
  by_cases hab : a = b
  · subst b
    simpa using collinear_pair ℝ a c
  have hcoord : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hab
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp hn.1).symm
    · exact (sub_eq_zero.mp hn.2).symm
  have hc : ∃ t : ℝ, c = t • (b - a) +ᵥ a := by
    dsimp only [orient] at h
    rcases hcoord with hx | hy
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        field_simp
        ring
      · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp
        nlinarith only [h]
    · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i
      · change c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        field_simp
        nlinarith only [h]
      · change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        field_simp
        ring
  apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))).mpr
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact hc

/-- Noncollinearity of real points is exactly the nonvanishing determinant test. -/
theorem orient_ne_zero_of_not_collinear {a b c : Plane}
    (h : ¬ Collinear ℝ ({a, b, c} : Set Plane)) :
    orient (fun p : Plane => p 0) (fun p : Plane => p 1) a b c ≠ 0 :=
  fun hz => h (collinear_of_orient_eq_zero hz)

/-- Horizontal coordinate after translating `A` to zero and rotating `AB`
onto the horizontal axis, when `a = dist A B`. -/
def anchorX (A B : Plane) (a : ℝ) (p : Plane) : ℝ :=
  ((B 0 - A 0) * (p 0 - A 0) + (B 1 - A 1) * (p 1 - A 1)) / a

/-- The corresponding signed vertical coordinate. -/
def anchorY (A B : Plane) (a : ℝ) (p : Plane) : ℝ :=
  ((B 0 - A 0) * (p 1 - A 1) - (B 1 - A 1) * (p 0 - A 0)) / a

/-- The explicit rotation/translation; no choice of an abstract orientation is needed. -/
def anchorPoint (A B : Plane) (a : ℝ) (p : Plane) : Plane :=
  !₂[anchorX A B a p, anchorY A B a p]

@[simp] theorem anchorPoint_zero (A B : Plane) (a : ℝ) (p : Plane) :
    anchorPoint A B a p 0 = anchorX A B a p := rfl

@[simp] theorem anchorPoint_one (A B : Plane) (a : ℝ) (p : Plane) :
    anchorPoint A B a p 1 = anchorY A B a p := rfl

@[simp] theorem anchorX_self (A B : Plane) (a : ℝ) : anchorX A B a A = 0 := by
  simp [anchorX]

@[simp] theorem anchorY_self (A B : Plane) (a : ℝ) : anchorY A B a A = 0 := by
  simp [anchorY]

@[simp] theorem anchorY_right (A B : Plane) (a : ℝ) : anchorY A B a B = 0 := by
  simp [anchorY, mul_comm]

/-- The elementary two-dimensional rotation identity. -/
theorem anchor_dist_sq (A B : Plane) {a : ℝ} (ha : a ≠ 0)
    (hab : a ^ 2 = dist A B ^ 2) (p q : Plane) :
    (anchorX A B a p - anchorX A B a q) ^ 2 +
      (anchorY A B a p - anchorY A B a q) ^ 2 = dist p q ^ 2 := by
  have hab' : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = a ^ 2 := by
    rw [plane_dist_sq] at hab
    nlinarith only [hab]
  unfold anchorX anchorY
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, plane_dist_sq]
  apply (div_eq_iff (pow_ne_zero 2 ha)).mpr
  calc
    _ = ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) *
        ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
    _ = _ := by rw [hab']; ring

/-- The explicitly given map really is an isometry. -/
theorem anchorPoint_isometry (A B : Plane) {a : ℝ} (ha : a ≠ 0)
    (hab : a ^ 2 = dist A B ^ 2) : Isometry (anchorPoint A B a) := by
  apply isometry_iff_dist_eq.mpr
  intro p q
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [plane_dist_sq]
  exact anchor_dist_sq A B ha hab p q

theorem anchorX_right (A B : Plane) {a : ℝ} (ha : a ≠ 0)
    (hab : a ^ 2 = dist A B ^ 2) : anchorX A B a B = a := by
  unfold anchorX
  apply (div_eq_iff ha).mpr
  rw [plane_dist_sq] at hab
  nlinarith only [hab]

/-- The third anchor has nonzero height precisely because it is not on `AB`. -/
theorem anchorY_ne_zero {A B C : Plane} {a : ℝ} (ha : a ≠ 0)
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set Plane)) : anchorY A B a C ≠ 0 := by
  exact div_ne_zero (orient_ne_zero_of_not_collinear hnc) ha


/-- The coordinate rotation is onto; its inverse is the transposed rotation
followed by translation back to `A`. -/
theorem anchorPoint_surjective (A B : Plane) {a : ℝ} (ha : a ≠ 0)
    (hab : a ^ 2 = dist A B ^ 2) : Function.Surjective (anchorPoint A B a) := by
  have hab' : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = a ^ 2 := by
    rw [plane_dist_sq] at hab
    nlinarith only [hab]
  intro p
  refine ⟨!₂[A 0 + ((B 0 - A 0) * p 0 - (B 1 - A 1) * p 1) / a,
    A 1 + ((B 1 - A 1) * p 0 + (B 0 - A 0) * p 1) / a], ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · change
      ((B 0 - A 0) * (A 0 + ((B 0 - A 0) * p 0 - (B 1 - A 1) * p 1) / a - A 0) +
        (B 1 - A 1) * (A 1 + ((B 1 - A 1) * p 0 + (B 0 - A 0) * p 1) / a - A 1)) /
        a = p 0
    field_simp
    nlinarith only [congrArg (fun t : ℝ => t * p 0) hab']
  · change
      ((B 0 - A 0) * (A 1 + ((B 1 - A 1) * p 0 + (B 0 - A 0) * p 1) / a - A 1) -
        (B 1 - A 1) * (A 0 + ((B 0 - A 0) * p 0 - (B 1 - A 1) * p 1) / a - A 0)) /
        a = p 1
    field_simp
    nlinarith only [congrArg (fun t : ℝ => t * p 1) hab']

/-- The explicit coordinate map, bundled as a surjective isometry. -/
def anchorIsometry (A B : Plane) {a : ℝ} (ha : a ≠ 0)
    (hab : a ^ 2 = dist A B ^ 2) : Plane ≃ᵢ Plane :=
  ⟨Equiv.ofBijective (anchorPoint A B a)
    ⟨(anchorPoint_isometry A B ha hab).injective, anchorPoint_surjective A B ha hab⟩,
    anchorPoint_isometry A B ha hab⟩

@[simp] theorem anchorIsometry_apply (A B : Plane) {a : ℝ} (ha : a ≠ 0)
    (hab : a ^ 2 = dist A B ^ 2) (p : Plane) :
    anchorIsometry A B ha hab p = anchorPoint A B a p := rfl

/-- Fixed-anchor rational normal form for an arbitrary (even infinite) family
of real plane points with rational distances.  The horizontal coordinates are
rational and every vertical coordinate is a rational multiple of the third
anchor's height.  In particular the squared-distance metric is rational and
has diagonal coefficients `1, δ`, with `δ > 0`.

No integral-coordinate assumption is made about the original points. -/
theorem exists_rational_anchor_coordinates {ι : Type*} (P : ι → Plane)
    (A B C : ι) (hnc : ¬ Collinear ℝ ({P A, P B, P C} : Set Plane))
    (r : ι → ι → ℚ) (hr : ∀ i j, (r i j : ℝ) = dist (P i) (P j)) :
    ∃ (δ : ℚ) (x y : ι → ℚ), 0 < δ ∧
      (δ : ℝ) = anchorY (P A) (P B) (r A B) (P C) ^ 2 ∧
      anchorY (P A) (P B) (r A B) (P C) ≠ 0 ∧
      (∀ i, (x i : ℝ) = anchorX (P A) (P B) (r A B) (P i)) ∧
      (∀ i, (y i : ℝ) = anchorY (P A) (P B) (r A B) (P i) /
        anchorY (P A) (P B) (r A B) (P C)) ∧
      (∀ i j, (x i - x j) ^ 2 + δ * (y i - y j) ^ 2 = r i j ^ 2) := by
  let a : ℚ := r A B
  have ha : (a : ℝ) ≠ 0 := by
    rw [show (a : ℝ) = dist (P A) (P B) from hr A B]
    exact ne_of_gt (dist_pos.mpr (ne₁₂_of_not_collinear hnc))
  have hab : (a : ℝ) ^ 2 = dist (P A) (P B) ^ 2 := by rw [hr A B]
  let X : ι → ℝ := fun i => anchorX (P A) (P B) a (P i)
  let Y : ι → ℝ := fun i => anchorY (P A) (P B) a (P i)
  have hXA : X A = 0 := anchorX_self _ _ _
  have hYA : Y A = 0 := anchorY_self _ _ _
  have hXB : X B = a := anchorX_right _ _ ha hab
  have hYB : Y B = 0 := anchorY_right _ _ _
  have hYC : Y C ≠ 0 := anchorY_ne_zero ha hnc
  have hrot (i j : ι) : (X i - X j) ^ 2 + (Y i - Y j) ^ 2 = (r i j : ℝ) ^ 2 := by
    rw [hr]
    exact anchor_dist_sq _ _ ha hab _ _
  have htoA (i : ι) : X i ^ 2 + Y i ^ 2 = (r i A : ℝ) ^ 2 := by
    simpa only [hXA, hYA, sub_zero] using hrot i A
  let x : ι → ℚ := fun i => (r i A ^ 2 + a ^ 2 - r i B ^ 2) / (2 * a)
  have hx (i : ι) : (x i : ℝ) = X i := by
    dsimp only [x]
    push_cast
    apply (div_eq_iff (mul_ne_zero (by norm_num) ha)).mpr
    have hiB := hrot i B
    rw [hXB, hYB, sub_zero] at hiB
    nlinarith only [htoA i, hiB]
  let δ : ℚ := r C A ^ 2 - x C ^ 2
  have hδ : (δ : ℝ) = Y C ^ 2 := by
    dsimp only [δ]
    push_cast
    rw [hx]
    nlinarith only [htoA C]
  have hδpos : 0 < δ := by
    apply Rat.cast_pos (K := ℝ) |>.mp
    rw [hδ]
    exact sq_pos_of_ne_zero hYC
  let y : ι → ℚ := fun i =>
    (r i A ^ 2 + r C A ^ 2 - r i C ^ 2 - 2 * x i * x C) / (2 * δ)
  have hy (i : ι) : (y i : ℝ) = Y i / Y C := by
    dsimp only [y]
    push_cast
    rw [hx, hx, hδ]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hYC))).mpr
    calc
      _ = 2 * Y i * Y C := by nlinarith only [htoA i, htoA C, hrot i C]
      _ = _ := by field_simp
  have hmul (i : ι) : Y i = Y C * (y i : ℝ) := by
    rw [hy]
    field_simp
  refine ⟨δ, x, y, hδpos, hδ, hYC, hx, hy, ?_⟩
  intro i j
  have hij := hrot i j
  rw [← hx i, ← hx j, hmul i, hmul j] at hij
  have heq : ((x i : ℝ) - x j) ^ 2 + (δ : ℝ) * ((y i : ℝ) - y j) ^ 2 =
      (r i j : ℝ) ^ 2 := by
    rw [hδ]
    nlinarith only [hij]
  exact_mod_cast heq


/-- A positive rational coefficient becomes a positive natural coefficient
by moving a square denominator into the second coordinate. -/
theorem exists_nat_weight {δ : ℚ} (hδ : 0 < δ) :
    ∃ D q : ℕ, 0 < D ∧ 0 < q ∧ (D : ℚ) = δ * (q : ℚ) ^ 2 := by
  have hn : 0 < δ.num := Rat.num_pos.mpr hδ
  have hnq : (δ.num.natAbs : ℚ) = (δ.num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hn.le)
  refine ⟨δ.num.natAbs * δ.den, δ.den,
    Nat.mul_pos (Int.natAbs_pos.mpr hn.ne') δ.den_pos, δ.den_pos, ?_⟩
  rw [Nat.cast_mul, hnq, ← Rat.den_mul_eq_num δ]
  ring

/-- Simultaneous clearing of the two coordinate denominators and every
pair-distance denominator.  This is purely algebraic and works for any finite
index type; the original plane coordinates need not be rational. -/
theorem exists_integral_coordinates {ι : Type*} [Finite ι]
    (δ : ℚ) (hδ : 0 < δ) (x y : ι → ℚ) (r : ι → ι → ℚ)
    (hsq : ∀ i j, (x i - x j) ^ 2 + δ * (y i - y j) ^ 2 = r i j ^ 2)
    (hr : ∀ i j, 0 ≤ r i j) :
    ∃ (D q L : ℕ) (X Y : ι → ℤ) (R : ι → ι → ℤ),
      0 < D ∧ 0 < q ∧ 0 < L ∧ (D : ℚ) = δ * (q : ℚ) ^ 2 ∧
      (∀ i, (X i : ℝ) = (L : ℝ) * (x i : ℝ)) ∧
      (∀ i, (Y i : ℝ) = (L : ℝ) * (y i : ℝ) / (q : ℝ)) ∧
      (∀ i j, (R i j : ℝ) = (L : ℝ) * (r i j : ℝ)) ∧
      (∀ i j, (X i - X j) ^ 2 + (D : ℤ) * (Y i - Y j) ^ 2 = R i j ^ 2) ∧
      (∀ i j, 0 ≤ R i j) := by
  classical
  obtain ⟨D, q, hD, hq, hDq⟩ := exists_nat_weight hδ
  let w : ι ⊕ (ι ⊕ (ι × ι)) → ℚ :=
    Sum.elim x (Sum.elim (fun i => y i / q) (fun ij => r ij.1 ij.2))
  obtain ⟨L, hL, hclear⟩ := Scaling.exists_pos_nat_clearing_denominators w
  have hX : ∀ i, ∃ z : ℤ, (z : ℝ) = (L : ℝ) * (x i : ℝ) :=
    fun i => hclear (Sum.inl i)
  have hY : ∀ i, ∃ z : ℤ, (z : ℝ) = (L : ℝ) * (y i : ℝ) / (q : ℝ) := by
    intro i
    simpa only [w, Sum.elim_inr, Sum.elim_inl, Rat.cast_div, Rat.cast_natCast,
      mul_div_assoc, Set.mem_range] using hclear (Sum.inr (Sum.inl i))
  have hR : ∀ i j, ∃ z : ℤ, (z : ℝ) = (L : ℝ) * (r i j : ℝ) :=
    fun i j => hclear (Sum.inr (Sum.inr (i, j)))
  choose X hX using hX
  choose Y hY using hY
  choose R hR using hR
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hDqr : (D : ℝ) = (δ : ℝ) * (q : ℝ) ^ 2 := by exact_mod_cast hDq
  refine ⟨D, q, L, X, Y, R, hD, hq, hL, hDq, hX, hY, hR, ?_, ?_⟩
  · intro i j
    have hij : ((x i : ℝ) - x j) ^ 2 + (δ : ℝ) * ((y i : ℝ) - y j) ^ 2 =
        (r i j : ℝ) ^ 2 := by exact_mod_cast hsq i j
    have heq : ((X i : ℝ) - X j) ^ 2 + (D : ℝ) * ((Y i : ℝ) - Y j) ^ 2 =
        (R i j : ℝ) ^ 2 := by
      rw [hX, hX, hY, hY, hR, hDqr]
      calc
        _ = (L : ℝ) ^ 2 *
            (((x i : ℝ) - x j) ^ 2 + (δ : ℝ) * ((y i : ℝ) - y j) ^ 2) := by
          field_simp
        _ = _ := by rw [hij]; ring
    exact_mod_cast heq
  · intro i j
    have hh : (0 : ℝ) ≤ (R i j : ℝ) := by
      rw [hR]
      exact mul_nonneg (by positivity) (by exact_mod_cast hr i j)
    exact_mod_cast hh


/-- An integral weighted-coordinate model obtained by a genuine similarity.
The real number `root` is a signed square root of `weight`; its sign allows the
explicit anchor rotation to be used without choosing an orientation. -/
structure IntegralModel {ι : Type*} (P : ι → Plane) where
  weight : ℕ
  weight_pos : 0 < weight
  scale : ℕ
  scale_pos : 0 < scale
  x : ι → ℤ
  y : ι → ℤ
  r : ι → ι → ℤ
  root : ℝ
  root_sq : root ^ 2 = (weight : ℝ)
  isometry : Plane ≃ᵢ Plane
  x_coord : ∀ i, (x i : ℝ) = (scale : ℝ) * (isometry (P i)) 0
  y_coord : ∀ i, root * (y i : ℝ) = (scale : ℝ) * (isometry (P i)) 1
  distance_sq : ∀ i j, (x i - x j) ^ 2 + (weight : ℤ) * (y i - y j) ^ 2 = r i j ^ 2
  distance_nonneg : ∀ i j, 0 ≤ r i j
  distance_scale : ∀ i j, (r i j : ℝ) = (scale : ℝ) * dist (P i) (P j)

/-- Every finite rational-distance family containing a noncollinear anchor
triple has an integral weighted model.  The model is a positive integer dilation
of an isometric image of the *original* real configuration. -/
theorem exists_integral_model {ι : Type*} [Finite ι] (P : ι → Plane)
    (A B C : ι) (hnc : ¬ Collinear ℝ ({P A, P B, P C} : Set Plane))
    (r : ι → ι → ℚ) (hr : ∀ i j, (r i j : ℝ) = dist (P i) (P j)) :
    Nonempty (IntegralModel P) := by
  obtain ⟨δ, x, y, hδ, hδreal, hYC, hx, hy, hsq⟩ :=
    exists_rational_anchor_coordinates P A B C hnc r hr
  have hrpos (i j : ι) : 0 ≤ r i j := by
    apply Rat.cast_nonneg (K := ℝ) |>.mp
    rw [hr]
    exact dist_nonneg
  obtain ⟨D, q, L, X, Y, R, hD, hq, hL, hDq, hX, hY, hR, hsq', hpos'⟩ :=
    exists_integral_coordinates δ hδ x y r hsq hrpos
  have ha : (r A B : ℝ) ≠ 0 := by
    rw [hr]
    exact ne_of_gt (dist_pos.mpr (ne₁₂_of_not_collinear hnc))
  have hab : (r A B : ℝ) ^ 2 = dist (P A) (P B) ^ 2 := by rw [hr]
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hDqr : (D : ℝ) = (δ : ℝ) * (q : ℝ) ^ 2 := by exact_mod_cast hDq
  refine ⟨{
    weight := D
    weight_pos := hD
    scale := L
    scale_pos := hL
    x := X
    y := Y
    r := R
    root := (q : ℝ) * anchorY (P A) (P B) (r A B) (P C)
    root_sq := ?_
    isometry := anchorIsometry (P A) (P B) ha hab
    x_coord := ?_
    y_coord := ?_
    distance_sq := hsq'
    distance_nonneg := hpos'
    distance_scale := ?_ }⟩
  · rw [mul_pow, ← hδreal, hDqr, mul_comm]
  · intro i
    change (X i : ℝ) = (L : ℝ) * anchorX (P A) (P B) (r A B) (P i)
    rw [hX, hx]
  · intro i
    change (q : ℝ) * anchorY (P A) (P B) (r A B) (P C) * (Y i : ℝ) =
      (L : ℝ) * anchorY (P A) (P B) (r A B) (P i)
    rw [hY, hy]
    field_simp
  · intro i j
    rw [hR, hr]

namespace IntegralModel

variable {ι : Type*} {P : ι → Plane} (M : IntegralModel P)

/-- The similarity image of an indexed point. -/
def point (i : ι) : Plane := Scaling.dilation (M.scale : ℝ) (M.isometry (P i))

@[simp] theorem point_zero (i : ι) : M.point i 0 = (M.x i : ℝ) := (M.x_coord i).symm

@[simp] theorem point_one (i : ι) : M.point i 1 = M.root * (M.y i : ℝ) :=
  (M.y_coord i).symm

/-- Distances in the realized model are exactly the certified nonnegative integers. -/
theorem point_dist (i j : ι) : dist (M.point i) (M.point j) = (M.r i j : ℝ) := by
  rw [point, point, Scaling.dilation_dist (by positivity), M.isometry.dist_eq]
  exact (M.distance_scale i j).symm

/-- Distinct original points remain distinct after the similarity. -/
theorem point_injective (hP : Function.Injective P) : Function.Injective M.point :=
  (Scaling.dilation_injective (by exact_mod_cast M.scale_pos)).comp (M.isometry.injective.comp hP)

/-- In particular, integer coordinate pairs preserve all original point distinctions. -/
theorem coordinates_injective (hP : Function.Injective P) :
    Function.Injective (fun i => (M.x i, M.y i)) := by
  intro i j hij
  have hx : M.x i = M.x j := congrArg Prod.fst hij
  have hy : M.y i = M.y j := congrArg Prod.snd hij
  apply M.point_injective hP
  apply PiLp.ext
  intro k
  fin_cases k
  · change M.point i 0 = M.point j 0
    simp only [point_zero, hx]
  · change M.point i 1 = M.point j 1
    simp only [point_one, hy]

/-- The similarity realization has exactly the original indexed cardinality. -/
theorem point_range_ncard (hP : Function.Injective P) :
    (Set.range M.point).ncard = Nat.card ι :=
  Set.ncard_range_of_injective (M.point_injective hP)

end IntegralModel


/-- A zero circle determinant is sufficient for cosphericity provided the
first three real points are noncollinear.  This hypothesis is essential: a
collinear quadruple also has zero determinant. -/
theorem cospherical_of_circle_eq_zero {a b c d : Plane}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set Plane))
    (hz : circle (fun p : Plane => p 0) (fun p : Plane => p 1) a b c d = 0) :
    Cospherical ({a, b, c, d} : Set Plane) := by
  let T : Affine.Simplex ℝ Plane 2 :=
    ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr hnc⟩
  let o : Plane := T.circumcenter
  have hb : dist b o = dist a o :=
    (T.dist_circumcenter_eq_circumradius 1).trans (T.dist_circumcenter_eq_circumradius 0).symm
  have hc : dist c o = dist a o :=
    (T.dist_circumcenter_eq_circumradius 2).trans (T.dist_circumcenter_eq_circumradius 0).symm
  have hb' := translated_sq_eq_of_dist_eq hb
  have hc' := translated_sq_eq_of_dist_eq hc
  have harea := orient_ne_zero_of_not_collinear hnc
  have hproduct : orient (fun p : Plane => p 0) (fun p : Plane => p 1) a b c *
      ((d 0 - a 0) ^ 2 + (d 1 - a 1) ^ 2 -
        (2 * (o 0 - a 0) * (d 0 - a 0) + 2 * (o 1 - a 1) * (d 1 - a 1))) = 0 := by
    calc
      _ = circle (fun p : Plane => p 0) (fun p : Plane => p 1) a b c d := by
        dsimp only [orient, circle]
        rw [hb', hc']
        ring
      _ = 0 := hz
  have hd' := sub_eq_zero.mp ((mul_eq_zero.mp hproduct).resolve_left harea)
  have hd : dist d o = dist a o := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [plane_dist_sq, plane_dist_sq]
    nlinarith only [hd']
  refine ⟨o, dist a o, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rfl
  · exact hb
  · exact hc
  · exact hd

/-- Isometries of the whole plane preserve the exact no-three-collinear predicate. -/
theorem nonTrilinear_image_isometry (e : Plane ≃ᵢ Plane) {S : Set Plane}
    (hS : NonTrilinear S) : NonTrilinear (e '' S) :=
  Scaling.nonTrilinear_image_affine e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    e.injective hS

/-- The no-four-cospherical predicate is invariant under an isometric change
of coordinates. -/
theorem noFourCospherical_image_isometry (e : Plane ≃ᵢ Plane) {S : Set Plane}
    (hS : ∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∀ Q : Set Plane, Q ⊆ e '' S ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQS, hcard⟩ hcos
  have hpre : e ⁻¹' Q ⊆ S := by
    intro p hp
    obtain ⟨q, hq, heq⟩ := hQS hp
    exact e.injective heq ▸ hq
  have hrange : Q ⊆ Set.range e := fun p _ => e.surjective p
  have hprecard : (e ⁻¹' Q).ncard = Q.ncard :=
    Set.ncard_preimage_of_injective_subset_range e.injective hrange
  apply hS (e ⁻¹' Q) ⟨hpre, hprecard.trans hcard⟩
  rw [← e.image_symm]
  exact e.symm.isometry.cospherical hcos

/-- The weighted circle polynomial, kept in this standalone namespace so the
necessity file does not depend on the separately developed sufficiency file.
Its definition is the usual translated determinant for `x² + D*y²`. -/
def weightedCircle {ι R : Type*} [CommRing R] (D : R) (x y : ι → R)
    (i j k l : ι) : R :=
  let ux := x j - x i
  let uy := y j - y i
  let vx := x k - x i
  let vy := y k - y i
  let wx := x l - x i
  let wy := y l - y i
  (ux ^ 2 + D * uy ^ 2) * (vx * wy - vy * wx) -
    ux * ((vx ^ 2 + D * vy ^ 2) * wy - vy * (wx ^ 2 + D * wy ^ 2)) +
    uy * ((vx ^ 2 + D * vy ^ 2) * wx - vx * (wx ^ 2 + D * wy ^ 2))

/-- Scaling the vertical physical coordinate pulls a factor out of orientation. -/
theorem orient_scale_y {ι : Type*} (t : ℝ) (x y : ι → ℝ) (i j k : ι) :
    orient x (fun a => t * y a) i j k = t * orient x y i j k := by
  unfold orient
  ring

/-- The analogous identity for circles, with the correct squared metric weight. -/
theorem circle_scale_y {ι : Type*} (t : ℝ) (x y : ι → ℝ) (i j k l : ι) :
    circle x (fun a => t * y a) i j k l = t * weightedCircle (t ^ 2) x y i j k l := by
  unfold circle weightedCircle
  ring


namespace IntegralModel

variable {ι : Type*} {P : ι → Plane} (M : IntegralModel P)

/-- Set-level identification with the explicit similarity image. -/
theorem point_range_eq : Set.range M.point =
    Scaling.dilateSet (M.scale : ℝ) (M.isometry '' Set.range P) := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨M.isometry (P i), ⟨P i, ⟨i, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- The similarity preserves the no-three-collinear condition. -/
theorem nonTrilinear (hS : NonTrilinear (Set.range P)) : NonTrilinear (Set.range M.point) := by
  rw [M.point_range_eq]
  exact Scaling.dilateSet_nonTrilinear (by exact_mod_cast M.scale_pos)
    (nonTrilinear_image_isometry M.isometry hS)

/-- The similarity preserves the no-four-cospherical condition. -/
theorem noFourCospherical
    (hS : ∀ Q : Set Plane, Q ⊆ Set.range P ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∀ Q : Set Plane, Q ⊆ Set.range M.point ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rw [M.point_range_eq]
  exact Scaling.dilateSet_noFourCospherical (by exact_mod_cast M.scale_pos)
    (noFourCospherical_image_isometry M.isometry hS)

/-- The realized model preserves cardinality and both general-position conditions,
while its distances are now integers. -/
theorem configuration [Finite ι] (hP : Function.Injective P)
    (hnt : NonTrilinear (Set.range P))
    (hnc : ∀ Q : Set Plane, Q ⊆ Set.range P ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    Configuration (Set.range M.point) (Nat.card ι) := by
  refine ⟨Set.finite_range _, M.point_range_ncard hP, M.nonTrilinear hnt,
    M.noFourCospherical hnc, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact ⟨M.r i j, (M.point_dist i j).symm⟩

/-- Necessity of the integer orientation certificates. -/
theorem orient_ne_zero (hP : Function.Injective P)
    (hS : NonTrilinear (Set.range P)) (i j k : ι)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    orient M.x M.y i j k ≠ 0 := by
  have hinj := M.point_injective hP
  have hnc := M.nonTrilinear hS (Set.mem_range_self i) (Set.mem_range_self j)
    (Set.mem_range_self k) (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik)
  have hreal := orient_ne_zero_of_not_collinear hnc
  intro hz
  have hcast : orient (fun a => (M.x a : ℝ)) (fun a => (M.y a : ℝ)) i j k = 0 := by
    dsimp only [orient] at hz ⊢
    exact_mod_cast hz
  apply hreal
  change orient (fun a => M.point a 0) (fun a => M.point a 1) i j k = 0
  simp only [point_zero, point_one]
  rw [orient_scale_y, hcast, mul_zero]

/-- Necessity of the weighted integer circle certificates. -/
theorem weightedCircle_ne_zero (hP : Function.Injective P)
    (hnt : NonTrilinear (Set.range P))
    (hnc : ∀ Q : Set Plane, Q ⊆ Set.range P ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (i j k l : ι) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    weightedCircle (M.weight : ℤ) M.x M.y i j k l ≠ 0 := by
  have hinj := M.point_injective hP
  have hnot := M.nonTrilinear hnt (Set.mem_range_self i) (Set.mem_range_self j)
    (Set.mem_range_self k) (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik)
  have hsub : ({M.point i, M.point j, M.point k, M.point l} : Set Plane) ⊆
      Set.range M.point := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Set.mem_range_self i, Set.mem_range_self j, Set.mem_range_self k, Set.mem_range_self l⟩
  have hcard : ({M.point i, M.point j, M.point k, M.point l} : Set Plane).ncard = 4 :=
    Set.ncard_eq_four.mpr ⟨M.point i, M.point j, M.point k, M.point l,
      hinj.ne hij, hinj.ne hik, hinj.ne hil, hinj.ne hjk, hinj.ne hjl, hinj.ne hkl, rfl⟩
  intro hz
  have hcast : weightedCircle (M.weight : ℝ) (fun a => (M.x a : ℝ))
      (fun a => (M.y a : ℝ)) i j k l = 0 := by
    dsimp only [weightedCircle] at hz ⊢
    exact_mod_cast hz
  have hcircle : circle (fun p : Plane => p 0) (fun p : Plane => p 1)
      (M.point i) (M.point j) (M.point k) (M.point l) = 0 := by
    change circle (fun a => M.point a 0) (fun a => M.point a 1) i j k l = 0
    simp only [point_zero, point_one]
    rw [circle_scale_y, M.root_sq, hcast, mul_zero]
  exact M.noFourCospherical hnc _ ⟨hsub, hcard⟩ (cospherical_of_circle_eq_zero hnot hcircle)

/-- Changing both signs leaves the physical realization unchanged and preserves
all weighted metric certificates. -/
def flipRoot : IntegralModel P where
  weight := M.weight
  weight_pos := M.weight_pos
  scale := M.scale
  scale_pos := M.scale_pos
  x := M.x
  y := fun i => -M.y i
  r := M.r
  root := -M.root
  root_sq := by simpa only [neg_sq] using M.root_sq
  isometry := M.isometry
  x_coord := M.x_coord
  y_coord := by
    intro i
    simpa only [Int.cast_neg, neg_mul_neg] using M.y_coord i
  distance_sq := by
    intro i j
    rw [neg_sub_neg, sub_sq_comm (M.y j) (M.y i)]
    exact M.distance_sq i j
  distance_nonneg := M.distance_nonneg
  distance_scale := M.distance_scale

/-- Normalize the signed root without changing any of the realized physical points. -/
def normalizeRoot : IntegralModel P := by
  classical
  exact if 0 ≤ M.root then M else M.flipRoot

/-- The normalized model uses the conventional positive square root. -/
theorem normalizeRoot_root_eq_sqrt :
    M.normalizeRoot.root = Real.sqrt (M.normalizeRoot.weight : ℝ) := by
  classical
  unfold normalizeRoot
  split_ifs with h
  · rw [← M.root_sq, Real.sqrt_sq h]
  · change -M.root = Real.sqrt (M.weight : ℝ)
    rw [← M.root_sq, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge h)]

/-- The physical coordinates of the model, with the conventional positive root
when the sign has been normalized. -/
theorem point_eq (i : ι) (hroot : M.root = Real.sqrt (M.weight : ℝ)) :
    M.point i = !₂[(M.x i : ℝ), Real.sqrt (M.weight : ℝ) * (M.y i : ℝ)] := by
  apply PiLp.ext
  intro k
  fin_cases k
  · change M.point i 0 = (M.x i : ℝ)
    exact M.point_zero i
  · change M.point i 1 = Real.sqrt (M.weight : ℝ) * (M.y i : ℝ)
    rw [M.point_one, hroot]

/-- Reindexing does not change the underlying similarity or metric weight. -/
def reindex {κ : Type*} (f : κ → ι) : IntegralModel (P ∘ f) where
  weight := M.weight
  weight_pos := M.weight_pos
  scale := M.scale
  scale_pos := M.scale_pos
  x := M.x ∘ f
  y := M.y ∘ f
  r := fun i j => M.r (f i) (f j)
  root := M.root
  root_sq := M.root_sq
  isometry := M.isometry
  x_coord := fun i => M.x_coord (f i)
  y_coord := fun i => M.y_coord (f i)
  distance_sq := fun i j => M.distance_sq (f i) (f j)
  distance_nonneg := fun i j => M.distance_nonneg (f i) (f j)
  distance_scale := fun i j => M.distance_scale (f i) (f j)

end IntegralModel


/-- Set-level normal form.  Three distinct points exist because the cardinality
is at least three, and `NonTrilinear` makes them a valid anchor triple. -/
theorem exists_integral_model_of_set {S : Set Plane} (hfin : S.Finite)
    (hcard : 3 ≤ S.ncard) (hnt : NonTrilinear S)
    (hd : S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))) :
    Nonempty (IntegralModel (fun p : S => (p : Plane))) := by
  classical
  let := hfin.fintype
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ :=
    (Set.two_lt_ncard_iff hfin).mp (by omega)
  have hr : ∀ i j : S, ∃ r : ℚ, (r : ℝ) = dist (i : Plane) (j : Plane) := by
    intro i j
    by_cases hij : (i : Plane) = (j : Plane)
    · exact ⟨0, by simp [hij]⟩
    · exact hd i.property j.property hij
  choose r hr using hr
  exact exists_integral_model (fun p : S => (p : Plane)) ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
    (hnt hA hB hC hAB hBC hAC) r hr

/-- Full witness-level necessity: enumerate an arbitrary rational-distance
configuration by `Fin n`, perform a similarity, and obtain integral coordinates
with one positive natural metric weight, preserving cardinality and both
general-position conditions.  All determinant certificates are necessary,
not merely sufficient, for this resulting coordinate model. -/
theorem rationalConfiguration_normalForm {S : Set Plane} {n : ℕ}
    (hS : RationalConfiguration S n) (hn : 3 ≤ n) :
    ∃ (P : Fin n → Plane) (M : IntegralModel P),
      M.root = Real.sqrt (M.weight : ℝ) ∧ Function.Injective P ∧ Set.range P = S ∧
      Configuration (Set.range M.point) n ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient M.x M.y i j k ≠ 0) ∧
      (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        weightedCircle (M.weight : ℤ) M.x M.y i j k l ≠ 0) := by
  classical
  obtain ⟨hfin, hcard, hnt, hnc, hd⟩ := hS
  obtain ⟨M⟩ := exists_integral_model_of_set hfin (hcard ▸ hn) hnt hd
  let := hfin.fintype
  let e : S ≃ Fin n := Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] using hcard)
  let P : Fin n → Plane := fun i => (e.symm i : Plane)
  let N : IntegralModel P := (M.reindex e.symm).normalizeRoot
  have hP : Function.Injective P := Subtype.val_injective.comp e.symm.injective
  have hrange : Set.range P = S := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hp
      refine ⟨e ⟨p, hp⟩, ?_⟩
      change ((e.symm (e ⟨p, hp⟩) : S) : Plane) = p
      simp only [e.symm_apply_apply]
  have hnt' : NonTrilinear (Set.range P) := by rwa [hrange]
  have hnc' : ∀ Q : Set Plane, Q ⊆ Set.range P ∧ Q.ncard = 4 → ¬ Cospherical Q := by
    rwa [hrange]
  refine ⟨P, N, (M.reindex e.symm).normalizeRoot_root_eq_sqrt, hP, hrange, ?_, ?_, ?_⟩
  · simpa only [Nat.card_fin] using N.configuration hP hnt' hnc'
  · exact N.orient_ne_zero hP hnt'
  · exact N.weightedCircle_ne_zero hP hnt' hnc'

/-- The unrestricted arithmetic necessity statement, suitable for pairing with
the separately developed weighted-coordinate sufficiency bridge.  It applies
to all real rational-distance configurations, not just lattice configurations. -/
theorem rationalConfiguration_arithmetic {S : Set Plane} {n : ℕ}
    (hS : RationalConfiguration S n) (hn : 3 ≤ n) :
    ∃ (D : ℕ) (x y : Fin n → ℤ) (r : Fin n → Fin n → ℤ), 0 < D ∧
      (∀ i j, (x i - x j) ^ 2 + (D : ℤ) * (y i - y j) ^ 2 = r i j ^ 2) ∧
      (∀ i j, 0 ≤ r i j) ∧
      Function.Injective (fun i => (x i, y i)) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0) ∧
      (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        weightedCircle (D : ℤ) x y i j k l ≠ 0) := by
  obtain ⟨P, M, _, hP, _, _, horient, hcircle⟩ := rationalConfiguration_normalForm hS hn
  exact ⟨M.weight, M.x, M.y, M.r, M.weight_pos, M.distance_sq, M.distance_nonneg,
    M.coordinates_injective hP, horient, hcircle⟩

/-- In particular, every original integer-distance configuration has the same
unrestricted weighted arithmetic normal form. -/
theorem configuration_arithmetic {S : Set Plane} {n : ℕ}
    (hS : Configuration S n) (hn : 3 ≤ n) :
    ∃ (D : ℕ) (x y : Fin n → ℤ) (r : Fin n → Fin n → ℤ), 0 < D ∧
      (∀ i j, (x i - x j) ^ 2 + (D : ℤ) * (y i - y j) ^ 2 = r i j ^ 2) ∧
      (∀ i j, 0 ≤ r i j) ∧
      Function.Injective (fun i => (x i, y i)) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → orient x y i j k ≠ 0) ∧
      (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        weightedCircle (D : ℤ) x y i j k l ≠ 0) :=
  rationalConfiguration_arithmetic hS.rational hn

end

end Support.NormalForm
