import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Planar Geometry for Convex Polygons (Erdős Problem 97)

Adapted from `LeanPool.Erdos132ConvexK3` (`Basic.lean`, `Geometry.lean`, `MajorantArcNesting.lean`)
with additional Kalmanson and obtuse-angle distance lemmas for `Erdos97`.
-/

namespace Erdos97

/-- A Cartesian point over an ordered coordinate ring. -/
abbrev Point (K : Type*) := K × K

/-- Coordinatewise subtraction of points. -/
def sub {K : Type*} [Ring K] (a b : Point K) : Point K :=
  (a.1 - b.1, a.2 - b.2)

/-- Coordinatewise addition of points. -/
def add {K : Type*} [Ring K] (a b : Point K) : Point K :=
  (a.1 + b.1, a.2 + b.2)

/-- Scalar multiplication of a point. -/
def smul {K : Type*} [Ring K] (c : K) (a : Point K) : Point K :=
  (c * a.1, c * a.2)

theorem sub_eq_sub {K : Type*} [Ring K] (a b : Point K) : sub a b = a - b := rfl

theorem add_eq_add {K : Type*} [Ring K] (a b : Point K) : add a b = a + b := rfl

theorem smul_eq_smul {K : Type*} [Ring K] (c : K) (a : Point K) : smul c a = c • a := rfl

/-- Signed two-dimensional cross product. -/
def cross {K : Type*} [Ring K] (u v : Point K) : K :=
  u.1 * v.2 - u.2 * v.1

/-- Cartesian dot product. -/
def dot {K : Type*} [Ring K] (u v : Point K) : K :=
  u.1 * v.1 + u.2 * v.2

/-- Signed turn from the ray `a ⟶ b` to the ray `a ⟶ c`. -/
def turn {K : Type*} [Ring K] (a b c : Point K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Squared Euclidean distance. -/
def sqDist {K : Type*} [Ring K] (a b : Point K) : K :=
  (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2

theorem turn_eq_cross_sub {K : Type*} [Ring K] (a b c : Point K) :
    turn a b c = cross (sub b a) (sub c a) := rfl

theorem cross_self {K : Type*} [CommRing K] (u : Point K) : cross u u = 0 := by
  simp [cross]
  ring

theorem cross_anticomm {K : Type*} [CommRing K] (u v : Point K) :
    cross u v = -cross v u := by
  simp [cross]
  ring

theorem dot_comm {K : Type*} [CommRing K] (u v : Point K) : dot u v = dot v u := by
  simp [dot]
  ring

theorem dot_self_nonneg (u : Point ℝ) : 0 ≤ dot u u := by
  unfold dot
  nlinarith [sq_nonneg u.1, sq_nonneg u.2]

theorem dot_self_eq_zero_iff {u : Point ℝ} : dot u u = 0 ↔ u = (0, 0) := by
  constructor
  · intro h
    unfold dot at h
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact Prod.ext h1 h2
  · rintro rfl
    simp [dot]

theorem dot_self_pos_of_ne_zero {u : Point ℝ} (h : u ≠ (0, 0)) : 0 < dot u u := by
  rcases lt_or_eq_of_le (dot_self_nonneg u) with hpos | heq
  · exact hpos
  · exact (h (dot_self_eq_zero_iff.mp heq.symm)).elim

theorem sqDist_comm {K : Type*} [CommRing K] (a b : Point K) :
    sqDist a b = sqDist b a := by
  simp [sqDist]
  ring

@[simp] theorem sqDist_self {K : Type*} [Ring K] (a : Point K) :
    sqDist a a = 0 := by
  simp [sqDist]

theorem sqDist_nonneg (a b : Point ℝ) : 0 ≤ sqDist a b := by
  simp only [sqDist]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Distinct real points have positive squared distance. -/
theorem sqDist_pos_of_ne {a b : Point ℝ} (h : a ≠ b) : 0 < sqDist a b := by
  by_contra hn
  have hle : sqDist a b ≤ 0 := le_of_not_gt hn
  have h1 : (b.1 - a.1) ^ 2 = 0 := by
    have hsq1 : 0 ≤ (b.1 - a.1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (b.2 - a.2) ^ 2 := sq_nonneg _
    unfold sqDist at hle
    nlinarith
  have h2 : (b.2 - a.2) ^ 2 = 0 := by
    have hsq1 : 0 ≤ (b.1 - a.1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (b.2 - a.2) ^ 2 := sq_nonneg _
    unfold sqDist at hle
    nlinarith
  apply h
  apply Prod.ext
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)).symm
  · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)).symm

theorem sqDist_eq_zero_iff {a b : Point ℝ} : sqDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    exact (ne_of_gt (sqDist_pos_of_ne hne)) h
  · rintro rfl
    exact sqDist_self a

/-- The next index in a cyclic labelling. -/
def cyclicNext {n : ℕ} [NeZero n] (i : Fin n) : Fin n := i + 1

/-- The previous index in a cyclic labelling. -/
def cyclicPrev {n : ℕ} [NeZero n] (i : Fin n) : Fin n := i - 1

/-- Advance by `k` polygon sides in the fixed cyclic labelling. -/
def cyclicAdvance {n : ℕ} [NeZero n] (i : Fin n) (k : ℕ) : Fin n :=
  i + Fin.ofNat n k

/-- Retreat by `k` polygon sides in the fixed cyclic labelling. -/
def cyclicRetreat {n : ℕ} [NeZero n] (i : Fin n) (k : ℕ) : Fin n :=
  i - Fin.ofNat n k

@[simp] theorem cyclicNext_prev {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicNext (cyclicPrev i) = i := by
  simp [cyclicNext, cyclicPrev]

@[simp] theorem cyclicPrev_next {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicPrev (cyclicNext i) = i := by
  simp [cyclicNext, cyclicPrev]

@[simp] theorem cyclicAdvance_zero {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicAdvance i 0 = i := by
  simp [cyclicAdvance]

@[simp] theorem cyclicRetreat_zero {n : ℕ} [NeZero n] (i : Fin n) :
    cyclicRetreat i 0 = i := by
  simp [cyclicRetreat]

theorem cyclicAdvance_add {n : ℕ} [NeZero n] (i : Fin n) (a b : ℕ) :
    cyclicAdvance (cyclicAdvance i a) b = cyclicAdvance i (a + b) := by
  have hof : Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
    apply Fin.ext
    simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
  simp only [cyclicAdvance, hof]
  abel

theorem cyclicRetreat_add {n : ℕ} [NeZero n] (i : Fin n) (a b : ℕ) :
    cyclicRetreat (cyclicRetreat i a) b = cyclicRetreat i (a + b) := by
  have hof : Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
    apply Fin.ext
    simp [Fin.ofNat, Fin.val_add, Nat.add_mod]
  simp only [cyclicRetreat, hof]
  abel

/-- Strict convex position in a specified cyclic order. -/
def CyclicStrictConvex
    {K : Type*} [Ring K] [LinearOrder K]
    {n : ℕ} [NeZero n]
    (P : Fin n → Point K) : Prop :=
  ∀ i j, j ≠ i → j ≠ cyclicNext i → 0 < turn (P i) (P (cyclicNext i)) (P j)

/-- Four vertices in positive cyclic order. -/
def StrictConvexQuad
    {K : Type*} [Ring K] [LinearOrder K]
    (a b c d : Point K) : Prop :=
  0 < turn a b c ∧ 0 < turn a b d ∧ 0 < turn b c d ∧ 0 < turn c d a

/-- Membership in the open left half-plane of the oriented line `a ⟶ b`. -/
def InLeftOpenHalfPlane
    {K : Type*} [Ring K] [LinearOrder K]
    (a b p : Point K) : Prop :=
  0 < turn a b p

theorem turn_cyclic
    {K : Type*} [CommRing K] (a b c : Point K) : turn a b c = turn b c a := by
  simp [turn]
  ring

theorem turn_swap
    {K : Type*} [CommRing K] (a b c : Point K) : turn a c b = -turn a b c := by
  simp [turn]
  ring

@[simp] theorem turn_self_left {K : Type*} [CommRing K] (a b : Point K) :
    turn a a b = 0 := by
  simp [turn]

@[simp] theorem turn_self_right {K : Type*} [CommRing K] (a b : Point K) :
    turn a b b = 0 := by
  simp [turn]
  ring

@[simp] theorem turn_self_mid {K : Type*} [CommRing K] (a b : Point K) :
    turn a b a = 0 := by
  simp [turn]

/-- Cocycle identity for signed turn of four points. -/
theorem turn_cocycle {K : Type*} [CommRing K] (o a b c : Point K) :
    turn o a b + turn o b c - turn a b c = turn o a c := by
  simp [turn]
  ring

/-- Cramer's rule for 2D cross products: `cross u v • w + cross v w • u = cross u w • v`. -/
theorem cross_cramer {K : Type*} [CommRing K] (u v w : Point K) :
    smul (cross u v) w + smul (cross v w) u = smul (cross u w) v := by
  apply Prod.ext <;> simp [smul, cross] <;> ring

/-- Cramer's rule for four points in terms of `turn`. -/
theorem turn_cramer {K : Type*} [CommRing K] (o a b c : Point K) :
    smul (turn o a b) c + smul (turn o b c) a - smul (turn a b c) o =
      smul (turn o a c) b := by
  apply Prod.ext <;> simp [smul, turn] <;> ring

theorem turn_cramer_fst {K : Type*} [CommRing K] (o a b c : Point K) :
    turn o a b * c.1 + turn o b c * a.1 - turn a b c * o.1 = turn o a c * b.1 := by
  simp [turn]
  ring

theorem turn_cramer_snd {K : Type*} [CommRing K] (o a b c : Point K) :
    turn o a b * c.2 + turn o b c * a.2 - turn a b c * o.2 = turn o a c * b.2 := by
  simp [turn]
  ring

theorem StrictConvexQuad.rotate {K : Type*} [CommRing K] [LinearOrder K]
    {a b c d : Point K} (h : StrictConvexQuad a b c d) :
    StrictConvexQuad b c d a := by
  refine ⟨h.2.2.1, ?_, h.2.2.2, ?_⟩
  · rw [← turn_cyclic a b c]
    exact h.1
  · rw [turn_cyclic d a b]
    exact h.2.1

/- ### Euclidean Distance and Edge-Diagonal Inequality -/

private def toComplex (p : Point ℝ) : ℂ := ⟨p.1, p.2⟩

/-- Ordinary Euclidean distance between real Cartesian points. -/
noncomputable def euclideanDist (a b : Point ℝ) : ℝ :=
  dist (toComplex a) (toComplex b)

theorem euclideanDist_nonneg (a b : Point ℝ) : 0 ≤ euclideanDist a b :=
  dist_nonneg

@[simp] theorem euclideanDist_self (a : Point ℝ) : euclideanDist a a = 0 :=
  dist_self _

theorem euclideanDist_comm (a b : Point ℝ) :
    euclideanDist a b = euclideanDist b a :=
  dist_comm _ _

/-- The ordinary distance squares to the polynomial Cartesian squared distance. -/
theorem euclideanDist_sq (a b : Point ℝ) :
    euclideanDist a b ^ 2 = sqDist a b := by
  simp [euclideanDist, Complex.dist_eq, Complex.sq_norm,
    Complex.normSq_apply, toComplex, sqDist]
  ring

theorem sq_euclideanDist (a b : Point ℝ) :
    euclideanDist a b ^ 2 = sqDist a b :=
  euclideanDist_sq a b

theorem euclideanDist_eq_sqrt_sqDist (a b : Point ℝ) :
    euclideanDist a b = Real.sqrt (sqDist a b) := by
  rw [← euclideanDist_sq, Real.sqrt_sq (euclideanDist_nonneg a b)]

theorem euclideanDist_pos_of_ne {a b : Point ℝ} (h : a ≠ b) :
    0 < euclideanDist a b := by
  rw [euclideanDist_eq_sqrt_sqDist]
  exact Real.sqrt_pos.mpr (sqDist_pos_of_ne h)

theorem euclideanDist_lt_iff_sqDist_lt {a b c d : Point ℝ} :
    euclideanDist a b < euclideanDist c d ↔ sqDist a b < sqDist c d := by
  have hab := euclideanDist_nonneg a b
  have hcd := euclideanDist_nonneg c d
  rw [← sq_euclideanDist a b, ← sq_euclideanDist c d]
  exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

theorem euclideanDist_le_iff_sqDist_le {a b c d : Point ℝ} :
    euclideanDist a b ≤ euclideanDist c d ↔ sqDist a b ≤ sqDist c d := by
  have hab := euclideanDist_nonneg a b
  have hcd := euclideanDist_nonneg c d
  rw [← sq_euclideanDist a b, ← sq_euclideanDist c d]
  exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

theorem euclideanDist_eq_iff_sqDist_eq {a b c d : Point ℝ} :
    euclideanDist a b = euclideanDist c d ↔ sqDist a b = sqDist c d := by
  rw [le_antisymm_iff, le_antisymm_iff,
    euclideanDist_le_iff_sqDist_le, euclideanDist_le_iff_sqDist_le]

theorem euclideanDist_eq_of_sqDist_eq
    {a b c d : Point ℝ} (h : sqDist a b = sqDist c d) :
    euclideanDist a b = euclideanDist c d :=
  euclideanDist_eq_iff_sqDist_eq.mpr h

private def complexCross (z w : ℂ) : ℝ :=
  z.re * w.im - z.im * w.re

private def complexTurn (a b c : ℂ) : ℝ :=
  complexCross (b - a) (c - a)

private def complexInterpolate (a c : ℂ) (t : ℝ) : ℂ :=
  a + (t : ℂ) * (c - a)

private theorem not_sameRay_of_cross_ne_zero {x y : ℂ}
    (h : complexCross x y ≠ 0) : ¬ SameRay ℝ x y := by
  intro hsame
  rcases hsame with hx | hy | ⟨r₁, r₂, hr₁, hr₂, heq⟩
  · subst x
    exact h (by simp [complexCross])
  · subst y
    exact h (by simp [complexCross])
  · change (r₁ : ℂ) * x = (r₂ : ℂ) * y at heq
    have hre : r₁ * x.re = r₂ * y.re := by
      simpa using congrArg Complex.re heq
    have him : r₁ * x.im = r₂ * y.im := by
      simpa using congrArg Complex.im heq
    have hscaled : (r₁ * r₂) * complexCross x y = 0 := by
      calc
        (r₁ * r₂) * complexCross x y =
            (r₁ * x.re) * (r₂ * y.im) - (r₁ * x.im) * (r₂ * y.re) := by
              simp [complexCross]
              ring
        _ = (r₂ * y.re) * (r₂ * y.im) - (r₂ * y.im) * (r₂ * y.re) := by
              rw [hre, him]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hscaled with hprod | hcross
    · exact (mul_pos hr₁ hr₂).ne' hprod
    · exact h hcross

private theorem strict_triangle_of_cross_ne_zero {a p b : ℂ}
    (h : complexCross (p - a) (b - p) ≠ 0) :
    dist a b < dist a p + dist p b := by
  have hnorm := norm_add_lt_of_not_sameRay (not_sameRay_of_cross_ne_zero h)
  have hsum : (p - a) + (b - p) = b - a := by ring
  rw [hsum] at hnorm
  simpa [Complex.dist_eq, norm_sub_rev] using hnorm

private theorem dist_interpolate_left (a c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    dist a (complexInterpolate a c t) = t * dist a c := by
  rw [Complex.dist_eq, Complex.dist_eq]
  simp [complexInterpolate, Real.norm_eq_abs, abs_of_nonneg ht, norm_sub_rev]

private theorem dist_interpolate_right (a c : ℂ) {t : ℝ} (ht : t ≤ 1) :
    dist (complexInterpolate a c t) c = (1 - t) * dist a c := by
  rw [Complex.dist_eq, Complex.dist_eq]
  have hnonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht
  have hid : complexInterpolate a c t - c = ((1 - t : ℝ) : ℂ) * (a - c) := by
    apply Complex.ext <;> simp [complexInterpolate] <;> ring
  rw [hid, norm_mul]
  have hnorm : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [hnorm]

private structure ProperDiagonalCrossing (a b c d : ℂ) where
  point : ℂ
  acRatio : ℝ
  bdRatio : ℝ
  acRatio_pos : 0 < acRatio
  acRatio_lt_one : acRatio < 1
  bdRatio_pos : 0 < bdRatio
  bdRatio_lt_one : bdRatio < 1
  on_ac : point = complexInterpolate a c acRatio
  on_bd : point = complexInterpolate b d bdRatio

private def complexStrictQuad (a b c d : ℂ) : Prop :=
  0 < complexTurn a b c ∧ 0 < complexTurn a b d ∧
    0 < complexTurn b c d ∧ 0 < complexTurn c d a

private noncomputable def properDiagonalCrossing
    {a b c d : ℂ} (h : complexStrictQuad a b c d) :
    ProperDiagonalCrossing a b c d := by
  let den := complexCross (c - a) (d - b)
  let nt := complexCross (b - a) (d - b)
  let nu := complexCross (b - a) (c - a)
  have hnt : 0 < nt := by
    rcases h with ⟨_, habd, _, _⟩
    dsimp [nt, complexTurn, complexCross] at habd ⊢
    nlinarith
  have hdenSubT : 0 < den - nt := by
    rcases h with ⟨_, _, hbcd, _⟩
    have hidentity : den - nt = complexTurn b c d := by
      dsimp [den, nt, complexTurn, complexCross]
      ring
    rw [hidentity]
    exact hbcd
  have hnu : 0 < nu := h.1
  have hdenSubU : 0 < den - nu := by
    rcases h with ⟨_, _, _, hcda⟩
    dsimp [den, nu, complexTurn, complexCross] at hcda ⊢
    nlinarith
  have hden : 0 < den := by linarith
  let t := nt / den
  let u := nu / den
  have ht0 : 0 < t := div_pos hnt hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hu0 : 0 < u := div_pos hnu hden
  have hu1 : u < 1 := (div_lt_one hden).mpr (by linarith)
  let p := complexInterpolate a c t
  refine ⟨p, t, u, ht0, ht1, hu0, hu1, rfl, ?_⟩
  change complexInterpolate a c (nt / den) = complexInterpolate b d (nu / den)
  apply Complex.ext
  · simp only [complexInterpolate, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
    field_simp [ne_of_gt hden]
    dsimp [nt, nu, den, complexCross]
    ring
  · simp only [complexInterpolate, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
    field_simp [ne_of_gt hden]
    dsimp [nt, nu, den, complexCross]
    ring

private theorem cross_first_triangle (a b c : ℂ) (t : ℝ) :
    complexCross (complexInterpolate a c t - a) (b - complexInterpolate a c t) =
      -t * complexTurn a b c := by
  simp [complexInterpolate, complexTurn, complexCross]
  ring

private theorem cross_second_triangle (a c d : ℂ) (t : ℝ) :
    complexCross (complexInterpolate a c t - c) (d - complexInterpolate a c t) =
      -(1 - t) * complexTurn c d a := by
  simp [complexInterpolate, complexTurn, complexCross]
  ring

private theorem complex_edge_diagonal_inequality
    {a b c d : ℂ} (h : complexStrictQuad a b c d) :
    dist a b + dist c d < dist a c + dist b d := by
  let X := properDiagonalCrossing h
  have habc : 0 < complexTurn a b c := h.1
  have hcda : 0 < complexTurn c d a := h.2.2.2
  have hcrossAB : complexCross (X.point - a) (b - X.point) ≠ 0 := by
    rw [X.on_ac, cross_first_triangle]
    exact mul_ne_zero (neg_ne_zero.mpr X.acRatio_pos.ne') habc.ne'
  have hcrossCD : complexCross (X.point - c) (d - X.point) ≠ 0 := by
    rw [X.on_ac, cross_second_triangle]
    exact mul_ne_zero
      (neg_ne_zero.mpr (sub_pos.mpr X.acRatio_lt_one).ne') hcda.ne'
  have hab := strict_triangle_of_cross_ne_zero hcrossAB
  have hcd := strict_triangle_of_cross_ne_zero hcrossCD
  have hac : dist a X.point + dist X.point c = dist a c := by
    rw [X.on_ac, dist_interpolate_left _ _ X.acRatio_pos.le,
      dist_interpolate_right _ _ X.acRatio_lt_one.le]
    ring
  have hbd : dist b X.point + dist X.point d = dist b d := by
    rw [X.on_bd, dist_interpolate_left _ _ X.bdRatio_pos.le,
      dist_interpolate_right _ _ X.bdRatio_lt_one.le]
    ring
  calc
    dist a b + dist c d <
        (dist a X.point + dist X.point b) + (dist c X.point + dist X.point d) :=
      add_lt_add hab hcd
    _ = (dist a X.point + dist X.point c) +
        (dist b X.point + dist X.point d) := by
      rw [dist_comm X.point b, dist_comm c X.point]
      ring
    _ = dist a c + dist b d := by rw [hac, hbd]

/-- **Edge--diagonal inequality.** Opposite side sums in a strictly convex
cyclic quadrilateral are strictly smaller than the diagonal sum. -/
theorem edge_diagonal_inequality
    {a b c d : Point ℝ} (h : StrictConvexQuad a b c d) :
    euclideanDist a b + euclideanDist c d <
      euclideanDist a c + euclideanDist b d := by
  apply complex_edge_diagonal_inequality
  simpa [complexStrictQuad, complexTurn, complexCross, toComplex, StrictConvexQuad,
    turn] using h

/-- **Kalmanson Difference Monotonicity.** -/
theorem dist_diff_lt_of_convex_quad {u v a b : Point ℝ}
    (h : StrictConvexQuad v a b u) :
    euclideanDist u b - euclideanDist u a < euclideanDist v b - euclideanDist v a := by
  have := edge_diagonal_inequality h
  linarith [euclideanDist_comm b u, euclideanDist_comm a u]

/-- Four strictly acute interior angles are impossible in a strict convex
quadrilateral. -/
theorem strict_convex_quad_not_all_acute
    {a b c d : Point ℝ} (hquad : StrictConvexQuad a b c d)
    (ha : 0 < dot (b - a) (d - a))
    (hb : 0 < dot (a - b) (c - b))
    (hc : 0 < dot (b - c) (d - c))
    (hd : 0 < dot (c - d) (a - d)) : False := by
  let X := properDiagonalCrossing (a := toComplex a) (b := toComplex b)
    (c := toComplex c) (d := toComplex d) (by
      simpa [complexStrictQuad, complexTurn, complexCross, toComplex, StrictConvexQuad,
        turn] using hquad)
  let Xp : Point ℝ := (X.point.re, X.point.im)
  let A : Point ℝ := a - Xp
  let B : Point ℝ := b - Xp
  let lam := (1 - X.acRatio) / X.acRatio
  let mu := (1 - X.bdRatio) / X.bdRatio
  have hlam : 0 < lam := div_pos (sub_pos.mpr X.acRatio_lt_one) X.acRatio_pos
  have hmu : 0 < mu := div_pos (sub_pos.mpr X.bdRatio_lt_one) X.bdRatio_pos
  have hcX : c - Xp = -lam • A := by
    apply Prod.ext
    · change c.1 - X.point.re = -lam * (a.1 - X.point.re)
      rw [X.on_ac]
      simp only [lam, complexInterpolate, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, toComplex]
      field_simp [ne_of_gt X.acRatio_pos]
      ring
    · change c.2 - X.point.im = -lam * (a.2 - X.point.im)
      rw [X.on_ac]
      simp only [lam, complexInterpolate, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, toComplex]
      field_simp [ne_of_gt X.acRatio_pos]
      ring
  have hdX : d - Xp = -mu • B := by
    apply Prod.ext
    · change d.1 - X.point.re = -mu * (b.1 - X.point.re)
      rw [X.on_bd]
      simp only [mu, complexInterpolate, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, toComplex]
      field_simp [ne_of_gt X.bdRatio_pos]
      ring
    · change d.2 - X.point.im = -mu * (b.2 - X.point.im)
      rw [X.on_bd]
      simp only [mu, complexInterpolate, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, toComplex]
      field_simp [ne_of_gt X.bdRatio_pos]
      ring
  have hba : B - A = b - a := by
    apply Prod.ext <;> simp [A, B, Xp]
  have hab : A - B = a - b := by
    apply Prod.ext <;> simp [A, B, Xp]
  have hda : -mu • B - A = d - a := by
    rw [← hdX]
    apply Prod.ext <;> simp [A, Xp]
  have hcb : -lam • A - B = c - b := by
    rw [← hcX]
    apply Prod.ext <;> simp [B, Xp]
  have hbc : B + lam • A = b - c := by
    have hx1 := congrArg Prod.fst hcX
    have hx2 := congrArg Prod.snd hcX
    apply Prod.ext
    · change B.1 + lam * A.1 = b.1 - c.1
      change c.1 - Xp.1 = -lam * A.1 at hx1
      simp [B]
      linarith
    · change B.2 + lam * A.2 = b.2 - c.2
      change c.2 - Xp.2 = -lam * A.2 at hx2
      simp [B]
      linarith
  have hdc : -mu • B + lam • A = d - c := by
    have hcx1 := congrArg Prod.fst hcX
    have hcx2 := congrArg Prod.snd hcX
    have hdx1 := congrArg Prod.fst hdX
    have hdx2 := congrArg Prod.snd hdX
    apply Prod.ext
    · change (-mu) * B.1 + lam * A.1 = d.1 - c.1
      change c.1 - Xp.1 = -lam * A.1 at hcx1
      change d.1 - Xp.1 = -mu * B.1 at hdx1
      linarith
    · change (-mu) * B.2 + lam * A.2 = d.2 - c.2
      change c.2 - Xp.2 = -lam * A.2 at hcx2
      change d.2 - Xp.2 = -mu * B.2 at hdx2
      linarith
  have hcd : -lam • A + mu • B = c - d := by
    have hcx1 := congrArg Prod.fst hcX
    have hcx2 := congrArg Prod.snd hcX
    have hdx1 := congrArg Prod.fst hdX
    have hdx2 := congrArg Prod.snd hdX
    apply Prod.ext
    · change (-lam) * A.1 + mu * B.1 = c.1 - d.1
      change c.1 - Xp.1 = -lam * A.1 at hcx1
      change d.1 - Xp.1 = -mu * B.1 at hdx1
      linarith
    · change (-lam) * A.2 + mu * B.2 = c.2 - d.2
      change c.2 - Xp.2 = -lam * A.2 at hcx2
      change d.2 - Xp.2 = -mu * B.2 at hdx2
      linarith
  have had : A + mu • B = a - d := by
    have hx1 := congrArg Prod.fst hdX
    have hx2 := congrArg Prod.snd hdX
    apply Prod.ext
    · change A.1 + mu * B.1 = a.1 - d.1
      change d.1 - Xp.1 = -mu * B.1 at hx1
      simp [A]
      linarith
    · change A.2 + mu * B.2 = a.2 - d.2
      change d.2 - Xp.2 = -mu * B.2 at hx2
      simp [A]
      linarith
  have ha' : 0 < dot (B - A) (-mu • B - A) := by
    rw [hba, hda]
    exact ha
  have hb' : 0 < dot (A - B) (-lam • A - B) := by
    rw [hab, hcb]
    exact hb
  have hc' : 0 < dot (B + lam • A) (-mu • B + lam • A) := by
    rw [hbc, hdc]
    exact hc
  have hd' : 0 < dot (-lam • A + mu • B) (A + mu • B) := by
    rw [hcd, had]
    exact hd
  let D := lam * dot A A - mu * dot B B
  have hleft :
      0 < dot (B + lam • A) (-mu • B + lam • A) +
        lam * dot (B - A) (-mu • B - A) :=
    add_pos hc' (mul_pos hlam ha')
  have hleftId :
      dot (B + lam • A) (-mu • B + lam • A) +
          lam * dot (B - A) (-mu • B - A) = (lam + 1) * D := by
    simp [D, dot]
    ring
  have hD : 0 < D := by
    rw [hleftId] at hleft
    rcases mul_pos_iff.mp hleft with hpos | hneg
    · exact hpos.2
    · linarith
  have hright :
      0 < dot (-lam • A + mu • B) (A + mu • B) +
        mu * dot (A - B) (-lam • A - B) :=
    add_pos hd' (mul_pos hmu hb')
  have hrightId :
      dot (-lam • A + mu • B) (A + mu • B) +
          mu * dot (A - B) (-lam • A - B) = -(mu + 1) * D := by
    simp [D, dot]
    ring
  rw [hrightId] at hright
  have hnegative : -(mu + 1) * D < 0 := mul_neg_of_neg_of_pos (by linarith) hD
  linarith

/-- **Same-half-plane two-circle uniqueness.** Two points with the same
distances to distinct centers coincide if both are in the same open
half-plane bounded by the line of centers. -/
theorem same_half_plane_two_circle_unique
    {a b p q : Point ℝ} (hab : a ≠ b)
    (hap : sqDist a p = sqDist a q)
    (hbp : sqDist b p = sqDist b q)
    (hp : InLeftOpenHalfPlane a b p)
    (hq : InLeftOpenHalfPlane a b q) : p = q := by
  let ac := toComplex a
  let bc := toComplex b
  let pc := toComplex p
  let qc := toComplex q
  have habc : ac ≠ bc := by
    intro heq
    apply hab
    apply Prod.ext
    · exact congrArg Complex.re heq
    · exact congrArg Complex.im heq
  let vx := bc.re - ac.re
  let vy := bc.im - ac.im
  let px := pc.re - ac.re
  let py := pc.im - ac.im
  let qx := qc.re - ac.re
  let qy := qc.im - ac.im
  let dp := vx * px + vy * py
  let dq := vx * qx + vy * qy
  let cp := vx * py - vy * px
  let cq := vx * qy - vy * qx
  have hnorm : px ^ 2 + py ^ 2 = qx ^ 2 + qy ^ 2 := by
    simpa [sqDist, ac, pc, qc, toComplex, px, py, qx, qy] using hap
  have hdot : dp = dq := by
    dsimp [sqDist, ac, bc, pc, qc, toComplex, vx, vy, px, py, qx, qy, dp, dq]
      at hap hbp ⊢
    nlinarith
  have hlagP : dp ^ 2 + cp ^ 2 = (vx ^ 2 + vy ^ 2) * (px ^ 2 + py ^ 2) := by
    dsimp [dp, cp]
    ring
  have hlagQ : dq ^ 2 + cq ^ 2 = (vx ^ 2 + vy ^ 2) * (qx ^ 2 + qy ^ 2) := by
    dsimp [dq, cq]
    ring
  have hcrossSq : cp ^ 2 = cq ^ 2 := by
    rw [hdot] at hlagP
    nlinarith [hlagP, hlagQ, hnorm]
  have hcp : 0 < cp := by
    simpa [InLeftOpenHalfPlane, turn, ac, bc, pc, toComplex, vx, vy, px, py, cp]
      using hp
  have hcq : 0 < cq := by
    simpa [InLeftOpenHalfPlane, turn, ac, bc, qc, toComplex, vx, vy, qx, qy, cq]
      using hq
  have hcross : cp = cq := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcrossSq with heq | heq
    · exact heq
    · rw [heq] at hcp
      exact (not_lt_of_ge (neg_nonpos.mpr hcq.le) hcp).elim
  have hv : 0 < vx ^ 2 + vy ^ 2 := by
    have hba : bc - ac ≠ 0 := sub_ne_zero.mpr habc.symm
    have hnormPos := Complex.normSq_pos.mpr hba
    simpa [Complex.normSq_apply, vx, vy, pow_two] using hnormPos
  have hx : px = qx := by
    have hid : (vx ^ 2 + vy ^ 2) * (px - qx) =
        vx * (dp - dq) - vy * (cp - cq) := by
      dsimp [dp, dq, cp, cq]
      ring
    have hmul : (vx ^ 2 + vy ^ 2) * (px - qx) = 0 := by
      rw [hid, hdot, hcross]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hv.ne')
  have hy : py = qy := by
    have hid : (vx ^ 2 + vy ^ 2) * (py - qy) =
        vy * (dp - dq) + vx * (cp - cq) := by
      dsimp [dp, dq, cp, cq]
      ring
    have hmul : (vx ^ 2 + vy ^ 2) * (py - qy) = 0 := by
      rw [hid, hdot, hcross]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hv.ne')
  apply Prod.ext
  · dsimp [px, qx, pc, qc, ac, toComplex] at hx
    linarith
  · dsimp [py, qy, pc, qc, ac, toComplex] at hy
    linarith

/- ### Dot Product, Cross Between, and Unwrapped Cyclic Turns -/

/-- A failed endpoint cover gives a strict acute-angle dot product, provided
the polygon side used by that cover is nondegenerate. -/
theorem dot_pos_of_sqDist_le
    {a b p : Point ℝ} (hap : a ≠ p)
    (hshort : sqDist p b ≤ sqDist a b) :
    0 < dot (b - a) (p - a) := by
  have hap2 := sqDist_pos_of_ne hap
  have hid :
      2 * dot (b - a) (p - a) = sqDist a p + sqDist a b - sqDist p b := by
    simp [dot, sqDist]
    ring
  nlinarith

theorem dot_self_pos_of_cross_pos_left
    {u v : Point ℝ} (hcross : 0 < cross u v) : 0 < dot u u := by
  have h1 : 0 ≤ u.1 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ u.2 ^ 2 := sq_nonneg _
  by_contra hn
  have hle : dot u u ≤ 0 := le_of_not_gt hn
  have hu1 : u.1 = 0 := by
    simp [dot] at hle
    nlinarith
  have hu2 : u.2 = 0 := by
    simp [dot] at hle
    nlinarith
  simp [cross, hu1, hu2] at hcross

theorem dot_self_pos_of_cross_pos_right
    {u v : Point ℝ} (hcross : 0 < cross u v) : 0 < dot v v := by
  have hneg : 0 < cross (-v) u := by
    dsimp [cross] at hcross ⊢
    nlinarith
  simpa [dot] using dot_self_pos_of_cross_pos_left hneg

/-- A ray strictly between two rays in an open half-plane is their positive
linear combination. This determinant identity transfers an acute endpoint
inequality to the intermediate ray. -/
theorem dot_pos_of_cross_between_left
    {u w v : Point ℝ}
    (huw : 0 < cross u w) (hwv : 0 < cross w v) (huv : 0 < cross u v)
    (hacute : 0 < dot u v) : 0 < dot u w := by
  have huu := dot_self_pos_of_cross_pos_left huw
  have hsum : 0 < cross w v * dot u u + cross u w * dot u v :=
    add_pos (mul_pos hwv huu) (mul_pos huw hacute)
  have hid :
      cross u v * dot u w = cross w v * dot u u + cross u w * dot u v := by
    simp [cross, dot]
    ring
  rw [← hid] at hsum
  rcases mul_pos_iff.mp hsum with hpos | hneg
  · exact hpos.2
  · linarith

theorem dot_pos_of_cross_between_right
    {u w v : Point ℝ}
    (huw : 0 < cross u w) (hwv : 0 < cross w v) (huv : 0 < cross u v)
    (hacute : 0 < dot u v) : 0 < dot v w := by
  have hvv := dot_self_pos_of_cross_pos_right hwv
  have hsum : 0 < cross w v * dot v u + cross u w * dot v v := by
    have hsymm : dot v u = dot u v := by simp [dot]; ring
    rw [hsymm]
    exact add_pos (mul_pos hwv hacute) (mul_pos huw hvv)
  have hid :
      cross u v * dot v w = cross w v * dot v u + cross u w * dot v v := by
    simp [cross, dot]
    ring
  rw [← hid] at hsum
  rcases mul_pos_iff.mp hsum with hpos | hneg
  · exact hpos.2
  · linarith

theorem cross_trans_of_common_half_plane
    {e u v w : Point ℝ}
    (heu : 0 < cross e u) (hev : 0 < cross e v) (hew : 0 < cross e w)
    (huv : 0 < cross u v) (hvw : 0 < cross v w) : 0 < cross u w := by
  have hsum : 0 < cross e w * cross u v + cross e u * cross v w :=
    add_pos (mul_pos hew huv) (mul_pos heu hvw)
  have hid :
      cross e v * cross u w = cross e w * cross u v + cross e u * cross v w := by
    simp [cross]
    ring
  rw [← hid] at hsum
  rcases mul_pos_iff.mp hsum with hpos | hneg
  · exact hpos.2
  · linarith

/-- Positive consecutive turns are transitive while the whole chain stays in
one open half-plane. -/
theorem positive_cross_chain
    (V : ℕ → Point ℝ) (N : ℕ)
    (hbase : ∀ r, 1 < r → r ≤ N → 0 < cross (V 1) (V r))
    (hstep : ∀ r, 1 ≤ r → r < N → 0 < cross (V r) (V (r + 1)))
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hkN : k ≤ N) :
    0 < cross (V j) (V k) := by
  have hjk' : j + 1 ≤ k := by omega
  revert hkN
  induction k, hjk' using Nat.le_induction with
  | base =>
      intro hbound
      exact hstep j hj (by omega)
  | succ k hle ih =>
      intro hbound
      by_cases hj1 : j = 1
      · subst j
        exact hbase (k + 1) (by omega) hbound
      · apply cross_trans_of_common_half_plane (e := V 1) (v := V k)
        · exact hbase j (by omega) (by omega)
        · exact hbase k (by omega) (by omega)
        · exact hbase (k + 1) (by omega) hbound
        · exact ih (by omega) (by omega)
        · exact hstep k (by omega) (by omega)

theorem unwrapped_step_turn_pos
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) {r : ℕ}
    (hr1 : 1 ≤ r) (hrN : r < n - 1) :
    0 < turn (P 0) (P (Fin.ofNat n r)) (P (Fin.ofNat n (r + 1))) := by
  have hrn : r < n := by omega
  have hrsn : r + 1 < n := by omega
  let ir : Fin n := ⟨r, hrn⟩
  let irs : Fin n := ⟨r + 1, hrsn⟩
  have hir : Fin.ofNat n r = ir := by
    apply Fin.ext
    simp [ir, Fin.ofNat, Nat.mod_eq_of_lt hrn]
  have hirs : Fin.ofNat n (r + 1) = irs := by
    apply Fin.ext
    simp [irs, Fin.ofNat, Nat.mod_eq_of_lt hrsn]
  have hnext : cyclicNext ir = irs := by
    apply Fin.ext
    simp [ir, irs, cyclicNext, Fin.add_def, Nat.mod_eq_of_lt hrsn]
  have hzero : (0 : Fin n) ≠ ir := by
    intro heq
    have := congrArg Fin.val heq
    simp [ir] at this
    omega
  have hzeroNext : (0 : Fin n) ≠ cyclicNext ir := by
    rw [hnext]
    intro heq
    have := congrArg Fin.val heq
    change 0 = r + 1 at this
    omega
  have hturn := hConvex ir 0 hzero hzeroNext
  rw [hnext, ← hir, ← hirs] at hturn
  rw [← turn_cyclic] at hturn
  exact hturn

/-- The boundary-half-plane definition of cyclic strict convexity implies
positive orientation for every three labels in increasing order from zero. -/
theorem cyclic_strict_convex_turn_zero_of_lt
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) {j k : Fin n}
    (hj : 0 < j) (hjk : j < k) : 0 < turn (P 0) (P j) (P k) := by
  have hn : 2 < n := by omega
  let V : ℕ → Point ℝ := fun r ↦ P (Fin.ofNat n r) - P 0
  have hbase : ∀ r, 1 < r → r ≤ n - 1 → 0 < cross (V 1) (V r) := by
    intro r hr1 hrN
    have hrn : r < n := by omega
    have h1n : 1 < n := by omega
    have hirVal : (Fin.ofNat n r).val = r := by
      simp [Fin.ofNat, Nat.mod_eq_of_lt hrn]
    have hi1Val : (Fin.ofNat n 1).val = 1 := by
      simp [Fin.ofNat, Nat.mod_eq_of_lt h1n]
    have hi1 : Fin.ofNat n 1 = cyclicNext (0 : Fin n) := by
      apply Fin.ext
      simp [cyclicNext, Nat.mod_eq_of_lt h1n]
    have hir0 : Fin.ofNat n r ≠ (0 : Fin n) := by
      intro heq
      have := congrArg Fin.val heq
      change (Fin.ofNat n r).val = 0 at this
      rw [hirVal] at this
      omega
    have hir1 : Fin.ofNat n r ≠ cyclicNext (0 : Fin n) := by
      rw [← hi1]
      intro heq
      have := congrArg Fin.val heq
      change (Fin.ofNat n r).val = (Fin.ofNat n 1).val at this
      rw [hirVal, hi1Val] at this
      omega
    have hturn := hConvex 0 (Fin.ofNat n r) hir0 hir1
    rw [← hi1] at hturn
    simpa [V, turn, cross] using hturn
  have hstep : ∀ r, 1 ≤ r → r < n - 1 → 0 < cross (V r) (V (r + 1)) := by
    intro r hr1 hrN
    have hturn := unwrapped_step_turn_pos hConvex hr1 hrN
    simpa [V, turn, cross] using hturn
  have hjVal : (Fin.ofNat n j.val).val = j.val := by
    simp [Fin.ofNat, Nat.mod_eq_of_lt j.isLt]
  have hkVal : (Fin.ofNat n k.val).val = k.val := by
    simp [Fin.ofNat, Nat.mod_eq_of_lt k.isLt]
  have hjEq : Fin.ofNat n j.val = j := Fin.ext hjVal
  have hkEq : Fin.ofNat n k.val = k := Fin.ext hkVal
  have hcross := positive_cross_chain V (n - 1) hbase hstep
    (j := j.val) (k := k.val) (by omega) hjk (by omega)
  dsimp [V] at hcross
  simpa [turn, cross, hjEq, hkEq] using hcross

/-- Relabel a cyclic configuration so that `base` becomes index zero. -/
def cyclicRotate
    {K : Type*} {n : ℕ} [_nonzero : NeZero n]
    (P : Fin n → Point K) (base : Fin n) : Fin n → Point K :=
  fun i ↦ P (base + i)

theorem cyclic_strict_convex_rotate
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) (base : Fin n) :
    CyclicStrictConvex (cyclicRotate P base) := by
  intro i j hji hjnext
  have hnext : base + cyclicNext i = cyclicNext (base + i) := by
    simp only [cyclicNext]
    abel
  change 0 < turn (P (base + i)) (P (base + cyclicNext i)) (P (base + j))
  rw [hnext]
  apply hConvex (base + i) (base + j)
  · intro heq
    exact hji (add_left_cancel heq)
  · intro heq
    apply hjnext
    apply add_left_cancel (a := base)
    rw [hnext]
    exact heq

/-- Positive orientation for any three vertices described by increasing
cyclic offsets from an arbitrary base vertex. -/
theorem cyclic_strict_convex_turn_from_offsets
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) (base : Fin n) {j k : Fin n}
    (hj : 0 < j) (hjk : j < k) :
    0 < turn (P base) (P (base + j)) (P (base + k)) := by
  have h := cyclic_strict_convex_turn_zero_of_lt
    (cyclic_strict_convex_rotate hConvex base) hj hjk
  simpa [cyclicRotate] using h

theorem cyclic_strict_convex_turn_advance
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) (base : Fin n) {j k : ℕ}
    (hj : 0 < j) (hjk : j < k) (hkn : k < n) :
    0 < turn (P base) (P (cyclicAdvance base j)) (P (cyclicAdvance base k)) := by
  have hjn : j < n := by omega
  have hjVal : (Fin.ofNat n j).val = j := by
    simp [Fin.ofNat, Nat.mod_eq_of_lt hjn]
  have hkVal : (Fin.ofNat n k).val = k := by
    simp [Fin.ofNat, Nat.mod_eq_of_lt hkn]
  apply cyclic_strict_convex_turn_from_offsets hConvex base
  · change 0 < (Fin.ofNat n j).val
    rw [hjVal]
    exact hj
  · change (Fin.ofNat n j).val < (Fin.ofNat n k).val
    rw [hjVal, hkVal]
    exact hjk

/-- Positive orientation for three increasing positions in one unwrapped
window of the cyclic order. -/
theorem cyclic_strict_convex_turn_unwrapped
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) (base : Fin n) {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hwindow : c < a + n) :
    0 < turn (P (cyclicAdvance base a)) (P (cyclicAdvance base b))
      (P (cyclicAdvance base c)) := by
  have h := cyclic_strict_convex_turn_advance hConvex (cyclicAdvance base a)
    (j := b - a) (k := c - a) (by omega) (by omega) (by omega)
  rw [cyclicAdvance_add, cyclicAdvance_add] at h
  have habEq : a + (b - a) = b := by omega
  have hacEq : a + (c - a) = c := by omega
  simpa [habEq, hacEq] using h

theorem cyclicAdvance_period
    {n : ℕ} [NeZero n] (i : Fin n) (k : ℕ) :
    cyclicAdvance i (k + n) = cyclicAdvance i k := by
  apply Fin.ext
  simp [cyclicAdvance, Fin.ofNat, Fin.val_add, Nat.add_mod]

theorem cyclicRetreat_advance_one
    {n : ℕ} [NeZero n] (i : Fin n) {k : ℕ}
    (hk : 0 < k) (hkn : k < n) :
    cyclicRetreat (cyclicAdvance i k) 1 = cyclicAdvance i (k - 1) := by
  have h1n : 1 < n := by omega
  have hcast : Fin.ofNat n (k - 1) + Fin.ofNat n 1 = Fin.ofNat n k := by
    apply Fin.ext
    have hkEq : k - 1 + 1 = k := by omega
    simp [Fin.ofNat, Fin.val_add, hkEq, Nat.mod_eq_of_lt hkn, Nat.mod_eq_of_lt h1n]
  unfold cyclicRetreat cyclicAdvance
  rw [← hcast]
  abel

theorem cyclicRetreat_advance
    {n : ℕ} [NeZero n] (i : Fin n) {k m : ℕ}
    (hmk : m ≤ k) (hkn : k < n) :
    cyclicRetreat (cyclicAdvance i k) m = cyclicAdvance i (k - m) := by
  have hmn : m < n := lt_of_le_of_lt hmk hkn
  have hsubn : k - m < n := by omega
  have hcast : Fin.ofNat n (k - m) + Fin.ofNat n m = Fin.ofNat n k := by
    apply Fin.ext
    have hkm : k - m + m = k := by omega
    simp [Fin.ofNat, Fin.val_add, Nat.mod_eq_of_lt hmn, Nat.mod_eq_of_lt hsubn,
      Nat.mod_eq_of_lt hkn, hkm]
  unfold cyclicRetreat cyclicAdvance
  rw [← hcast]
  abel

theorem cyclicRetreat_eq_advance_complement
    {n : ℕ} [NeZero n] (i : Fin n) {k : ℕ}
    (hk : 0 < k) (hkn : k < n) :
    cyclicRetreat i k = cyclicAdvance i (n - k) := by
  have hsubn : n - k < n := by omega
  have hsum : Fin.ofNat n k + Fin.ofNat n (n - k) = 0 := by
    apply Fin.ext
    have hadd : k + (n - k) = n := by omega
    simp [Fin.ofNat, Fin.val_add, Nat.mod_eq_of_lt hkn, Nat.mod_eq_of_lt hsubn,
      hadd]
  have hneg : -Fin.ofNat n k = Fin.ofNat n (n - k) := by
    calc
      -Fin.ofNat n k = (Fin.ofNat n k + Fin.ofNat n (n - k)) - Fin.ofNat n k := by
        rw [hsum]
        abel
      _ = Fin.ofNat n (n - k) := by abel
  unfold cyclicRetreat cyclicAdvance
  rw [sub_eq_add_neg, hneg]

theorem cyclicAdvance_one_eq_next
    {n : ℕ} [NeZero n] (i : Fin n) : cyclicAdvance i 1 = cyclicNext i := by
  unfold cyclicAdvance cyclicNext
  have hOne : Fin.ofNat n 1 = (1 : Fin n) := by
    apply Fin.ext
    simp
  rw [hOne]

theorem cyclicRetreat_one_eq_prev
    {n : ℕ} [NeZero n] (i : Fin n) : cyclicRetreat i 1 = cyclicPrev i := by
  unfold cyclicRetreat cyclicPrev
  have hOne : Fin.ofNat n 1 = (1 : Fin n) := by
    apply Fin.ext
    simp
  rw [hOne]

theorem cyclicNext_retreat_one
    {n : ℕ} [NeZero n] (i : Fin n) : cyclicNext (cyclicRetreat i 1) = i := by
  rw [cyclicRetreat_one_eq_prev, cyclicNext_prev]

theorem cyclicAdvance_ne_of_lt
    {n : ℕ} [NeZero n] (i : Fin n) {a b : ℕ}
    (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    cyclicAdvance i a ≠ cyclicAdvance i b := by
  intro heq
  unfold cyclicAdvance at heq
  have hoff : Fin.ofNat n a = Fin.ofNat n b := add_left_cancel heq
  have hval : a = b := by
    simpa [Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
      congrArg Fin.val hoff
  exact hab hval

theorem fin_ofNat_val
    {n : ℕ} [NeZero n] (k : Fin n) : Fin.ofNat n k.val = k := by
  apply Fin.ext
  simp

theorem cyclic_strict_convex_turn_of_lt
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) :
    0 < turn (P i) (P j) (P k) := by
  have h := cyclic_strict_convex_turn_unwrapped hConvex 0
    (a := i.val) (b := j.val) (c := k.val) hij hjk (by omega)
  simpa [cyclicAdvance, fin_ofNat_val] using h

theorem cyclic_strict_convex_quad_unwrapped
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) (base : Fin n) {a b c d : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hdn : d < a + n) :
    StrictConvexQuad (P (cyclicAdvance base a)) (P (cyclicAdvance base b))
      (P (cyclicAdvance base c)) (P (cyclicAdvance base d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact cyclic_strict_convex_turn_unwrapped hConvex base hab hbc (by omega)
  · exact cyclic_strict_convex_turn_unwrapped hConvex base hab (by omega) hdn
  · exact cyclic_strict_convex_turn_unwrapped hConvex base hbc hcd (by omega)
  · have h := cyclic_strict_convex_turn_unwrapped hConvex base
      (a := c) (b := d) (c := a + n) hcd hdn (by omega)
    rw [cyclicAdvance_period base a] at h
    exact h

theorem cyclic_strict_convex_quad_of_lt
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    StrictConvexQuad (P i) (P j) (P k) (P l) := by
  have h := cyclic_strict_convex_quad_unwrapped hConvex 0
    (a := i.val) (b := j.val) (c := k.val) (d := l.val) hij hjk hkl (by omega)
  simpa [cyclicAdvance, fin_ofNat_val] using h

theorem cyclic_strict_convex_injective
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) (hn : 3 ≤ n) :
    Function.Injective P := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  by_cases h1 : i.val > 0
  · have hturn := cyclic_strict_convex_turn_of_lt hConvex
      (i := ⟨0, by omega⟩) (j := i) (k := j) h1 hlt
    rw [hij, turn_self_right] at hturn
    exact lt_irrefl 0 hturn
  · by_cases h2 : j.val + 1 < n
    · have hturn := cyclic_strict_convex_turn_of_lt hConvex
        (i := i) (j := j) (k := ⟨j.val + 1, h2⟩) hlt (Nat.lt_succ_self _)
      rw [hij, turn_self_left] at hturn
      exact lt_irrefl 0 hturn
    · have hi0 : i.val = 0 := by omega
      have hj : j.val = n - 1 := by omega
      have hmid : i < (⟨1, by omega⟩ : Fin n) ∧ (⟨1, by omega⟩ : Fin n) < j := by
        constructor <;> [change i.val < 1; change 1 < j.val] <;> omega
      have hturn := cyclic_strict_convex_turn_of_lt hConvex hmid.1 hmid.2
      rw [hij, turn_self_mid] at hturn
      exact lt_irrefl 0 hturn

/- ### Obtuse Angle & Distance Law at Middle Equidistant Vertex -/

/-- Polynomial identity relating the interior angle at `b` to squared distances from `u`. -/
theorem equidistant_mid_identity (u a b c : Point ℝ) :
    let A := sub a u
    let B := sub b u
    let C := sub c u
    let α := cross B C
    let β := cross A C
    let γ := cross A B
    2 * turn u a c * dot (sub a b) (sub c b) + turn a b c * dot (add A C) (add A C) =
      (β + α - γ) * (sqDist u b - sqDist u a) + (β - α + γ) * (sqDist u b - sqDist u c) := by
  dsimp only
  unfold turn dot cross sqDist sub add
  ring

/-- At the middle vertex `b` of three vertices `a, b, c` equidistant from `u` with
`0 < turn u a c` and `0 < turn a b c`, the angle `∠ a b c` is strictly obtuse. -/
theorem dot_neg_of_equidistant_mid {u a b c : Point ℝ}
    (huac : 0 < turn u a c) (habc : 0 < turn a b c)
    (hab : sqDist u a = sqDist u b) (hbc : sqDist u b = sqDist u c) :
    dot (sub a b) (sub c b) < 0 := by
  let A := sub a u
  let C := sub c u
  have hAC_ne : add A C ≠ (0, 0) := by
    intro hzero
    have h1 : a.1 - u.1 + (c.1 - u.1) = 0 := congrArg Prod.fst hzero
    have h2 : a.2 - u.2 + (c.2 - u.2) = 0 := congrArg Prod.snd hzero
    have hturn0 : turn u a c = 0 := by
      unfold turn
      linear_combination (a.1 - u.1) * h2 - (a.2 - u.2) * h1
    linarith
  have hAC_pos : 0 < dot (add A C) (add A C) := dot_self_pos_of_ne_zero hAC_ne
  have hid := equidistant_mid_identity u a b c
  dsimp only at hid
  have hba : sqDist u b - sqDist u a = 0 := by linarith
  have hbc' : sqDist u b - sqDist u c = 0 := by linarith
  rw [hba, hbc', mul_zero, mul_zero, add_zero] at hid
  have hterm : 0 < turn a b c * dot (add A C) (add A C) := mul_pos habc hAC_pos
  have hneg : 2 * turn u a c * dot (sub a b) (sub c b) < 0 := by linarith
  nlinarith

/-- Contrapositive of `dot_pos_of_cross_between_left` (allowing `w = v` via `0 ≤ cross w v`). -/
theorem dot_neg_of_cross_between_left {u v w : Point ℝ}
    (hdot : dot u v < 0) (huv : 0 < cross u v)
    (hvw : 0 ≤ cross v w) (huw : 0 < cross u w) :
    dot u w < 0 := by
  have huu : 0 ≤ dot u u := dot_self_nonneg u
  have hid : cross u v * dot u w = cross u w * dot u v - cross v w * dot u u := by
    unfold cross dot
    ring
  have h1 : cross u w * dot u v < 0 := mul_neg_of_pos_of_neg huw hdot
  have h2 : 0 ≤ cross v w * dot u u := mul_nonneg hvw huu
  have hprod : cross u v * dot u w < 0 := by linarith
  nlinarith

/-- Contrapositive of `dot_pos_of_cross_between_right` (allowing `w = u` via `0 ≤ cross w u`). -/
theorem dot_neg_of_cross_between_right {u v w : Point ℝ}
    (hdot : dot u v < 0) (huv : 0 < cross u v)
    (hwu : 0 ≤ cross w u) (hwv : 0 < cross w v) :
    dot w v < 0 := by
  have hvv : 0 ≤ dot v v := dot_self_nonneg v
  have hid : cross u v * dot w v = cross w v * dot u v - cross w u * dot v v := by
    unfold cross dot
    ring
  have h1 : cross w v * dot u v < 0 := mul_neg_of_pos_of_neg hwv hdot
  have h2 : 0 ≤ cross w u * dot v v := mul_nonneg hwu hvv
  have hprod : cross u v * dot w v < 0 := by linarith
  nlinarith

/-- Propagating obtuseness `dot (sub a b) (sub c b) < 0` to inner boundary rays `b ⟶ p` and `b ⟶ q`
when `a, p, b, q, c` are in counterclockwise order (`a = p` or `a < p < b`, and `q = c` or `b < q < c`). -/
theorem dot_neg_of_cross_between {a p b q c : Point ℝ}
    (hdot : dot (sub a b) (sub c b) < 0)
    (habc : 0 < turn a b c)
    (hapb : 0 ≤ turn a p b)
    (hpbc : 0 < turn p b c)
    (hpbq : 0 < turn p b q)
    (hbqc : 0 ≤ turn b q c) :
    dot (sub p b) (sub q b) < 0 := by
  have hCA : 0 < cross (sub c b) (sub a b) := by
    have : cross (sub c b) (sub a b) = turn a b c := by unfold cross turn sub; ring
    linarith
  have hAP : 0 ≤ cross (sub a b) (sub p b) := by
    have : cross (sub a b) (sub p b) = turn a p b := by unfold cross turn sub; ring
    linarith
  have hCP : 0 < cross (sub c b) (sub p b) := by
    have : cross (sub c b) (sub p b) = turn p b c := by unfold cross turn sub; ring
    linarith
  have hQP : 0 < cross (sub q b) (sub p b) := by
    have : cross (sub q b) (sub p b) = turn p b q := by unfold cross turn sub; ring
    linarith
  have hQC : 0 ≤ cross (sub q b) (sub c b) := by
    have : cross (sub q b) (sub c b) = turn b q c := by unfold cross turn sub; ring
    linarith
  have hdotCA : dot (sub c b) (sub a b) < 0 := by
    rw [dot_comm]
    exact hdot
  have hCP_dot : dot (sub c b) (sub p b) < 0 :=
    dot_neg_of_cross_between_left hdotCA hCA hAP hCP
  have hQP_dot : dot (sub q b) (sub p b) < 0 :=
    dot_neg_of_cross_between_right hCP_dot hCP hQC hQP
  rw [dot_comm]
  exact hQP_dot

/-- Variant of `dot_neg_of_cross_between` with `turn b c p` and `turn b q p`. -/
theorem dot_neg_of_cross_between' {a p b q c : Point ℝ}
    (hdot : dot (sub a b) (sub c b) < 0)
    (hbca : 0 < turn b c a)
    (hapb : 0 ≤ turn a p b)
    (hbcp : 0 < turn b c p)
    (hbqp : 0 < turn b q p)
    (hbqc : 0 ≤ turn b q c) :
    dot (sub p b) (sub q b) < 0 := by
  apply dot_neg_of_cross_between hdot _ hapb _ _ hbqc
  · rw [turn_cyclic]; exact hbca
  · rw [turn_cyclic]; exact hbcp
  · rw [turn_cyclic]; exact hbqp

/-- Unwrapped polygon version of `dot_neg_of_cross_between`: if `a ≤ p < b < q ≤ c < a + n`
and the angle at `b` between `a` and `c` is obtuse, then the angle at `b` between `p` and `q`
is also obtuse. -/
theorem dot_neg_of_unwrapped_between
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) (base : Fin n) {a p b q c : ℕ}
    (hap : a ≤ p) (hpb : p < b) (hbq : b < q) (hqc : q ≤ c) (hcn : c < a + n)
    (hdot : dot (sub (P (cyclicAdvance base a)) (P (cyclicAdvance base b)))
      (sub (P (cyclicAdvance base c)) (P (cyclicAdvance base b))) < 0) :
    dot (sub (P (cyclicAdvance base p)) (P (cyclicAdvance base b)))
      (sub (P (cyclicAdvance base q)) (P (cyclicAdvance base b))) < 0 := by
  apply dot_neg_of_cross_between hdot
  · exact cyclic_strict_convex_turn_unwrapped hConvex base (by omega) (by omega) hcn
  · rcases eq_or_lt_of_le hap with rfl | hlt
    · simp
    · exact le_of_lt (cyclic_strict_convex_turn_unwrapped hConvex base hlt hpb (by omega))
  · exact cyclic_strict_convex_turn_unwrapped hConvex base hpb (by omega) (by omega)
  · exact cyclic_strict_convex_turn_unwrapped hConvex base hpb hbq (by omega)
  · rcases eq_or_lt_of_le hqc with rfl | hlt
    · simp
    · exact le_of_lt (cyclic_strict_convex_turn_unwrapped hConvex base hbq hlt (by omega))

/-- `Fin n` version of `dot_neg_of_unwrapped_between`. -/
theorem dot_neg_of_lt_between
    {n : ℕ} [NeZero n] {P : Fin n → Point ℝ}
    (hConvex : CyclicStrictConvex P) {a p b q c : Fin n}
    (hap : a ≤ p) (hpb : p < b) (hbq : b < q) (hqc : q ≤ c)
    (hdot : dot (sub (P a) (P b)) (sub (P c) (P b)) < 0) :
    dot (sub (P p) (P b)) (sub (P q) (P b)) < 0 := by
  have h := dot_neg_of_unwrapped_between hConvex 0
    (a := a.val) (p := p.val) (b := b.val) (q := q.val) (c := c.val)
    hap hpb hbq hqc (by omega)
    (by simpa [cyclicAdvance, fin_ofNat_val] using hdot)
  simpa [cyclicAdvance, fin_ofNat_val] using h

/-- Cosine law in polynomial form: an obtuse angle at `b` forces `sqDist p b + sqDist b q < sqDist p q`
and all resulting strict distance and acute-base-angle inequalities. -/
theorem sqDist_add_lt_of_dot_neg {p b q : Point ℝ}
    (h : dot (sub p b) (sub q b) < 0) :
    sqDist p b + sqDist b q < sqDist p q := by
  have hid : sqDist p q = sqDist p b + sqDist b q - 2 * dot (sub p b) (sub q b) := by
    unfold sqDist dot sub
    ring
  linarith

theorem sqDist_gt_of_dot_neg {p b q : Point ℝ}
    (h : dot (sub p b) (sub q b) < 0) :
    sqDist p b + sqDist b q < sqDist p q ∧
      sqDist p b < sqDist p q ∧
      sqDist q b < sqDist q p ∧
      0 < dot (sub b p) (sub q p) ∧
      0 < dot (sub b q) (sub p q) := by
  have hsum := sqDist_add_lt_of_dot_neg h
  have hpb : 0 ≤ sqDist p b := sqDist_nonneg p b
  have hbq : 0 ≤ sqDist b q := sqDist_nonneg b q
  have hqb : sqDist q b = sqDist b q := sqDist_comm q b
  have hqp : sqDist q p = sqDist p q := sqDist_comm q p
  have hdot1 : dot (sub b p) (sub q p) = sqDist p b - dot (sub p b) (sub q b) := by
    unfold dot sqDist sub
    ring
  have hdot2 : dot (sub b q) (sub p q) = sqDist b q - dot (sub p b) (sub q b) := by
    unfold dot sqDist sub
    ring
  refine ⟨hsum, by linarith, by linarith, by linarith, by linarith⟩

end Erdos97
