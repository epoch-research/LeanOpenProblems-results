import FormalConjecturesUtil

/-!
# Exact geometry for the 5-color Hadwiger–Nelson disproof
-/

open SimpleGraph
open scoped EuclideanGeometry

namespace Erdos508

abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- A proper 5-coloring of the Euclidean plane under unit distance. -/
def PlaneColoring5 (c : R2 → Fin 5) : Prop :=
  ∀ ⦃p q : R2⦄, dist p q = 1 → c p ≠ c q

lemma PlaneColoring5.pullback {c : R2 → Fin 5} (hc : PlaneColoring5 c)
    (motion : R2 → R2) (hdist : ∀ p q, dist (motion p) (motion q) = dist p q) :
    PlaneColoring5 (fun p => c (motion p)) := by
  intro p q hpq
  apply hc
  rw [hdist]
  exact hpq

theorem disproof_of_no_planeColoring5 (h : ∀ c : R2 → Fin 5, ¬ PlaneColoring5 c) :
    (UnitDistancePlaneGraph Set.univ).chromaticNumber ≠ 5 := by
  intro h5
  have hcol : (UnitDistancePlaneGraph Set.univ).Colorable 5 := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, h5]
    norm_num
  obtain ⟨col⟩ := hcol
  apply h (fun p => col ⟨p, Set.mem_univ p⟩)
  intro p q hpq
  exact col.valid hpq

lemma sqrt_three_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- Integer coordinates for the quadratic field `ℚ(√3, √11)` used by the Parts graph:
`((a + b * √33) / 12, (3 * c + d * √33) / (12 * √3))`. -/
structure PartsPoint where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace PartsPoint

def zero : PartsPoint := ⟨0, 0, 0, 0⟩

def add (p q : PartsPoint) : PartsPoint :=
  ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩

def sub (p q : PartsPoint) : PartsPoint :=
  ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d⟩

def neg (p : PartsPoint) : PartsPoint :=
  ⟨-p.a, -p.b, -p.c, -p.d⟩

/-- The `√33 ↦ -√33` Galois conjugate (`col_p` in `L_0`). -/
def colP (p : PartsPoint) : PartsPoint :=
  ⟨p.a, -p.b, p.c, -p.d⟩

/-- Rational coefficient of 144 times the squared norm. -/
def normNumerator (p : PartsPoint) : Int :=
  p.a ^ 2 + 33 * p.b ^ 2 + 3 * p.c ^ 2 + 11 * p.d ^ 2

/-- Coefficient of `2 * sqrt 33` in 144 times the squared norm. -/
def radicalCoefficient (p : PartsPoint) : Int := p.a * p.b + p.c * p.d

/-- Exact decidable test that an integer coordinate vector has length 1. -/
def IsUnit (p : PartsPoint) : Bool :=
  decide (p.normNumerator = 144 ∧ p.radicalCoefficient = 0)

lemma isUnit_iff (p : PartsPoint) :
    p.IsUnit ↔ p.normNumerator = 144 ∧ p.radicalCoefficient = 0 := by
  simp [IsUnit]

/-- Exact decidable test that an integer coordinate vector has length 2 (`2² * 144 = 576`). -/
def IsD2 (p : PartsPoint) : Bool :=
  decide (p.normNumerator = 576 ∧ p.radicalCoefficient = 0)

lemma isD2_iff (p : PartsPoint) :
    p.IsD2 ↔ p.normNumerator = 576 ∧ p.radicalCoefficient = 0 := by
  simp [IsD2]

/-- Exact decidable test that an integer coordinate vector has length `√(11/3)` (`(11/3) * 144 = 528`). -/
def IsG11 (p : PartsPoint) : Bool :=
  decide (p.normNumerator = 528 ∧ p.radicalCoefficient = 0)

lemma isG11_iff (p : PartsPoint) :
    p.IsG11 ↔ p.normNumerator = 528 ∧ p.radicalCoefficient = 0 := by
  simp [IsG11]

/-- Exact decidable test for an `A_+ ∪ A_-` vector (`normNumerator = 408`, `a*d = 3*b*c`, `a^2 - 33*b^2 + 3*c^2 - 11*d^2 = -384`). -/
def IsAux (p : PartsPoint) : Bool :=
  decide (p.normNumerator = 408 ∧ p.a * p.d = 3 * p.b * p.c ∧
    p.a ^ 2 - 33 * p.b ^ 2 + 3 * p.c ^ 2 - 11 * p.d ^ 2 = -384)

lemma isAux_iff (p : PartsPoint) :
    p.IsAux ↔ p.normNumerator = 408 ∧ p.a * p.d = 3 * p.b * p.c ∧
      p.a ^ 2 - 33 * p.b ^ 2 + 3 * p.c ^ 2 - 11 * p.d ^ 2 = -384 := by
  simp [IsAux]

/-- Embed exact certificate coordinates in the Euclidean plane. -/
noncomputable def toR2 (p : PartsPoint) : R2 :=
  WithLp.toLp 2
    ![((p.a : ℝ) + (p.b : ℝ) * Real.sqrt 33) / 12,
      (3 * (p.c : ℝ) + (p.d : ℝ) * Real.sqrt 33) / (12 * Real.sqrt 3)]

@[simp] lemma toR2_zero_coord (p : PartsPoint) :
    p.toR2 0 = ((p.a : ℝ) + (p.b : ℝ) * Real.sqrt 33) / 12 := rfl

@[simp] lemma toR2_one_coord (p : PartsPoint) :
    p.toR2 1 =
      (3 * (p.c : ℝ) + (p.d : ℝ) * Real.sqrt 33) / (12 * Real.sqrt 3) := rfl

@[simp] lemma toR2_zero : (zero.toR2 : R2) = 0 := by
  ext i
  fin_cases i <;> simp [zero, toR2]

lemma toR2_add (p q : PartsPoint) : (p.add q).toR2 = p.toR2 + q.toR2 := by
  ext i
  fin_cases i <;> simp [add, toR2] <;> ring

lemma toR2_sub (p q : PartsPoint) : (p.sub q).toR2 = p.toR2 - q.toR2 := by
  ext i
  fin_cases i <;> simp [sub, toR2] <;> ring

lemma toR2_neg (p : PartsPoint) : p.neg.toR2 = -p.toR2 := by
  ext i
  fin_cases i <;> simp [neg, toR2] <;> ring

lemma dist_sq (p q : PartsPoint) :
    dist p.toR2 q.toR2 ^ 2 =
      ((p.sub q).normNumerator : ℝ) / 144 +
        2 * ((p.sub q).radicalCoefficient : ℝ) * Real.sqrt 33 / 144 := by
  rw [PiLp.dist_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, toR2_zero_coord, toR2_one_coord, Real.dist_eq, sq_abs]
  have hs33 : Real.sqrt 33 * Real.sqrt 33 = 33 :=
    Real.mul_self_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := sqrt_three_mul_self
  have hs3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs33sq : Real.sqrt 33 ^ 2 = 33 := by nlinarith
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := by nlinarith
  simp only [PartsPoint.sub, normNumerator, radicalCoefficient, Int.cast_add,
    Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  field_simp [PartsPoint.sub, normNumerator, radicalCoefficient, hs3ne]
  ring_nf
  rw [hs33sq, hs3sq]
  ring

lemma dist_zero_sq (p : PartsPoint) :
    dist p.toR2 0 ^ 2 =
      (p.normNumerator : ℝ) / 144 +
        2 * (p.radicalCoefficient : ℝ) * Real.sqrt 33 / 144 := by
  have h := dist_sq p zero
  have hsub : p.sub zero = p := by
    cases p
    simp [sub, zero]
  rw [toR2_zero, hsub] at h
  exact h

/-- Every exact unit vector embeds as a Euclidean unit segment. -/
lemma dist_eq_one_of_isUnit {p q : PartsPoint} (h : (p.sub q).IsUnit) :
    dist p.toR2 q.toR2 = 1 := by
  rw [isUnit_iff] at h
  have hsq : dist p.toR2 q.toR2 ^ 2 = 1 := by
    rw [dist_sq, h.1, h.2]
    norm_num
  have hnonneg : 0 ≤ dist p.toR2 q.toR2 := dist_nonneg
  nlinarith

end PartsPoint

/-- A point in `R²` from its two Cartesian coordinates. -/
noncomputable def pointR2 (x y : ℝ) : R2 :=
  WithLp.toLp 2 ![x, y]

@[simp] lemma pointR2_zero (x y : ℝ) : pointR2 x y 0 = x := rfl
@[simp] lemma pointR2_one (x y : ℝ) : pointR2 x y 1 = y := rfl

/-- Rotation through an angle represented by its cosine and sine. -/
noncomputable def planeRotation (cosine sine : ℝ) (p : R2) : R2 :=
  pointR2 (cosine * p 0 - sine * p 1)
    (sine * p 0 + cosine * p 1)

@[simp] lemma planeRotation_zero (cosine sine : ℝ) :
    planeRotation cosine sine 0 = 0 := by
  ext i
  fin_cases i <;> simp [planeRotation, pointR2]

lemma planeRotation_add (cosine sine : ℝ) (p q : R2) :
    planeRotation cosine sine (p + q) =
      planeRotation cosine sine p + planeRotation cosine sine q := by
  ext i
  fin_cases i <;> simp [planeRotation, pointR2] <;> ring

lemma planeRotation_sub (cosine sine : ℝ) (p q : R2) :
    planeRotation cosine sine (p - q) =
      planeRotation cosine sine p - planeRotation cosine sine q := by
  ext i
  fin_cases i <;> simp [planeRotation, pointR2] <;> ring

lemma planeRotation_neg (cosine sine : ℝ) (p : R2) :
    planeRotation cosine sine (-p) = -planeRotation cosine sine p := by
  ext i
  fin_cases i <;> simp [planeRotation, pointR2] <;> ring

lemma planeRotation_dist_eq {cosine sine : ℝ}
    (htrig : cosine ^ 2 + sine ^ 2 = 1) (p q : R2) :
    dist (planeRotation cosine sine p) (planeRotation cosine sine q) =
      dist p q := by
  have hsq :
      dist (planeRotation cosine sine p) (planeRotation cosine sine q) ^ 2 =
        dist p q ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, planeRotation, pointR2_zero, pointR2_one,
      Real.dist_eq, sq_abs]
    nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  have hleft : 0 ≤
      dist (planeRotation cosine sine p) (planeRotation cosine sine q) :=
    dist_nonneg
  have hright : 0 ≤ dist p q := dist_nonneg
  nlinarith

lemma planeRotation_displacement_sq {cosine sine : ℝ}
    (htrig : cosine ^ 2 + sine ^ 2 = 1) (p : R2) :
    dist p (planeRotation cosine sine p) ^ 2 =
      2 * (1 - cosine) * dist p 0 ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2]
  simp [Fin.sum_univ_two, planeRotation, pointR2, Real.dist_eq, sq_abs]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- The doubled-wheel angle `ρ = (7 + i√15)/8` has cosine `7/8`. -/
noncomputable def partsPatchCosine : ℝ := 7 / 8

/-- Positive sine of the doubled-wheel angle `ρ`. -/
noncomputable def partsPatchSine : ℝ := Real.sqrt 15 / 8

lemma partsPatch_trig : partsPatchCosine ^ 2 + partsPatchSine ^ 2 = 1 := by
  have hsqrt : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  rw [partsPatchCosine, partsPatchSine]
  nlinarith

/-- Rotation `ρ` used to superimpose a second lattice patch. -/
noncomputable def partsPatchRotation : R2 → R2 :=
  planeRotation partsPatchCosine partsPatchSine

lemma partsPatchRotation_dist_eq (p q : R2) :
    dist (partsPatchRotation p) (partsPatchRotation q) = dist p q :=
  planeRotation_dist_eq partsPatch_trig p q

lemma partsPatchRotation_displacement_sq (p : R2) :
    dist p (partsPatchRotation p) ^ 2 = dist p 0 ^ 2 / 4 := by
  rw [partsPatchRotation, planeRotation_displacement_sq partsPatch_trig,
    partsPatchCosine]
  ring

@[simp] lemma partsPatchRotation_zero : partsPatchRotation 0 = 0 :=
  planeRotation_zero _ _

/-- The `√(11/3)` spindle rotation `γ_{11} = (19 + i√123)/22` has cosine `19/22`. -/
noncomputable def g11SpindleCosine : ℝ := 19 / 22

/-- Positive sine of the `√(11/3)` spindle rotation. -/
noncomputable def g11SpindleSine : ℝ := Real.sqrt 123 / 22

lemma g11Spindle_trig : g11SpindleCosine ^ 2 + g11SpindleSine ^ 2 = 1 := by
  have hsqrt : Real.sqrt 123 ^ 2 = 123 := Real.sq_sqrt (by norm_num)
  rw [g11SpindleCosine, g11SpindleSine]
  nlinarith

/-- Rotation closing `√(11/3)` edges into unit-distance spindles. -/
noncomputable def g11SpindleRotation : R2 → R2 :=
  planeRotation g11SpindleCosine g11SpindleSine

lemma g11SpindleRotation_dist_eq (p q : R2) :
    dist (g11SpindleRotation p) (g11SpindleRotation q) = dist p q :=
  planeRotation_dist_eq g11Spindle_trig p q

lemma g11SpindleRotation_displacement_sq (p : R2) :
    dist p (g11SpindleRotation p) ^ 2 = 3 * dist p 0 ^ 2 / 11 := by
  rw [g11SpindleRotation, planeRotation_displacement_sq g11Spindle_trig,
    g11SpindleCosine]
  ring

/-- Every `IsD2` vector `p` has `dist p.toR2 (partsPatchRotation p.toR2) = 1`. -/
lemma dist_partsPatchRotation_eq_one_of_isD2 {p : PartsPoint} (h : p.IsD2) :
    dist p.toR2 (partsPatchRotation p.toR2) = 1 := by
  rw [PartsPoint.isD2_iff] at h
  have hsq : dist p.toR2 (partsPatchRotation p.toR2) ^ 2 = 1 := by
    rw [partsPatchRotation_displacement_sq, PartsPoint.dist_zero_sq, h.1, h.2]
    norm_num
  have hnonneg : 0 ≤ dist p.toR2 (partsPatchRotation p.toR2) := dist_nonneg
  nlinarith

/-- Every `IsG11` vector `p` has `dist p.toR2 (g11SpindleRotation p.toR2) = 1`. -/
lemma dist_g11SpindleRotation_eq_one_of_isG11 {p : PartsPoint} (h : p.IsG11) :
    dist p.toR2 (g11SpindleRotation p.toR2) = 1 := by
  rw [PartsPoint.isG11_iff] at h
  have hsq : dist p.toR2 (g11SpindleRotation p.toR2) ^ 2 = 1 := by
    rw [g11SpindleRotation_displacement_sq, PartsPoint.dist_zero_sq, h.1, h.2]
    norm_num
  have hnonneg : 0 ≤ dist p.toR2 (g11SpindleRotation p.toR2) := dist_nonneg
  nlinarith

/-- General expansion of `dist (x + partsPatchRotation q) 0 ^ 2`. -/
lemma dist_add_partsPatchRotation_zero_sq (x q : R2) :
    dist (x + partsPatchRotation q) 0 ^ 2 =
      ((x 0 ^ 2 + x 1 ^ 2) + (q 0 ^ 2 + q 1 ^ 2)) +
        (7 / 4) * (x 0 * q 0 + x 1 * q 1) +
        2 * partsPatchSine * (x 1 * q 0 - x 0 * q 1) := by
  rw [PiLp.dist_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, partsPatchRotation,
    planeRotation]
  have htrig := partsPatch_trig
  rw [partsPatchCosine] at htrig ⊢
  change (x 0 + (7 / 8 * q 0 - partsPatchSine * q 1) - 0) ^ 2 +
      (x 1 + (partsPatchSine * q 0 + 7 / 8 * q 1) - 0) ^ 2 = _
  linear_combination (q 0 ^ 2 + q 1 ^ 2) * htrig

/-- Every `IsAux` vector `p` satisfies `dist (p.toR2 + partsPatchRotation p.colP.toR2) 0 = 1`. -/
lemma dist_partsPatchRotation_colP_eq_one_of_isAux {p : PartsPoint} (h : p.IsAux) :
    dist (p.toR2 + partsPatchRotation p.colP.toR2) 0 = 1 := by
  rw [PartsPoint.isAux_iff] at h
  rcases h with ⟨hnorm, hcross, hdot⟩
  have hsq : dist (p.toR2 + partsPatchRotation p.colP.toR2) 0 ^ 2 = 1 := by
    rw [dist_add_partsPatchRotation_zero_sq]
    have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs33sq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    have hnormR : (p.a : ℝ) ^ 2 + 33 * (p.b : ℝ) ^ 2 + 3 * (p.c : ℝ) ^ 2 + 11 * (p.d : ℝ) ^ 2 = 408 := by
      exact_mod_cast hnorm
    have hcrossR : (p.a : ℝ) * (p.d : ℝ) = 3 * (p.b : ℝ) * (p.c : ℝ) := by
      exact_mod_cast hcross
    have hdotR : (p.a : ℝ) ^ 2 - 33 * (p.b : ℝ) ^ 2 + 3 * (p.c : ℝ) ^ 2 - 11 * (p.d : ℝ) ^ 2 = -384 := by
      exact_mod_cast hdot
    have h1 : p.toR2 1 * p.colP.toR2 0 - p.toR2 0 * p.colP.toR2 1 = 0 := by
      simp only [PartsPoint.colP, PartsPoint.toR2_zero_coord, PartsPoint.toR2_one_coord, Int.cast_neg]
      field_simp [hs3]
      linear_combination 2 * Real.sqrt 33 * hcrossR
    have h2 : (p.toR2 0 ^ 2 + p.toR2 1 ^ 2) + (p.colP.toR2 0 ^ 2 + p.colP.toR2 1 ^ 2) = 17 / 3 := by
      simp only [PartsPoint.colP, PartsPoint.toR2_zero_coord, PartsPoint.toR2_one_coord, Int.cast_neg]
      field_simp [hs3]
      ring_nf
      rw [hs33sq, hs3sq]
      linear_combination 18 * hnormR
    have h3 : p.toR2 0 * p.colP.toR2 0 + p.toR2 1 * p.colP.toR2 1 = -8 / 3 := by
      simp only [PartsPoint.colP, PartsPoint.toR2_zero_coord, PartsPoint.toR2_one_coord, Int.cast_neg]
      field_simp [hs3]
      ring_nf
      rw [hs33sq, hs3sq]
      linear_combination 9 * hdotR
    rw [h1, h2, h3]
    ring
  have hnonneg : 0 ≤ dist (p.toR2 + partsPatchRotation p.colP.toR2) 0 := dist_nonneg
  nlinarith

/-- Embed a pair of exact coordinates `(u, q)` as `u.toR2 + partsPatchRotation q.toR2`. -/
noncomputable def toR2Pair (u q : PartsPoint) : R2 :=
  u.toR2 + partsPatchRotation q.toR2

lemma toR2Pair_sub (u1 q1 u2 q2 : PartsPoint) :
    toR2Pair u1 q1 - toR2Pair u2 q2 =
      toR2Pair (u1.sub u2) (q1.sub q2) := by
  dsimp [toR2Pair, partsPatchRotation]
  rw [PartsPoint.toR2_sub, PartsPoint.toR2_sub, planeRotation_sub]
  abel

/-- Decidable check that two pairs `(u1, q1)` and `(u2, q2)` form a Euclidean unit edge in `L_0 ⊕ ρ L_0`. -/
def IsPairUnit (u1 q1 u2 q2 : PartsPoint) : Bool :=
  let du := u1.sub u2
  let dq := q1.sub q2
  (decide (dq = PartsPoint.zero) && du.IsUnit) ||
  (decide (du = PartsPoint.zero) && dq.IsUnit) ||
  (decide (dq = du.neg) && du.IsD2) ||
  (decide (dq = du.colP) && du.IsAux)

lemma dist_toR2Pair_eq_one_of_isPairUnit {u1 q1 u2 q2 : PartsPoint}
    (h : IsPairUnit u1 q1 u2 q2) :
    dist (toR2Pair u1 q1) (toR2Pair u2 q2) = 1 := by
  rw [dist_eq_norm, toR2Pair_sub, ← dist_zero_right]
  unfold IsPairUnit at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  set du := u1.sub u2
  set dq := q1.sub q2
  rcases h with ((⟨hdq, hdu⟩ | ⟨hdu, hdq⟩) | ⟨hdq, hdu⟩) | ⟨hdq, hdu⟩
  · -- Case 1: vertical unit edge (`dq = 0`, `du.IsUnit`)
    unfold toR2Pair
    rw [hdq, PartsPoint.toR2_zero, partsPatchRotation_zero, add_zero, ← PartsPoint.toR2_zero]
    have hsub : du.sub PartsPoint.zero = du := by cases du; simp [PartsPoint.sub, PartsPoint.zero]
    apply PartsPoint.dist_eq_one_of_isUnit
    rw [hsub]
    exact hdu
  · -- Case 2: horizontal unit edge (`du = 0`, `dq.IsUnit`)
    unfold toR2Pair
    rw [hdu, PartsPoint.toR2_zero, zero_add, ← partsPatchRotation_zero, partsPatchRotation_dist_eq,
      ← PartsPoint.toR2_zero]
    have hsub : dq.sub PartsPoint.zero = dq := by cases dq; simp [PartsPoint.sub, PartsPoint.zero]
    apply PartsPoint.dist_eq_one_of_isUnit
    rw [hsub]
    exact hdq
  · -- Case 3: diagonal τ_15 unit edge (`dq = -du`, `du.IsD2`)
    unfold toR2Pair
    rw [hdq, PartsPoint.toR2_neg, partsPatchRotation, planeRotation_neg, ← partsPatchRotation,
      ← sub_eq_add_neg, dist_zero_right, ← dist_eq_norm]
    exact dist_partsPatchRotation_eq_one_of_isD2 hdu
  · -- Case 4: cross-chirality (A_+ × A_-) ∪ (A_- × A_+) unit edge (`dq = du.colP`, `du.IsAux`)
    unfold toR2Pair
    rw [hdq]
    exact dist_partsPatchRotation_colP_eq_one_of_isAux hdu

end Erdos508
