import FormalConjecturesUtil

/-!
# Field recovery from planar circle incidences

All points in this file live in the actual Euclidean plane `ℝ²`. We use its two
real coordinates for elimination; in particular, no metric on a product type
is used. `InField K p` concerns the coordinates, not the distances, of `p`.

* `circumcenter_eq`, `sphere_center_inField`: recover a center from three pins.
* `center_branches`, `pair_field_dichotomy`: a known chord gives a single
  square root, with a genuine conjugate swap if the center is not over `K`.
* `three_test_recovery`: three distinct **chosen unit circles** through a pin
  put it in an explicit real multiquadratic field of degree at most eight.
* `three_test_conjugate_twin`: every complex conjugate of the pin is real;
  if moved, it works on the opposite branch of every further known-pair test
  except for at most two distinct chosen centers.

Distinct endpoint pairs alone are not enough for recovery: all three pairs
could be tested on the same circle. These are arithmetic incidence results,
not bounds on how often twins occur in finite configurations.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.FieldRecovery

noncomputable section

/-- Both Cartesian coordinates belong to the given real subfield. -/
def InField (K : Subfield ℝ) (p : ℝ²) : Prop := ∀ i, p i ∈ K

private theorem plane_ext {a b : ℝ²} (hx : a 0 = b 0) (hy : a 1 = b 1) : a = b := by
  ext i
  fin_cases i <;> assumption

private theorem vec_inField {K : Subfield ℝ} {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    InField K !₂[x, y] := by
  intro i
  fin_cases i <;> assumption

def dx (a b : ℝ²) : ℝ := b 0 - a 0

def dy (a b : ℝ²) : ℝ := b 1 - a 1

/-- The squared length of the chord `ab`. -/
def chordSq (a b : ℝ²) : ℝ := dx a b ^ 2 + dy a b ^ 2

/-- Signed double area of the triangle. -/
def det (a b c : ℝ²) : ℝ := dx a b * dy a c - dy a b * dx a c

/-- Bridge between polynomial coordinate equations and the Euclidean metric. -/
theorem chordSq_eq_dist_sq (a b : ℝ²) : chordSq a b = dist b a ^ 2 := by
  simp [chordSq, dx, dy, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private theorem chordSq_ne_zero {a b : ℝ²} (hab : a ≠ b) : chordSq a b ≠ 0 := by
  rw [chordSq_eq_dist_sq]
  exact pow_ne_zero _ (dist_ne_zero.mpr hab.symm)

private theorem dx_mem {K : Subfield ℝ} {a b : ℝ²} (ha : InField K a) (hb : InField K b) :
    dx a b ∈ K := K.sub_mem (hb 0) (ha 0)

private theorem dy_mem {K : Subfield ℝ} {a b : ℝ²} (ha : InField K a) (hb : InField K b) :
    dy a b ∈ K := K.sub_mem (hb 1) (ha 1)

theorem chordSq_mem {K : Subfield ℝ} {a b : ℝ²} (ha : InField K a) (hb : InField K b) :
    chordSq a b ∈ K := K.add_mem (K.pow_mem (dx_mem ha hb) _) (K.pow_mem (dy_mem ha hb) _)

private theorem det_mem {K : Subfield ℝ} {a b c : ℝ²}
    (ha : InField K a) (hb : InField K b) (hc : InField K c) : det a b c ∈ K :=
  K.sub_mem (K.mul_mem (dx_mem ha hb) (dy_mem ha hc)) (K.mul_mem (dy_mem ha hb) (dx_mem ha hc))

/- Circumcenter: subtract, then solve two linear equations -/

private theorem bisector {a b z : ℝ²} (h : dist z a = dist z b) :
    2 * (dx a b * dx a z + dy a b * dy a z) = chordSq a b := by
  have hs := congrArg (· ^ 2) h
  rw [← chordSq_eq_dist_sq, ← chordSq_eq_dist_sq] at hs
  dsimp [chordSq, dx, dy] at hs ⊢
  linear_combination hs

private theorem cramer_products {a b c z : ℝ²} (hb : dist z a = dist z b)
    (hc : dist z a = dist z c) :
    2 * det a b c * dx a z = chordSq a b * dy a c - chordSq a c * dy a b ∧
    2 * det a b c * dy a z = dx a b * chordSq a c - dx a c * chordSq a b := by
  unfold det
  constructor
  · linear_combination dy a c * bisector hb - dy a b * bisector hc
  · linear_combination dx a b * bisector hc - dx a c * bisector hb

/-- Cramer's rule in coordinates translated by the first pin. `det ≠ 0` is
coordinate noncollinearity. The common radius does not enter the formula. -/
theorem circumcenter_eq {a b c z : ℝ²} (hd : det a b c ≠ 0)
    (hb : dist z a = dist z b) (hc : dist z a = dist z c) :
    z = !₂[a 0 + (chordSq a b * dy a c - chordSq a c * dy a b) / (2 * det a b c),
           a 1 + (dx a b * chordSq a c - dx a c * chordSq a b) / (2 * det a b c)] := by
  obtain ⟨hx, hy⟩ := cramer_products hb hc
  have hn : 2 * det a b c ≠ 0 := mul_ne_zero (by norm_num) hd
  apply plane_ext
  · change z 0 = a 0 + _
    rw [← hx, mul_div_cancel_left₀ _ hn]
    unfold dx
    ring
  · change z 1 = a 1 + _
    rw [← hy, mul_div_cancel_left₀ _ hn]
    unfold dy
    ring

/-- Three known noncollinear concyclic pins recover the actual center over `K`. -/
theorem circumcenter_inField {K : Subfield ℝ} {a b c z : ℝ²}
    (ha : InField K a) (hb : InField K b) (hc : InField K c) (hd : det a b c ≠ 0)
    (h₁ : dist z a = dist z b) (h₂ : dist z a = dist z c) : InField K z := by
  rw [circumcenter_eq hd h₁ h₂]
  have hden := K.mul_mem (show (2 : ℝ) ∈ K by norm_num) (det_mem ha hb hc)
  apply vec_inField
  · exact K.add_mem (ha 0) (K.div_mem (K.sub_mem (K.mul_mem (chordSq_mem ha hb) (dy_mem ha hc))
      (K.mul_mem (chordSq_mem ha hc) (dy_mem ha hb))) hden)
  · exact K.add_mem (ha 1) (K.div_mem (K.sub_mem (K.mul_mem (dx_mem ha hb) (chordSq_mem ha hc))
      (K.mul_mem (dx_mem ha hc) (chordSq_mem ha hb))) hden)

/-- Noncollinearity is automatic for three distinct points on a real circle. -/
theorem det_ne_zero_of_equidistant {a b c z : ℝ²} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : dist z a = dist z b) (hc : dist z a = dist z c) : det a b c ≠ 0 := by
  intro h
  obtain ⟨hx, hy⟩ := cramer_products hb hc
  rw [h, mul_zero, zero_mul] at hx hy
  have hid : (chordSq a b * dy a c - chordSq a c * dy a b) ^ 2 +
      (dx a b * chordSq a c - dx a c * chordSq a b) ^ 2 =
      chordSq a b * chordSq a c * chordSq b c := by
    have hdx : dx b c = dx a c - dx a b := by unfold dx; ring
    have hdy : dy b c = dy a c - dy a b := by unfold dy; ring
    unfold chordSq
    rw [hdx, hdy]
    ring
  rw [← hx, ← hy] at hid
  exact mul_ne_zero (mul_ne_zero (chordSq_ne_zero hab) (chordSq_ne_zero hac))
    (chordSq_ne_zero hbc) (by simpa using hid.symm)

/-- Bundled-circle version: pairwise distinctness suffices; the radius need not be known. -/
theorem sphere_center_inField {K : Subfield ℝ} {s : Sphere ℝ²} {a b c : ℝ²}
    (ha : InField K a) (hb : InField K b) (hc : InField K c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (has : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s) : InField K s.center := by
  have h₁ := (mem_sphere'.mp has).trans (mem_sphere'.mp hbs).symm
  have h₂ := (mem_sphere'.mp has).trans (mem_sphere'.mp hcs).symm
  exact circumcenter_inField ha hb hc (det_ne_zero_of_equidistant hab hac hbc h₁ h₂) h₁ h₂

/- A chord of a unit circle: one signed square root -/

/-- The pair midpoint plus `t` times the chord rotated through a right angle. -/
def branch (a b : ℝ²) (t : ℝ) : ℝ² :=
  !₂[(a 0 + b 0) / 2 - t * dy a b, (a 1 + b 1) / 2 + t * dx a b]

def signedRoot (a b z : ℝ²) : ℝ := det a b z / chordSq a b

def radicand (a b : ℝ²) : ℝ := 1 / chordSq a b - 1 / 4

/-- Reflection of the chosen center across the pair midpoint. -/
def opposite (a b z : ℝ²) : ℝ² := a + b - z

theorem midpoint_opposite (a b z : ℝ²) : midpoint ℝ z (opposite a b z) = midpoint ℝ a b := by
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, opposite, add_sub_cancel]

theorem branch_neg (a b : ℝ²) (t : ℝ) : branch a b (-t) = opposite a b (branch a b t) := by
  apply plane_ext
  · change (a 0 + b 0) / 2 - -t * dy a b = a 0 + b 0 - ((a 0 + b 0) / 2 - t * dy a b)
    ring
  · change (a 1 + b 1) / 2 + -t * dx a b = a 1 + b 1 - ((a 1 + b 1) / 2 + t * dx a b)
    ring

/-- Recover the signed parameter by a determinant, with no choice of axis or orientation of a root. -/
theorem center_eq_branch {a b z : ℝ²} (hab : a ≠ b) (h : dist z a = dist z b) :
    z = branch a b (signedRoot a b z) := by
  have hn := chordSq_ne_zero hab
  have hb := bisector h
  have hx : dx a z * chordSq a b = dx a b * (chordSq a b / 2) - det a b z * dy a b := by
    rw [show chordSq a b / 2 = dx a b * dx a z + dy a b * dy a z by linarith only [hb]]
    unfold det chordSq
    ring
  have hy : dy a z * chordSq a b = dy a b * (chordSq a b / 2) + det a b z * dx a b := by
    rw [show chordSq a b / 2 = dx a b * dx a z + dy a b * dy a z by linarith only [hb]]
    unfold det chordSq
    ring
  apply plane_ext
  · change z 0 = (a 0 + b 0) / 2 - det a b z / chordSq a b * dy a b
    field_simp [hn]
    unfold dx at hx
    linear_combination 2 * hx
  · change z 1 = (a 1 + b 1) / 2 + det a b z / chordSq a b * dx a b
    field_simp [hn]
    unfold dy at hy
    linear_combination 2 * hy

private theorem branch_chords (a b : ℝ²) (t : ℝ) :
    chordSq a (branch a b t) = chordSq a b * (1/4 + t^2) ∧
    chordSq b (branch a b t) = chordSq a b * (1/4 + t^2) := by
  dsimp [chordSq, branch, dx, dy]
  constructor <;> ring

theorem signedRoot_sq {a b z : ℝ²} (hab : a ≠ b) (ha : dist z a = 1) (hb : dist z b = 1) :
    signedRoot a b z ^ 2 = radicand a b := by
  have hz := center_eq_branch hab (ha.trans hb.symm)
  have he := (branch_chords a b (signedRoot a b z)).1
  rw [← hz, chordSq_eq_dist_sq, ha, one_pow] at he
  unfold radicand
  field_simp [chordSq_ne_zero hab]
  linear_combination -4 * he

theorem branch_unit {a b : ℝ²} (hab : a ≠ b) {t : ℝ} (ht : t ^ 2 = radicand a b) :
    dist (branch a b t) a = 1 ∧ dist (branch a b t) b = 1 := by
  have h : chordSq a b * (1/4 + t^2) = 1 := by
    rw [ht, radicand]
    field_simp [chordSq_ne_zero hab]
    ring
  obtain ⟨h₁, h₂⟩ := branch_chords a b t
  rw [chordSq_eq_dist_sq, h] at h₁ h₂
  constructor <;> nlinarith only [h₁, h₂, @dist_nonneg ℝ² _ (branch a b t) a,
    @dist_nonneg ℝ² _ (branch a b t) b]

/-- All possible unit centers, including the coincident signs in the diameter case. -/
theorem center_branches {a b z : ℝ²} (hab : a ≠ b) (ha : dist z a = 1) (hb : dist z b = 1) :
    z = branch a b (Real.sqrt (radicand a b)) ∨ z = branch a b (-Real.sqrt (radicand a b)) := by
  have hs := signedRoot_sq hab ha hb
  have hr := Real.sq_sqrt (hs ▸ sq_nonneg (signedRoot a b z))
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hs.trans hr.symm) with h | h
  · exact Or.inl ((center_eq_branch hab (ha.trans hb.symm)).trans (congrArg (branch a b) h))
  · exact Or.inr ((center_eq_branch hab (ha.trans hb.symm)).trans (congrArg (branch a b) h))

/-- Reflecting a unit center always gives a valid center, not just a formal second root. -/
theorem opposite_unit {a b z : ℝ²} (hab : a ≠ b) (ha : dist z a = 1) (hb : dist z b = 1) :
    dist (opposite a b z) a = 1 ∧ dist (opposite a b z) b = 1 := by
  have h := branch_unit hab (t := -signedRoot a b z) (by simpa using signedRoot_sq hab ha hb)
  rwa [branch_neg, ← center_eq_branch hab (ha.trans hb.symm)] at h

/-- Any two unit centers through the same distinct pair are equal or midpoint-opposites. -/
theorem center_eq_or_opposite {a b z w : ℝ²} (hab : a ≠ b) (ha : dist z a = 1) (hb : dist z b = 1)
    (wa : dist w a = 1) (wb : dist w b = 1) : w = z ∨ w = opposite a b z := by
  have hw := center_eq_branch hab (wa.trans wb.symm)
  have hz := center_eq_branch hab (ha.trans hb.symm)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((signedRoot_sq hab wa wb).trans (signedRoot_sq hab ha hb).symm)
    with he | he
  · exact Or.inl (hw.trans ((congrArg (branch a b) he).trans hz.symm))
  · rw [he, branch_neg, ← hz] at hw
    exact Or.inr hw

theorem branch_inField {K : Subfield ℝ} {a b : ℝ²} (ha : InField K a) (hb : InField K b)
    {t : ℝ} (ht : t ∈ K) : InField K (branch a b t) := by
  apply vec_inField
  · exact K.sub_mem (K.div_mem (K.add_mem (ha 0) (hb 0)) (show (2 : ℝ) ∈ K by norm_num)) (K.mul_mem ht (dy_mem ha hb))
  · exact K.add_mem (K.div_mem (K.add_mem (ha 1) (hb 1)) (show (2 : ℝ) ∈ K by norm_num)) (K.mul_mem ht (dx_mem ha hb))

theorem radicand_mem {K : Subfield ℝ} {a b : ℝ²} (ha : InField K a) (hb : InField K b) :
    radicand a b ∈ K := K.sub_mem (K.div_mem K.one_mem (chordSq_mem ha hb))
      (K.div_mem K.one_mem (show (4 : ℝ) ∈ K by norm_num))

/-- A center is rational over the pin field precisely when its signed parameter is. -/
theorem center_inField_iff {K : Subfield ℝ} {a b z : ℝ²} (ka : InField K a) (kb : InField K b)
    (hab : a ≠ b) (ha : dist z a = 1) (hb : dist z b = 1) :
    InField K z ↔ signedRoot a b z ∈ K :=
  ⟨fun kz => K.div_mem (det_mem ka kb kz) (chordSq_mem ka kb), fun ht =>
    (center_eq_branch hab (ha.trans hb.symm)) ▸ branch_inField ka kb ht⟩

/- Finite real multiquadratic fields, allowing dependent roots or roots already in `K`. -/

open Polynomial IntermediateField

/-- The subfield of `ℝ` generated over `K` by the displayed real roots. -/
abbrev rootField (K : Subfield ℝ) (s : Finset ℝ) : IntermediateField K ℝ :=
  IntermediateField.adjoin K (s : Set ℝ)

private theorem integral_of_sq_mem {K : Subfield ℝ} {x : ℝ} (h : x^2 ∈ K) : IsIntegral K x :=
  IsIntegral.of_pow (n := 2) (by decide) (isIntegral_algebraMap (x := (⟨x^2, h⟩ : K)))

private theorem minpoly_dvd_quad {K : Subfield ℝ} {x : ℝ} (h : x^2 ∈ K) :
    minpoly K x ∣ X^2 - C (⟨x^2, h⟩ : K) := by
  apply minpoly.dvd
  simp [Subfield.algebraMap_ofSubfield]

theorem rootField_finite {K : Subfield ℝ} {s : Finset ℝ} (hs : ∀ x ∈ s, x^2 ∈ K) :
    FiniteDimensional K (rootField K s) :=
  IntermediateField.finiteDimensional_adjoin (fun x hx => integral_of_sq_mem (hs x hx))

/-- Normality does not require independent square classes: each generator's
minimal polynomial divides a quadratic splitting in the generated field. -/
theorem rootField_galois {K : Subfield ℝ} {s : Finset ℝ} (hs : ∀ x ∈ s, x^2 ∈ K) :
    IsGalois K (rootField K s) := by
  let L := rootField K s
  let : FiniteDimensional K L := rootField_finite hs
  refine isGalois_iff.mpr ⟨inferInstance, normal_iff.mpr fun y => ⟨IsIntegral.of_finite K y, ?_⟩⟩
  rw [IntermediateField.minpoly_eq]
  apply IntermediateField.splits_of_mem_adjoin K ℝ (S := (s : Set ℝ)) _ y.property
  intro x hx
  have h := hs x hx
  let r : K := ⟨x^2, h⟩
  let u : L := ⟨x, subset_adjoin K _ hx⟩
  have hu : u^2 = algebraMap K L r := Subtype.ext rfl
  refine ⟨integral_of_sq_mem h, Splits.of_dvd (g := (X^2 - C r).map (algebraMap K L)) ?_ ?_
    (Polynomial.map_dvd _ (minpoly_dvd_quad h))⟩
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot (IsPrimitiveRoot.neg_one 0 (by decide)) hu
  · exact Polynomial.map_ne_zero (X_pow_sub_C_ne_zero (by decide) r)

/-- A quantitative degree bound; no claim of `2^s.card` independent signs. -/
theorem rootField_finrank_le {K : Subfield ℝ} {s : Finset ℝ} (hs : ∀ x ∈ s, x^2 ∈ K) :
    Module.finrank K (rootField K s) ≤ 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [rootField, Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]
    decide
  | insert x s hx ih =>
    have h := hs x (Finset.mem_insert_self ..)
    have hx₂ : Module.finrank K K⟮x⟯ ≤ 2 := by
      rw [IntermediateField.adjoin.finrank (integral_of_sq_mem h)]
      exact (Polynomial.natDegree_le_of_dvd (minpoly_dvd_quad h)
        (X_pow_sub_C_ne_zero (by decide) _)).trans_eq natDegree_X_pow_sub_C
    rw [rootField, Finset.coe_insert, ← Set.singleton_union, adjoin_union, Finset.card_insert_of_notMem hx,
      pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul hx₂ (ih fun y hy => hs y (Finset.mem_insert_of_mem hy)))

theorem InField.extend {K : Subfield ℝ} {p : ℝ²} (hp : InField K p) (L : IntermediateField K ℝ) :
    InField L.toSubfield p := fun i => L.algebraMap_mem (⟨p i, hp i⟩ : K)

private theorem sqrt_radicand_sq {a b z : ℝ²} (hab : a ≠ b) (ha : dist z a = 1) (hb : dist z b = 1) :
    Real.sqrt (radicand a b) ^ 2 = radicand a b :=
  Real.sq_sqrt (signedRoot_sq hab ha hb ▸ sq_nonneg (signedRoot a b z))

private theorem center_inField_of_root {K : Subfield ℝ} {a b z : ℝ²} (ka : InField K a) (kb : InField K b)
    (hab : a ≠ b) (ha : dist z a = 1) (hb : dist z b = 1) (hr : Real.sqrt (radicand a b) ∈ K) :
    InField K z := by
  rcases center_branches hab ha hb with h | h <;> rw [h]
  · exact branch_inField ka kb hr
  · exact branch_inField ka kb (K.neg_mem hr)

/-- An actual witnessed pair test for a third pin `p`: all three incidences
are on the *same* unit circle, and the three pins are distinct. -/
structure PairTest (K : Subfield ℝ) (p : ℝ²) where
  a : ℝ²
  b : ℝ²
  center : ℝ²
  ka : InField K a
  kb : InField K b
  ab : a ≠ b
  ap : a ≠ p
  bp : b ≠ p
  unit_a : dist center a = 1
  unit_b : dist center b = 1
  unit_p : dist center p = 1

variable {K : Subfield ℝ} {p : ℝ²}

/-- The root depends only on the known endpoints, not the choice of center or the third pin. -/
def PairTest.root (T : PairTest K p) : ℝ := Real.sqrt (radicand T.a T.b)

theorem PairTest.root_sq_mem (T : PairTest K p) : T.root ^ 2 ∈ K := by
  rw [PairTest.root, sqrt_radicand_sq T.ab T.unit_a T.unit_b]
  exact radicand_mem T.ka T.kb

/-- The three roots used for reconstruction, deduplicated. -/
def testRoots (T : Fin 3 → PairTest K p) : Finset ℝ :=
  Finset.univ.image (fun i => (T i).root)

abbrev testField (T : Fin 3 → PairTest K p) := rootField K (testRoots T)

private theorem testRoots_sq_mem (T : Fin 3 → PairTest K p) : ∀ x ∈ testRoots T, x ^ 2 ∈ K := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact (T i).root_sq_mem

private theorem test_center_mem (T : Fin 3 → PairTest K p) (i : Fin 3) :
    InField (testField T).toSubfield (T i).center := by
  apply center_inField_of_root ((T i).ka.extend _) ((T i).kb.extend _) (T i).ab (T i).unit_a (T i).unit_b
  exact subset_adjoin K _ (Finset.mem_image_of_mem _ (Finset.mem_univ i) : (T i).root ∈ testRoots T)

/-- Three **distinct witnessed centers** recover the third pin in the field
of three chord roots: the pin is the circumcenter of the three centers. -/
theorem pin_in_testField (T : Fin 3 → PairTest K p) (hd : Function.Injective (fun i => (T i).center)) :
    InField (testField T).toSubfield p := by
  have e (i : Fin 3) : dist p (T i).center = 1 := (dist_comm ..).trans (T i).unit_p
  have h₁ := (e 0).trans (e 1).symm
  have h₂ := (e 0).trans (e 2).symm
  exact circumcenter_inField (test_center_mem T 0) (test_center_mem T 1) (test_center_mem T 2)
    (det_ne_zero_of_equidistant (hd.ne (by decide)) (hd.ne (by decide)) (hd.ne (by decide)) h₁ h₂) h₁ h₂

/-- The extension is finite Galois of degree at most eight, and is generated by
explicit real elements whose squares are in `K`. -/
theorem three_test_recovery (T : Fin 3 → PairTest K p) (hd : Function.Injective (fun i => (T i).center)) :
    InField (testField T).toSubfield p ∧ (∀ x ∈ testRoots T, x ^ 2 ∈ K) ∧
    FiniteDimensional K (testField T) ∧ IsGalois K (testField T) ∧ Module.finrank K (testField T) ≤ 8 := by
  have hs := testRoots_sq_mem T
  have hc : (testRoots T).card ≤ 3 := (Finset.card_image_le).trans_eq (by simp)
  exact ⟨pin_in_testField T hd, hs, rootField_finite hs, rootField_galois hs,
    (rootField_finrank_le hs).trans (show 2 ^ (testRoots T).card ≤ 2 ^ 3 from Nat.pow_le_pow_right (by decide) hc)⟩

/- Conjugating actual points. Only the polynomial incidence `dist = 1` is
transported: a field automorphism need not preserve order or arbitrary distances. -/

variable {L : IntermediateField K ℝ}

/-- On each adjoined square root a conjugation can only preserve or reverse the sign. -/
theorem conjugate_root_eq_or_neg (σ : L ≃ₐ[K] L) (t : L) (ht : (t : ℝ)^2 ∈ K) :
    σ t = t ∨ σ t = -t := by
  have h : t ^ 2 = algebraMap K L (⟨(t : ℝ)^2, ht⟩ : K) := Subtype.ext rfl
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← map_pow, h, σ.commutes]

/-- Apply a `K`-automorphism of `L` to both coordinates and view the result in `ℝ²`. -/
def conjugate (σ : L ≃ₐ[K] L) {p : ℝ²} (hp : InField L.toSubfield p) : ℝ² :=
  WithLp.toLp 2 (fun i => (σ (⟨p i, hp i⟩ : L) : ℝ))

theorem conjugate_base (σ : L ≃ₐ[K] L) {p : ℝ²} (hp : InField K p) :
    conjugate σ (hp.extend L) = p := by
  ext i
  exact congrArg Subtype.val (σ.commutes (⟨p i, hp i⟩ : K))

theorem conjugate_unit (σ : L ≃ₐ[K] L) {p q : ℝ²} (hp : InField L.toSubfield p)
    (hq : InField L.toSubfield q) (h : dist p q = 1) : dist (conjugate σ hp) (conjugate σ hq) = 1 := by
  let P (i : Fin 2) : L := ⟨p i, hp i⟩
  let Q (i : Fin 2) : L := ⟨q i, hq i⟩
  have he : (P 0 - Q 0)^2 + (P 1 - Q 1)^2 = 1 := by
    apply Subtype.ext
    change chordSq q p = 1
    rw [chordSq_eq_dist_sq, h, one_pow]
  have hm := congrArg σ he
  simp only [map_add, map_sub, map_pow, map_one] at hm
  have hr : chordSq (conjugate σ hq) (conjugate σ hp) = 1 := congrArg Subtype.val hm
  rw [chordSq_eq_dist_sq] at hr
  nlinarith only [hr, dist_nonneg (x := conjugate σ hp) (y := conjugate σ hq)]

theorem exists_moved_conjugate [FiniteDimensional K L] [IsGalois K L]
    (hp : InField L.toSubfield p) (hn : ¬ InField K p) : ∃ σ : L ≃ₐ[K] L, conjugate σ hp ≠ p := by
  by_contra! h
  apply hn
  intro i
  have hf (σ : L ≃ₐ[K] L) : σ (⟨p i, hp i⟩ : L) = ⟨p i, hp i⟩ :=
    Subtype.ext (congrArg (fun q : ℝ² => q i) (h σ))
  obtain ⟨k, hk⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) _).mpr hf
  exact (show (k : ℝ) = p i from congrArg Subtype.val hk) ▸ k.property

private theorem conjugate_center_cases (σ : L ≃ₐ[K] L) {a b z : ℝ²} (ka : InField K a) (kb : InField K b)
    (kz : InField L.toSubfield z) (hab : a ≠ b) (ha : dist z a = 1) (hb : dist z b = 1) :
    conjugate σ kz = z ∨ conjugate σ kz = opposite a b z := by
  apply center_eq_or_opposite hab ha hb
  · simpa only [conjugate_base σ ka] using conjugate_unit σ kz (ka.extend L) ha
  · simpa only [conjugate_base σ kb] using conjugate_unit σ kz (kb.extend L) hb

/-- For two known pins there is a genuine field-theoretic dichotomy. Either
both branches are over `K`, or an automorphism of the single-root field
carries the actual center to its *distinct* opposite. -/
theorem pair_field_dichotomy {a b z : ℝ²} (ka : InField K a) (kb : InField K b) (hab : a ≠ b)
    (ha : dist z a = 1) (hb : dist z b = 1) :
    let E := rootField K {Real.sqrt (radicand a b)}
    (InField K z ∧ InField K (opposite a b z)) ∨
      (FiniteDimensional K E ∧ IsGalois K E ∧ Module.finrank K E = 2 ∧
        ∃ (kz : InField E.toSubfield z) (σ : E ≃ₐ[K] E),
          conjugate σ kz = opposite a b z ∧ opposite a b z ≠ z) := by
  classical
  let r := Real.sqrt (radicand a b)
  let E := rootField K {r}
  have kz : InField E.toSubfield z := center_inField_of_root (ka.extend E) (kb.extend E) hab ha hb
    (subset_adjoin K _ (Finset.mem_singleton_self r : r ∈ ({r} : Finset ℝ)))
  by_cases h : InField K z
  · exact Or.inl ⟨h, fun i => K.sub_mem (K.add_mem (ka i) (kb i)) (h i)⟩
  · right
    have hs : ∀ x ∈ ({r} : Finset ℝ), x ^ 2 ∈ K := by
      intro x hx
      rw [Finset.mem_singleton.mp hx, show r^2 = _ from sqrt_radicand_sq hab ha hb]
      exact radicand_mem ka kb
    let : FiniteDimensional K E := rootField_finite hs
    let : IsGalois K E := rootField_galois hs
    have hd : Module.finrank K E ≤ 2 := (rootField_finrank_le hs).trans_eq (by simp)
    have h₁ : Module.finrank K E ≠ 1 := by
      intro he
      rw [show E = K⟮r⟯ by unfold E rootField; rw [Finset.coe_singleton]] at he
      obtain ⟨k, hk⟩ := (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp he :
        r ∈ Set.range (algebraMap K ℝ))
      have hr : r ∈ K := (show (k : ℝ) = r from hk) ▸ k.property
      exact h (center_inField_of_root ka kb hab ha hb hr)
    obtain ⟨σ, hm⟩ := exists_moved_conjugate kz h
    have ho := (conjugate_center_cases σ ka kb kz hab ha hb).resolve_left hm
    have hpos := Module.finrank_pos (R := K) (M := E)
    have hrank : Module.finrank K E = 2 := by omega
    exact ⟨inferInstanceAs (FiniteDimensional K E), inferInstanceAs (IsGalois K E), hrank,
      kz, σ, ho, ho ▸ hm⟩

/-- Once the pin is recovered, the center of *any* additional known-pair test
is in the same field (no fourth radical is needed). -/
theorem PairTest.center_inField (T : PairTest K p) (hp : InField L.toSubfield p) :
    InField L.toSubfield T.center := by
  have h₁ := T.unit_a.trans T.unit_b.symm
  have h₂ := T.unit_a.trans T.unit_p.symm
  exact circumcenter_inField (T.ka.extend L) (T.kb.extend L) hp
    (det_ne_zero_of_equidistant T.ab T.ap T.bp h₁ h₂) h₁ h₂

/-- A twin for this test is on the unit circle of the *opposite* center. -/
def TwinOn (q : ℝ²) (T : PairTest K p) : Prop := dist q (opposite T.a T.b T.center) = 1

theorem conjugate_passes (σ : L ≃ₐ[K] L) (hp : InField L.toSubfield p) (T : PairTest K p) :
    dist (conjugate σ hp) T.center = 1 ∨ TwinOn (conjugate σ hp) T := by
  have hc := T.center_inField hp
  have h := conjugate_unit σ hp hc ((dist_comm ..).trans T.unit_p)
  rcases conjugate_center_cases σ T.ka T.kb hc T.ab T.unit_a T.unit_b with he | he
  · exact Or.inl (he ▸ h)
  · exact Or.inr (show dist (conjugate σ hp) (opposite T.a T.b T.center) = 1 from he ▸ h)

/-- The same nonfixed real conjugate is an opposite-branch twin on **all**
known-pair tests except for at most two distinct original center positions.
Those two possible exceptions are where the original and moved pins can both lie. -/
theorem twin_except_two (σ : L ≃ₐ[K] L) (hp : InField L.toSubfield p) (hm : conjugate σ hp ≠ p) :
    ∃ e₁ e₂ : ℝ², ∀ T : PairTest K p, T.center ≠ e₁ → T.center ≠ e₂ →
      dist (conjugate σ hp) T.center ≠ 1 ∧ TwinOn (conjugate σ hp) T := by
  let q := conjugate σ hp
  let r := Real.sqrt (radicand p q)
  refine ⟨branch p q r, branch p q (-r), fun T h₁ h₂ => ?_⟩
  have hn : dist q T.center ≠ 1 := by
    intro h
    exact (center_branches hm.symm T.unit_p ((dist_comm ..).trans h)).elim h₁ h₂
  exact ⟨hn, (conjugate_passes σ hp T).resolve_left hn⟩

/-- In particular a pin not defined over `K` has a nonfixed conjugate that
actually twins at least one of the three tests (on a different circle).
The very same conjugate satisfies `twin_except_two` for the whole link. -/
theorem inField_or_moved_twin (T : Fin 3 → PairTest K p) (hd : Function.Injective (fun i => (T i).center)) :
    InField K p ∨ ∃ σ : (testField T) ≃ₐ[K] (testField T),
      let q := conjugate σ (pin_in_testField T hd)
      q ≠ p ∧ ∃ i, dist q (T i).center ≠ 1 ∧ TwinOn q (T i) := by
  classical
  by_cases h : InField K p
  · exact Or.inl h
  let : FiniteDimensional K (testField T) := rootField_finite (testRoots_sq_mem T)
  let : IsGalois K (testField T) := rootField_galois (testRoots_sq_mem T)
  obtain ⟨σ, hm⟩ := exists_moved_conjugate (pin_in_testField T hd) h
  obtain ⟨e₁, e₂, he⟩ := twin_except_two σ (pin_in_testField T hd) hm
  have hc : ({e₁, e₂} : Finset ℝ²).card < (Finset.univ.image (fun i => (T i).center)).card := by
    rw [Finset.card_image_of_injective _ hd, Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two (by decide)
  obtain ⟨y, hy, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact Or.inr ⟨σ, hm, i, he (T i) hn.1 hn.2⟩

/- Complex embeddings of the pin's *own* coordinate field, not only
real automorphisms supplied in advance. -/

/-- The field generated by the two coordinates, inside any ambient recovery field `L`. -/
def pinField (hp : InField L.toSubfield p) : IntermediateField K L :=
  adjoin K (Set.range fun i => (⟨p i, hp i⟩ : L))

def pinCoord (hp : InField L.toSubfield p) (i : Fin 2) : pinField hp :=
  ⟨⟨p i, hp i⟩, subset_adjoin K _ (Set.mem_range_self i)⟩

/-- Every complex embedding of the coordinate field of `p` gives the two
coordinates of a *single real* conjugate, if the ambient real field is finite Galois. -/
theorem complex_conjugate_real [FiniteDimensional K L] [IsGalois K L]
    (hp : InField L.toSubfield p) (φ : pinField hp →ₐ[K] ℂ) :
    ∃ σ : L ≃ₐ[K] L, ∀ i, φ (pinCoord hp i) = ((conjugate σ hp i : ℝ) : ℂ) := by
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L) φ
  refine ⟨f.restrictNormal' L, fun i => ?_⟩
  exact (DFunLike.congr_fun hf (pinCoord hp i)).symm.trans
    (f.restrictNormal_commutes L (⟨p i, hp i⟩ : L)).symm

/-- Three-test version for an arbitrary `K`-embedding into `ℂ`. A moved image
is a real twin outside two possible original centers, even on further tests. -/
theorem three_test_conjugate_twin (T : Fin 3 → PairTest K p) (hd : Function.Injective (fun i => (T i).center))
    (φ : pinField (pin_in_testField T hd) →ₐ[K] ℂ) :
    ∃ q : ℝ², (∀ i, φ (pinCoord (pin_in_testField T hd) i) = (q i : ℂ)) ∧
      (q ≠ p → ∃ e₁ e₂ : ℝ², ∀ U : PairTest K p, U.center ≠ e₁ → U.center ≠ e₂ →
        dist q U.center ≠ 1 ∧ TwinOn q U) := by
  let : FiniteDimensional K (testField T) := rootField_finite (testRoots_sq_mem T)
  let : IsGalois K (testField T) := rootField_galois (testRoots_sq_mem T)
  obtain ⟨σ, hσ⟩ := complex_conjugate_real (pin_in_testField T hd) φ
  exact ⟨_, hσ, twin_except_two σ (pin_in_testField T hd)⟩

end

end Erdos104.FieldRecovery
