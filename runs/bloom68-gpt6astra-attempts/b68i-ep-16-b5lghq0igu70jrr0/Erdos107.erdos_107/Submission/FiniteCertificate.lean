import FormalConjecturesUtil
/-!
# Finite integer-coordinate certificates for convex-polygon avoidance

This standalone module imports only `FormalConjecturesUtil`. It does not import
`Submission.Spec` or depend on a conjectural sharp-bound theorem.

* `GeneralPosition` checks nonzero integer determinants on distinct index triples.
* `Inside` checks three signed-area products; its geometric soundness follows from
  positive barycentric weights and a convex-hull calculation in `ℝ²`.
* `NoNGonCertificate` / `checkNoNGon` provide a small-instance powerset checker.
* `not_hasConvexNGon_of_cover`, `not_hasConvexNGon_of_no_allowed`, and
  `not_hasConvexNGon_of_forbidden_sets` accept arbitrary Lean-proved combinatorial
  coverage, without requiring exhaustive powerset evaluation.
* `eight_verified` is a calibration only: eight points in general position with
  no convex pentagon. No 65-point configuration or sharp-bound claim is made.

To apply `certified_configuration`, prove table injectivity, `GeneralPosition`,
and `NoNGonCertificate`. The cardinality conclusion uses injectivity explicitly;
the general-position conclusion does not require it. All finite calibration
checks use kernel-checked `decide`, never native evaluation.
-/
open EuclideanGeometry
namespace Erdos107.Certificate

def det (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

noncomputable def point (a : ℤ × ℤ) : ℝ² := WithLp.toLp 2 ![(a.1 : ℝ), (a.2 : ℝ)]

@[simp] theorem point_zero (a : ℤ × ℤ) : point a 0 = (a.1 : ℝ) := rfl
@[simp] theorem point_one (a : ℤ × ℤ) : point a 1 = (a.2 : ℝ) := rfl

theorem point_injective : Function.Injective point := by
  intro a b h
  have h0 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg (fun v : ℝ² => v 0) h
  have h1 : (a.2 : ℝ) = (b.2 : ℝ) := congrArg (fun v : ℝ² => v 1) h
  apply Prod.ext
  · exact_mod_cast h0
  · exact_mod_cast h1

noncomputable def realDet (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

@[simp] theorem realDet_point (a b c : ℤ × ℤ) :
    realDet (point a) (point b) (point c) = (det a b c : ℝ) := by
  simp [realDet, det]

theorem realDet_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : realDet a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  simp [realDet, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem not_collinear_of_det_ne_zero {a b c : ℤ × ℤ} (h : det a b c ≠ 0) :
    ¬ Collinear ℝ ({point a, point b, point c} : Set ℝ²) := by
  intro hc
  have hz := realDet_eq_zero_of_collinear hc
  rw [realDet_point] at hz
  exact h (by exact_mod_cast hz)

/-- Three strictly positive barycentric weights, checked using integer products only. -/
def Inside (a b c p : ℤ × ℤ) : Prop :=
  0 < det p b c * det a b c ∧
  0 < det a p c * det a b c ∧
  0 < det a b p * det a b c

instance (a b c p : ℤ × ℤ) : Decidable (Inside a b c p) := by
  unfold Inside
  infer_instance

theorem Inside.ne_vertices {a b c p : ℤ × ℤ} (h : Inside a b c p) :
    p ≠ a ∧ p ≠ b ∧ p ≠ c := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  · subst p; simp [det] at h2
  · subst p; simp [det] at h1
  · subst p; simp [det] at h1

theorem mem_convexHull_triangle_of_realDet {a b c p : ℝ²}
    (h1 : 0 < realDet p b c * realDet a b c)
    (h2 : 0 < realDet a p c * realDet a b c)
    (h3 : 0 < realDet a b p * realDet a b c) :
    p ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  have hd : realDet a b c ≠ 0 := by
    intro he
    simp [he] at h1
  apply mem_convexHull_of_exists_fintype
    ![realDet p b c / realDet a b c,
      realDet a p c / realDet a b c,
      realDet a b p / realDet a b c] ![a, b, c]
  · intro i
    fin_cases i
    · exact (div_pos_iff.mpr (mul_pos_iff.mp h1)).le
    · exact (div_pos_iff.mpr (mul_pos_iff.mp h2)).le
    · exact (div_pos_iff.mpr (mul_pos_iff.mp h3)).le
  · rw [Fin.sum_univ_three]
    change realDet p b c / realDet a b c + realDet a p c / realDet a b c +
      realDet a b p / realDet a b c = 1
    field_simp [hd]
    simp only [realDet]
    ring
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    change (realDet p b c / realDet a b c) • a +
      (realDet a p c / realDet a b c) • b +
      (realDet a b p / realDet a b c) • c = p
    apply PiLp.ext
    intro i
    fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    all_goals
      field_simp [hd]
      norm_num [realDet]
      ring

theorem Inside.mem_convexHull {a b c p : ℤ × ℤ} (h : Inside a b c p) :
    point p ∈ convexHull ℝ ({point a, point b, point c} : Set ℝ²) := by
  apply mem_convexHull_triangle_of_realDet
  all_goals simp only [realDet_point]
  · exact_mod_cast h.1
  · exact_mod_cast h.2.1
  · exact_mod_cast h.2.2

variable {N n : ℕ}

/-- The real point set represented by a finite integer table. -/
noncomputable def points (P : Fin N → ℤ × ℤ) : Finset ℝ² := by
  classical
  exact Finset.univ.image (fun i => point (P i))

/-- An exact integer general-position certificate. -/
def GeneralPosition (P : Fin N → ℤ × ℤ) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det (P i) (P j) (P k) ≠ 0

instance (P : Fin N → ℤ × ℤ) : Decidable (GeneralPosition P) := by
  unfold GeneralPosition
  infer_instance

/-- A forbidden configuration inside an index set. The strict area tests themselves
ensure that the interior point differs from all three vertices. -/
def HasInterior (P : Fin N → ℤ × ℤ) (s : Finset (Fin N)) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ p ∈ s, Inside (P a) (P b) (P c) (P p)

instance (P : Fin N → ℤ × ℤ) (s : Finset (Fin N)) : Decidable (HasInterior P s) := by
  unfold HasInterior
  infer_instance

/-- Finite coverage certificate. For large tables use a combinatorial proof instead
of evaluating this predicate exhaustively. -/
def NoNGonCertificate (P : Fin N → ℤ × ℤ) (n : ℕ) : Prop :=
  ∀ s ∈ Finset.univ.powersetCard n, HasInterior P s

instance (P : Fin N → ℤ × ℤ) (n : ℕ) : Decidable (NoNGonCertificate P n) := by
  unfold NoNGonCertificate
  infer_instance

/-- An optional executable checker, with no native-evaluation trust requirement. -/
def checkNoNGon (P : Fin N → ℤ × ℤ) (n : ℕ) : Bool := decide (NoNGonCertificate P n)

@[simp] theorem checkNoNGon_eq_true (P : Fin N → ℤ × ℤ) (n : ℕ) :
    checkNoNGon P n = true ↔ NoNGonCertificate P n := by
  simp [checkNoNGon]

theorem noNGonCertificate_iff (P : Fin N → ℤ × ℤ) (n : ℕ) :
    NoNGonCertificate P n ↔ ∀ s : Finset (Fin N), s.card = n → HasInterior P s := by
  simp [NoNGonCertificate, Finset.mem_powersetCard]

theorem HasInterior.mono {P : Fin N → ℤ × ℤ} {s t : Finset (Fin N)}
    (h : HasInterior P s) (hst : s ⊆ t) : HasInterior P t := by
  obtain ⟨a, ha, b, hb, c, hc, p, hp, hi⟩ := h
  exact ⟨a, hst ha, b, hst hb, c, hst hc, p, hst hp, hi⟩

theorem Inside.not_convexIndep {a b c p : ℤ × ℤ} {S : Set ℝ²}
    (h : Inside a b c p) (ha : point a ∈ S) (hb : point b ∈ S)
    (hc : point c ∈ S) (hp : point p ∈ S) : ¬ ConvexIndep S := by
  have hsub : ({point a, point b, point c} : Set ℝ²) ⊆ S \ {point p} := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨⟨ha, fun e => h.ne_vertices.1 (point_injective e.symm)⟩,
      ⟨hb, fun e => h.ne_vertices.2.1 (point_injective e.symm)⟩,
      ⟨hc, fun e => h.ne_vertices.2.2 (point_injective e.symm)⟩⟩
  intro hconv
  exact hconv (point p) hp (convexHull_mono hsub h.mem_convexHull)

theorem card_points {P : Fin N → ℤ × ℤ} (hP : Function.Injective P) :
    (points P).card = N := by
  classical
  calc
    (points P).card = (Finset.univ : Finset (Fin N)).card :=
      Finset.card_image_of_injective _ (point_injective.comp hP)
    _ = N := by simp

/-- All distinct index triples having nonzero integer determinant implies the
existing geometric `NonTrilinear` predicate. No injectivity assumption is needed here. -/
theorem nonTrilinear_points {P : Fin N → ℤ × ℤ} (h : GeneralPosition P) :
    NonTrilinear (points P : Set ℝ²) := by
  classical
  intro x hx y hy z hz hxy hyz hxz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  apply not_collinear_of_det_ne_zero
  apply h i j k
  · exact fun e => hxy (congrArg (fun i => point (P i)) e)
  · exact fun e => hyz (congrArg (fun i => point (P i)) e)
  · exact fun e => hxz (congrArg (fun i => point (P i)) e)

/-- Main geometry bridge. Its coverage hypothesis can be proved by any Lean proof,
including a separately verified combinatorial certificate; no exhaustive evaluator
is built into the theorem. -/
theorem not_hasConvexNGon_of_cover {P : Fin N → ℤ × ℤ}
    (hP : Function.Injective P)
    (hcover : ∀ s : Finset (Fin N), s.card = n → HasInterior P s) :
    ¬ HasConvexNGon n (points P : Set ℝ²) := by
  classical
  rintro ⟨S, hS, hsub, hconv⟩
  obtain ⟨s, _, he⟩ := Finset.subset_image_iff.mp
    (show S ⊆ Finset.univ.image (fun i => point (P i)) from Finset.coe_subset.mp hsub)
  have hs : s.card = n := by
    have hc := Finset.card_image_of_injective s (point_injective.comp hP)
    change (s.image (fun i => point (P i))).card = s.card at hc
    rw [he, hS] at hc
    exact hc.symm
  have hmem : ∀ i ∈ s, point (P i) ∈ (S : Set ℝ²) := by
    intro i hi
    rw [← he]
    exact Finset.mem_image_of_mem _ hi
  obtain ⟨a, ha, b, hb, c, hc, p, hp, hi⟩ := hcover s hs
  exact hi.not_convexIndep (hmem a ha) (hmem b hb) (hmem c hc) (hmem p hp) hconv

theorem not_hasConvexNGon_of_certificate {P : Fin N → ℤ × ℤ}
    (hP : Function.Injective P) (h : NoNGonCertificate P n) :
    ¬ HasConvexNGon n (points P : Set ℝ²) :=
  not_hasConvexNGon_of_cover hP ((noNGonCertificate_iff P n).mp h)

theorem not_hasConvexNGon_of_check {P : Fin N → ℤ × ℤ}
    (hP : Function.Injective P) (h : checkNoNGon P n = true) :
    ¬ HasConvexNGon n (points P : Set ℝ²) :=
  not_hasConvexNGon_of_certificate hP ((checkNoNGon_eq_true P n).mp h)

/-- An index set is allowed if it contains no certified interior-triangle obstruction.
This is the purely finite predicate that a SAT/LRAT development may exclude. -/
def Allowed (P : Fin N → ℤ × ℤ) (s : Finset (Fin N)) : Prop := ¬ HasInterior P s

instance (P : Fin N → ℤ × ℤ) (s : Finset (Fin N)) : Decidable (Allowed P s) := by
  unfold Allowed
  infer_instance

theorem not_hasConvexNGon_of_no_allowed {P : Fin N → ℤ × ℤ}
    (hP : Function.Injective P)
    (h : ∀ s : Finset (Fin N), s.card = n → ¬ Allowed P s) :
    ¬ HasConvexNGon n (points P : Set ℝ²) := by
  classical
  apply not_hasConvexNGon_of_cover hP
  intro s hs
  exact not_not.mp (h s hs)

/-- A reusable forbidden-block interface: verify each block geometrically, then prove
that every size-`n` index set contains a block, by any combinatorial method. -/
theorem not_hasConvexNGon_of_forbidden_sets {P : Fin N → ℤ × ℤ}
    (hP : Function.Injective P) (F : Finset (Finset (Fin N)))
    (hvalid : ∀ t ∈ F, HasInterior P t)
    (hcover : ∀ s : Finset (Fin N), s.card = n → ∃ t ∈ F, t ⊆ s) :
    ¬ HasConvexNGon n (points P : Set ℝ²) := by
  apply not_hasConvexNGon_of_cover hP
  intro s hs
  obtain ⟨t, ht, hts⟩ := hcover s hs
  exact (hvalid t ht).mono hts

/-- Packaged finite conclusion; deliberately independent of any sharp-bound theorem. -/
theorem certified_configuration {P : Fin N → ℤ × ℤ}
    (hP : Function.Injective P) (hgen : GeneralPosition P)
    (hno : NoNGonCertificate P n) :
    (points P).card = N ∧ NonTrilinear (points P : Set ℝ²) ∧
      ¬ HasConvexNGon n (points P : Set ℝ²) :=
  ⟨card_points hP, nonTrilinear_points hgen, not_hasConvexNGon_of_certificate hP hno⟩


/- ## Eight-point calibration

This is the supplied eight-point set with no convex pentagon. It is a calibration
of the finite bridge, not a counterexample to the proposed sharp threshold.
All three finite checks below are kernel-checked `decide` proofs.
-/

/-- Integer coordinates of the calibration configuration. -/
def eight : Fin 8 → ℤ × ℤ :=
  ![(0, 0), (2, 1), (6, 0), (5, 2), (6, 6), (4, 5), (0, 6), (1, 4)]

theorem eight_injective : Function.Injective eight := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem eight_generalPosition : GeneralPosition eight := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem eight_no_five_certificate : NoNGonCertificate eight 5 := by decide

/-- A completely checked, eight-point, general-position set with no convex pentagon. -/
theorem eight_verified :
    (points eight).card = 8 ∧ NonTrilinear (points eight : Set ℝ²) ∧
      ¬ HasConvexNGon 5 (points eight : Set ℝ²) :=
  certified_configuration eight_injective eight_generalPosition eight_no_five_certificate

#print axioms point_injective
#print axioms not_collinear_of_det_ne_zero
#print axioms Inside.mem_convexHull
#print axioms nonTrilinear_points
#print axioms not_hasConvexNGon_of_cover
#print axioms not_hasConvexNGon_of_certificate
#print axioms not_hasConvexNGon_of_check
#print axioms not_hasConvexNGon_of_no_allowed
#print axioms not_hasConvexNGon_of_forbidden_sets
#print axioms certified_configuration
#print axioms eight_injective
#print axioms eight_generalPosition
#print axioms eight_no_five_certificate
#print axioms eight_verified

end Erdos107.Certificate
