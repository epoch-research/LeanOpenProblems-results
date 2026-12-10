import Submission.WebObstruction

/-!
# The finite web obstruction in the Euclidean plane

This connects the homogeneous-coordinate obstruction to Mathlib's affine
collinearity and to `NonCollinearFor 5`. No density-to-web assertion is used.
-/

namespace WebObstruction

open EuclideanGeometry

/-- The usual affine chart in the real projective plane. -/
def homogeneous (p : ℝ²) : Vec := ![p 0, p 1, 1]

lemma homogeneous_distinct {ι : Type*} {P : ι → ℝ²}
    (hP : Function.Injective P) : Distinct (homogeneous ∘ P) := by
  intro i j hij h
  apply hij
  apply hP
  have hx := congrFun h 1
  have hy := congrFun h 0
  simp [homogeneous, cross_apply] at hx hy
  ext k
  fin_cases k <;> dsimp <;> linarith

lemma homogeneous_collinear {p q r : ℝ²}
    (h : _root_.Collinear ℝ {p, q, r}) :
    Collinear (homogeneous p) (homogeneous q) (homogeneous r) := by
  obtain ⟨v, hv⟩ :=
    (collinear_iff_of_mem (show p ∈ ({p, q, r} : Set ℝ²) by simp)).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [ha, hb]
  simp [Collinear, det_formula, homogeneous, vadd_eq_add,
    PiLp.add_apply, PiLp.smul_apply]
  ring

lemma linearForm_coordinates (l : Vec →ₗ[ℝ] ℝ) (v : Vec) :
    l v = v 0 * l ![1, 0, 0] + v 1 * l ![0, 1, 0] + v 2 * l ![0, 0, 1] := by
  have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- A nonzero homogeneous linear form cuts out an affine line or the empty set
in the standard affine chart. In either case its zero set is collinear. -/
lemma homogeneous_zero_set_collinear (l : Vec →ₗ[ℝ] ℝ) (hl : l ≠ 0) :
    _root_.Collinear ℝ {p : ℝ² | l (homogeneous p) = 0} := by
  let a := l ![1, 0, 0]
  let b := l ![0, 1, 0]
  let c := l ![0, 0, 1]
  have heval (p : ℝ²) : l (homogeneous p) = p 0 * a + p 1 * b + c := by
    simpa [homogeneous, a, b, c] using linearForm_coordinates l (homogeneous p)
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · have hc : c ≠ 0 := by
        intro hc
        apply hl
        apply LinearMap.ext
        intro v
        change l v = 0
        rw [linearForm_coordinates]
        change v 0 * a + v 1 * b + v 2 * c = 0
        simp [ha, hb, hc]
      have hempty : {p : ℝ² | l (homogeneous p) = 0} = ∅ := by
        ext p
        simp [heval, ha, hb, hc]
      rw [hempty]
      exact collinear_empty ℝ ℝ²
    · apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      refine ⟨!₂[-c / a, 0], !₂[0, 1], ?_⟩
      intro p hp
      have he : p 0 * a + c = 0 := by simpa [heval, hb] using hp
      refine ⟨p 1, ?_⟩
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        simp
        apply (eq_div_iff ha).mpr
        linarith
      · simp
  · apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨!₂[0, -c / b], !₂[1, -a / b], ?_⟩
    intro p hp
    have he : p 0 * a + p 1 * b + c = 0 := by simpa [heval] using hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp
      rw [← mul_div_assoc, ← add_div]
      apply (eq_div_iff hb).mpr
      linarith

/-- Injectively labelled affine points in a set with no five collinear satisfy
the homogeneous no-five hypothesis. -/
lemma homogeneous_noFive {ι : Type*} {S : Set ℝ²} {P : ι → ℝ²}
    (hS : NonCollinearFor 5 S) (hP : Function.Injective P)
    (hmem : ∀ i, P i ∈ S) : NoFive (homogeneous ∘ P) := by
  classical
  intro l hl T hT
  by_contra hcard
  have hlarge : 5 ≤ T.card := by omega
  obtain ⟨U, hUT, hU⟩ := Finset.exists_subset_card_eq hlarge
  have hsub : P '' (U : Set ι) ⊆ S := by
    rintro _ ⟨i, _, rfl⟩
    exact hmem i
  have hfin : (P '' (U : Set ι)).Finite := U.finite_toSet.image P
  have hncard : (P '' (U : Set ι)).ncard = 5 := by
    rw [Set.ncard_image_of_injective _ hP, Set.ncard_coe_finset, hU]
  apply hS _ hsub hfin hncard
  apply (homogeneous_zero_set_collinear l hl).subset
  rintro _ ⟨i, hi, rfl⟩
  exact hT i (hUT hi)

/-- The side-four sum/difference pattern cannot occur as distinct points of a
real Euclidean-plane set with no five collinear. -/
theorem affine_side_four_web_forbidden {S : Set ℝ²}
    (hS : NonCollinearFor 5 S) (P : FullLabel → ℝ²)
    (hP : Function.Injective P) (hmem : ∀ i, P i ∈ S)
    (hsum : ∀ i j : Fin 4, _root_.Collinear ℝ
      {P (.a i), P (.b j), P (.c (sumIndex i j))})
    (hdiff : ∀ i j : Fin 4, _root_.Collinear ℝ
      {P (.a i), P (.b j), P (.d (differenceIndex i j))}) : False := by
  apply side_four_web_forbidden (homogeneous ∘ P)
    (homogeneous_distinct hP) _ (homogeneous_noFive hS hP hmem)
  constructor
  · intro i j
    exact homogeneous_collinear (hsum i j)
  · intro i j
    exact homogeneous_collinear (hdiff i j)

end WebObstruction
