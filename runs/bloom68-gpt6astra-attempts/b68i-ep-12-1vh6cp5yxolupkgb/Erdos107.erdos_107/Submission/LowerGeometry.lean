import Submission.ConvexChains

/-!
# Geometry for the Erdős--Szekeres lower construction

Determinant certificates for a point in a triangle, and the resulting obstruction
inside a convex-independent set. No polygon boundary parametrization is needed.
-/

open EuclideanGeometry
namespace ESLower

noncomputable abbrev orient (a b c : ℝ²) : ℝ :=
  ESExistence.turn (fun p => p 0) (fun p => p 1) a b c

lemma orient_cyclic (a b c : ℝ²) : orient a b c = orient b c a :=
  ESExistence.turn_cyclic _ _ _ _ _

lemma orient_swap (a b c : ℝ²) : orient a b c = -orient a c b :=
  ESExistence.turn_swap _ _ _ _ _

lemma orient_translate (v a b c : ℝ²) :
    orient (v + a) (v + b) (v + c) = orient a b c := by
  simp only [orient, ESExistence.turn, PiLp.add_apply]
  ring

lemma orient_eq_zero_of_collinear {a b c : ℝ²} (h : Collinear ℝ {a, b, c}) :
    orient a b c = 0 := by
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mp h
  obtain ⟨r, hr⟩ := hv a (by simp)
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hr, hs, ht]
  simp only [orient, ESExistence.turn, vadd_eq_add, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- The three signed subareas give nonnegative barycentric coordinates. -/
lemma mem_convexHull_triangle {a b c p : ℝ²} (h : 0 < orient a b c)
    (h₁ : 0 ≤ orient b c p) (h₂ : 0 ≤ orient c a p) (h₃ : 0 ≤ orient a b p) :
    p ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  apply mem_convexHull_iff_exists_fintype.mpr
  refine ⟨Fin 3, inferInstance,
    ![orient b c p / orient a b c, orient c a p / orient a b c,
      orient a b p / orient a b c], ![a, b, c], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact div_nonneg h₁ h.le
    · exact div_nonneg h₂ h.le
    · exact div_nonneg h₃ h.le
  · rw [Fin.sum_univ_three]
    change orient b c p / orient a b c + orient c a p / orient a b c +
      orient a b p / orient a b c = 1
    field_simp
    simp only [orient, ESExistence.turn]
    ring
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    change (orient b c p / orient a b c) • a + (orient c a p / orient a b c) • b +
      (orient a b p / orient a b c) • c = p
    ext i
    fin_cases i <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp <;> simp only [orient, ESExistence.turn] <;> norm_num <;> ring

/-- A cap triple with a point strictly above its three secants is not independent. -/
lemma not_convexIndep_quad {S : Set ℝ²} {a b c d : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hcb : c ≠ b) (hdb : d ≠ b)
    (h₀ : 0 < orient a c d) (h₁ : 0 ≤ orient b c d)
    (h₂ : 0 ≤ orient a b d) (h₃ : orient a b c ≤ 0) :
    ¬ ConvexIndep S := by
  intro hS
  apply hS b hb
  apply convexHull_mono (s := {a, c, d}) (t := S \ {b})
  · intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨ha, hab⟩
    · exact ⟨hc, hcb⟩
    · exact ⟨hd, hdb⟩
  · apply mem_convexHull_triangle h₀
    · rwa [← orient_cyclic b c d]
    · rw [orient_cyclic d a b]
      exact h₂
    · rw [orient_swap a c b]
      linarith

end ESLower
