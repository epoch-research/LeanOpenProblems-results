import Submission.UpperBound.Geometry

/-! # Generic invertible shears and preservation of convex independence

There are only finitely many forbidden shear parameters for a finite set.
The resulting coordinate change is a linear equivalence, preserves signed
areas and non-collinearity, and transports actual convex polygons.
-/

open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower ErdosSzekeresExistence

namespace ErdosSzekeresUpper
noncomputable section

/-- The determinant-one shear `(x,y) ↦ (x+t*y,y)`. -/
def shear (t : ℝ) (p : ℝ²) : ℝ² := WithLp.toLp 2 ![p 0 + t * p 1, p 1]

@[simp] lemma shear_zero (t : ℝ) (p : ℝ²) : shear t p 0 = p 0 + t * p 1 := rfl
@[simp] lemma shear_one (t : ℝ) (p : ℝ²) : shear t p 1 = p 1 := rfl

@[simp] lemma shear_neg (t : ℝ) (p : ℝ²) : shear (-t) (shear t p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp
  · rfl

@[simp] lemma shear_neg' (t : ℝ) (p : ℝ²) : shear t (shear (-t) p) = p := by
  simpa only [neg_neg] using shear_neg (-t) p

/-- The shear is invertible, with inverse parameter `-t`. -/
def shearEquiv (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun := shear t
  invFun := shear (-t)
  left_inv := shear_neg t
  right_inv := shear_neg' t
  map_add' := by
    intro p q
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [shear, PiLp.add_apply]
      ring
    · rfl
  map_smul' := by
    intro r p
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [shear, PiLp.smul_apply, smul_eq_mul]
      ring
    · rfl

@[simp] lemma shearEquiv_apply (t : ℝ) (p : ℝ²) : shearEquiv t p = shear t p := rfl
@[simp] lemma shearEquiv_symm_apply (t : ℝ) (p : ℝ²) : (shearEquiv t).symm p = shear (-t) p := rfl

lemma shear_injective (t : ℝ) : Function.Injective (shear t) := (shearEquiv t).injective

@[simp] lemma turn_shear (t : ℝ) (a b c : ℝ²) :
    turn (shear t a) (shear t b) (shear t c) = turn a b c := by
  simp only [turn, shear_zero, shear_one]
  ring

/-- A generic shear separates all horizontal coordinates of any finite set. -/
theorem exists_distinctX_shear (S : Finset ℝ²) :
    ∃ t : ℝ, DistinctX (S.image (shear t)) := by
  classical
  let bad : Finset ℝ := (S ×ˢ S).image
    (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := bad.exists_notMem
  refine ⟨t, ?_⟩
  intro a ha b hb hab
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  simp only [shear_zero] at hab
  have hpq : p = q := by
    by_cases hy : p 1 = q 1
    · apply PiLp.ext
      intro i
      fin_cases i
      · rw [hy] at hab
        exact add_right_cancel hab
      · exact hy
    · exfalso
      apply ht
      apply Finset.mem_image.mpr
      refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
      nlinarith
  rw [hpq]

@[simp] lemma card_shear (t : ℝ) (S : Finset ℝ²) :
    (S.image (shear t)).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (shear_injective t)

/-- A shear preserves actual plane general position. -/
lemma nonTrilinear_shear (t : ℝ) {S : Finset ℝ²} (hg : NonTrilinear (S : Set ℝ²)) :
    NonTrilinear (S.image (shear t) : Set ℝ²) := by
  intro a ha b hb c hc hab hbc hac hcol
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  have hpq : p ≠ q := fun h => hab (congrArg (shear t) h)
  have hqr : q ≠ r := fun h => hbc (congrArg (shear t) h)
  have hpr : p ≠ r := fun h => hac (congrArg (shear t) h)
  have ht : turn p q r = 0 := by simpa only [turn_shear] using turn_eq_zero_of_collinear hcol
  exact hg hp hq hr hpq hqr hpr (collinear_of_turn_eq_zero hpq ht)

/-- Injective linear maps preserve the actual convex-hull definition of independence. -/
lemma convexIndep_image_linearMap (f : ℝ² →ₗ[ℝ] ℝ²) (hf : Function.Injective f)
    {S : Set ℝ²} (hS : ConvexIndep S) : ConvexIndep (f '' S) := by
  intro p hp hmem
  obtain ⟨q, hq, rfl⟩ := hp
  have him : f '' (S \ {q}) = f '' S \ {f q} := by rw [Set.image_sdiff hf, Set.image_singleton]
  rw [← him, ← f.image_convexHull] at hmem
  obtain ⟨r, hr, heq⟩ := hmem
  have hrq : r = q := hf heq
  subst r
  exact hS q hq hr

lemma hasConvexNGon_image_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) {n : ℕ} {S : Set ℝ²}
    (h : HasConvexNGon n S) : HasConvexNGon n (e '' S) := by
  classical
  obtain ⟨T, hcard, hsub, hci⟩ := h
  refine ⟨T.image e, (Finset.card_image_of_injective T e.injective).trans hcard, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_mono hsub
  · rw [Finset.coe_image]
    exact convexIndep_image_linearMap e.toLinearMap e.injective hci

/-- Convex polygons transport in both directions through a linear coordinate equivalence. -/
theorem hasConvexNGon_image_linearEquiv_iff (e : ℝ² ≃ₗ[ℝ] ℝ²) (n : ℕ) (S : Set ℝ²) :
    HasConvexNGon n (e '' S) ↔ HasConvexNGon n S := by
  constructor
  · intro h
    have hh := hasConvexNGon_image_linearEquiv e.symm h
    simpa only [Set.image_image, Function.comp_def, LinearEquiv.symm_apply_apply, Set.image_id'] using hh
  · exact hasConvexNGon_image_linearEquiv e

/-- A shear does not change whether the finite set contains a convex `n`-gon. -/
lemma hasConvexNGon_shear_iff (t : ℝ) (n : ℕ) (S : Finset ℝ²) :
    HasConvexNGon n (S.image (shear t) : Set ℝ²) ↔ HasConvexNGon n S := by
  rw [Finset.coe_image]
  exact hasConvexNGon_image_linearEquiv_iff (shearEquiv t) n S

end
end ErdosSzekeresUpper
