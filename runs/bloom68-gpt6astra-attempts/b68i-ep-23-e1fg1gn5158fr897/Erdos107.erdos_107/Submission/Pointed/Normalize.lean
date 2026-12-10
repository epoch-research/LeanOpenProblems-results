import Submission.Pointed.Transport

/-! # A private generic shear and a strictly leftmost root

Only finitely many shear parameters identify two horizontal coordinates.  After a
permitted shear, translate the leftmost point to zero.  All remaining points then
lie in the strictly positive horizontal half-plane.
-/
open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower

namespace ErdosSzekeresPointed
noncomputable section

/-- The determinant-one shear `(x,y) ↦ (x+t*y,y)`. -/
def shear (t : ℝ) (p : ℝ²) : ℝ² := WithLp.toLp 2 ![p 0 + t * p 1, p 1]

@[simp] lemma shear_x (t : ℝ) (p : ℝ²) : shear t p 0 = p 0 + t * p 1 := rfl
@[simp] lemma shear_y (t : ℝ) (p : ℝ²) : shear t p 1 = p 1 := rfl

@[simp] lemma shear_inverse (t : ℝ) (p : ℝ²) : shear (-t) (shear t p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp
  · rfl

/-- The chosen coordinate change is an actual linear equivalence. -/
def shearEquiv (t : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun := shear t
  invFun := shear (-t)
  left_inv := shear_inverse t
  right_inv := by intro p; simpa only [neg_neg] using shear_inverse (-t) p
  map_add' := by
    intro p q
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [shear, PiLp.add_apply]; ring
    · rfl
  map_smul' := by
    intro r p
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [shear, PiLp.smul_apply, smul_eq_mul]; ring
    · rfl

@[simp] lemma turn_shear (t : ℝ) (a b c : ℝ²) :
    turn (shear t a) (shear t b) (shear t c) = turn a b c := by
  simp only [turn, shear_x, shear_y]
  ring

/-- A generic shear separates horizontal coordinates of every finite configuration. -/
lemma exists_distinctX_shear (S : Finset ℝ²) :
    ∃ t : ℝ, DistinctX (S.image (shear t)) := by
  classical
  let bad : Finset ℝ := (S ×ˢ S).image
    (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := bad.exists_notMem
  refine ⟨t, ?_⟩
  intro a ha b hb hab
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  simp only [shear_x] at hab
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

/-- Shear, then move the chosen root to zero. -/
def normalizeEquiv (t : ℝ) (o : ℝ²) : ℝ² ≃ᵃ[ℝ] ℝ² :=
  (shearEquiv t).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ ℝ² (-shear t o))

@[simp] lemma normalizeEquiv_apply (t : ℝ) (o p : ℝ²) :
    normalizeEquiv t o p = shear t p - shear t o := by
  change -shear t o + shear t p = _
  abel

@[simp] lemma normalizeEquiv_root (t : ℝ) (o : ℝ²) : normalizeEquiv t o o = 0 := by simp

@[simp] lemma turn_normalizeEquiv (t : ℝ) (o a b c : ℝ²) :
    turn (normalizeEquiv t o a) (normalizeEquiv t o b) (normalizeEquiv t o c) =
      turn a b c := by
  simp only [normalizeEquiv_apply, sub_eq_add_neg, turn_translate, turn_shear]

/-- Normalize any nonempty finite counterconfiguration without changing its size,
general position, or polygon prohibition. -/
theorem exists_normalized {P : Finset ℝ²} {n : ℕ} (hne : P.Nonempty)
    (hg : NonTrilinear (P : Set ℝ²)) (hno : ¬ HasConvexNGon n P) :
    ∃ R : Finset ℝ², R.card = P.card ∧ 0 ∈ R ∧
      (∀ p ∈ R, p ≠ 0 → 0 < p 0) ∧ NonTrilinear (R : Set ℝ²) ∧
      ¬ HasConvexNGon n R := by
  classical
  obtain ⟨t, ht⟩ := exists_distinctX_shear P
  obtain ⟨o, ho, hmin⟩ := P.exists_min_image (fun p => shear t p 0) hne
  let e := normalizeEquiv t o
  refine ⟨P.image e, Finset.card_image_of_injective P e.injective, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨o, ho, normalizeEquiv_root t o⟩
  · intro p hp hp0
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hlt : shear t o 0 < shear t q 0 := by
      apply lt_of_le_of_ne (hmin q hq)
      intro heq
      have h := ht _ (Finset.mem_image_of_mem _ ho) _ (Finset.mem_image_of_mem _ hq) heq
      have hoq : o = q := (shearEquiv t).injective h
      exact hp0 (by simp [e, ← hoq])
    simpa only [e, normalizeEquiv_apply, PiLp.sub_apply] using sub_pos.mpr hlt
  · apply nonTrilinear_image _ hg
    intro a ha b hb c hc h
    simpa only [e, turn_normalizeEquiv] using h
  · apply noConvexNGon_image e.injective.injOn _ hno
    intro C hC
    exact (e.toAffineMap.image_convexHull C).le

end
end ErdosSzekeresPointed
