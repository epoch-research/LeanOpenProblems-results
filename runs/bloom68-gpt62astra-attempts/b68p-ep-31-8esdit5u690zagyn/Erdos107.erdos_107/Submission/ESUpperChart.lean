import Submission.ESUpperChains

/-!
# Choosing abscissas in the plane

Use the shear `(x,y) ↦ (x+t*y,y)`. There are only finitely many forbidden
values of `t`. We keep the original points and use two linear functionals on
them; in particular there will be no need to transport convex hulls.
-/

open EuclideanGeometry

namespace ES107Upper

noncomputable def ordinate : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ 1

noncomputable def abscissa (t : ℝ) : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ 0 + t • ordinate

private theorem chart_ext (t : ℝ) {a b : ℝ²} (hX : abscissa t a = abscissa t b)
    (hY : ordinate a = ordinate b) : a = b := by
  change a 0 + t * a 1 = b 0 + t * b 1 at hX
  change a 1 = b 1 at hY
  rw [hY] at hX
  apply PiLp.ext
  intro i
  fin_cases i <;> first | exact add_right_cancel hX | exact hY

/-- In a suitable shear chart all points of a finite set have distinct abscissas. -/
theorem exists_abscissa (P : Finset ℝ²) : ∃ t : ℝ, (P : Set ℝ²).InjOn (abscissa t) := by
  classical
  let bad : ℝ² × ℝ² → ℝ := fun (a,b) => (a 0 - b 0) / (b 1 - a 1)
  obtain ⟨t,ht⟩ := ((P ×ˢ P).image bad).exists_notMem
  refine ⟨t, ?_⟩
  intro a ha b hb hx
  apply chart_ext t hx
  by_contra hne
  change a 1 ≠ b 1 at hne
  change a 0 + t * a 1 = b 0 + t * b 1 at hx
  apply ht
  refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr hne.symm)).2
  linear_combination hx

noncomputable def slope (X Y : ℝ² →ₗ[ℝ] ℝ) (a b : ℝ²) : ℝ := (Y b - Y a) / (X b - X a)

/-- Equality of consecutive slopes puts the third point on the line of the first two. -/
private theorem collinear_of_slope_eq (X Y : ℝ² →ₗ[ℝ] ℝ)
    (hxy : ∀ {p q}, X p = X q → Y p = Y q → p = q) {a b c : ℝ²}
    (hx : X a < X b) (hx' : X b < X c) (hs : slope X Y a b = slope X Y b c) :
    Collinear ℝ {a,b,c} := by
  have h₁ := sub_ne_zero.mpr hx.ne'
  have h₂ := sub_ne_zero.mpr hx'.ne'
  have e := (div_eq_div_iff h₁ h₂).mp hs
  let r := (X c - X b) / (X b - X a)
  have hc : c = r • (b-a) + b := by
    apply hxy <;> simp only [map_add, map_smul, map_sub, smul_eq_mul, r]
    · field_simp [h₁]; ring
    · field_simp [h₁]; linear_combination -e
  have hb : b ∈ ({a,b,c} : Set ℝ²) := by simp
  apply (collinear_iff_of_mem hb).2
  refine ⟨b-a, ?_⟩
  intro p hp
  rcases hp with rfl | rfl | hp
  · exact ⟨-1, by simp [vadd_eq_add]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨r, (Set.mem_singleton_iff.mp hp).trans hc⟩

/-- The general-position assumption in the specification suffices for the
abstract cups/caps recurrence in some chart. -/
theorem exists_slopePosition (P : Finset ℝ²) (h : NonTrilinear (P : Set ℝ²)) :
    ∃ t : ℝ, SlopePosition (abscissa t) (slope (abscissa t) ordinate) P := by
  obtain ⟨t,ht⟩ := exists_abscissa P
  refine ⟨t, ht, ?_⟩
  intro a b c ha hb hc hab hbc he
  apply h ha hb hc (fun e => hab.ne (congrArg _ e)) (fun e => hbc.ne (congrArg _ e))
    (fun e => (hab.trans hbc).ne (congrArg _ e))
  exact collinear_of_slope_eq _ _ (chart_ext t) hab hbc he

end ES107Upper
