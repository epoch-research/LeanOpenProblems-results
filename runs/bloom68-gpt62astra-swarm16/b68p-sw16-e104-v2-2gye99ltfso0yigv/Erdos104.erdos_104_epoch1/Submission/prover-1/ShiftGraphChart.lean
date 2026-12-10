import Mathlib
namespace Erdos104.MatchingWall
open Function
section ShiftChart
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def IsShiftChart (Gu Gv : E → F) (x0 : E)
    (C : OpenPartialHomeomorph (F × F) (E × F)) : Prop :=
  (0, 0) ∈ C.source ∧ C (0, 0) = (x0, Gu x0) ∧
    (∀ s ∈ C.source, (C s).2 = Gu (C s).1 + s.1 ∧ (C s).2 = Gv (C s).1 + s.2) ∧
    ∀ z ∈ C.target, C.symm z = (z.2 - Gu z.1, z.2 - Gv z.1)
variable {Gu Gv : E → F} {x0 : E}
theorem exists_shiftChart_of_hasStrictFDerivAt [CompleteSpace E] [CompleteSpace F]
    {A B : E →L[ℝ] F} (hu : HasStrictFDerivAt Gu A x0) (hv : HasStrictFDerivAt Gv B x0)
    (hroot : Gu x0 = Gv x0) (hbij : Bijective (A - B)) :
    ∃ C, IsShiftChart Gu Gv x0 C := by
  let p : E × F := (x0, Gu x0)
  let R (z : E × F) : F × F := (z.2 - Gu z.1, z.2 - Gv z.1)
  let d := ContinuousLinearEquiv.ofBijective (A - B)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let i := ContinuousLinearEquiv.refl ℝ F
  let L := ((d.skewProd i (-A)).trans (.prodComm ℝ F F)).trans (i.skewProd i (.id ℝ F))
  let fst := ContinuousLinearMap.fst ℝ E F
  let snd := ContinuousLinearMap.snd ℝ E F
  have hL : (L : E × F →L[ℝ] F × F) = (snd - A.comp fst).prod (snd - B.comp fst) := by
    refine ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_
    · exact (sub_eq_add_neg z.2 (A z.1)).symm
    · change (A z.1 - B z.1) + (z.2 + -(A z.1)) = z.2 - B z.1
      abel
  have hR : HasStrictFDerivAt R (L : E × F →L[ℝ] F × F) p := by
    rw [hL]
    exact (hasStrictFDerivAt_snd.sub (hu.comp p hasStrictFDerivAt_fst)).prodMk
      (hasStrictFDerivAt_snd.sub (hv.comp p hasStrictFDerivAt_fst))
  let e := hR.toOpenPartialHomeomorph R
  have hp : p ∈ e.source := hR.mem_toOpenPartialHomeomorph_source
  have he0 : e p = (0, 0) := by change R p = _; simp [R, p, hroot]
  refine ⟨e.symm, ?_, ?_, ?_, ?_⟩
  · rw [← he0]; exact e.map_source hp
  · rw [← he0]; exact e.left_inv hp
  · intro s hs
    have h := e.right_inv hs
    exact ⟨sub_eq_iff_eq_add'.mp (congrArg Prod.fst h),
      sub_eq_iff_eq_add'.mp (congrArg Prod.snd h)⟩
  · intro z _; rfl
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem exists_shiftChart_of_bijective_sub (hu : ContDiffAt ℝ 1 Gu x0)
    (hv : ContDiffAt ℝ 1 Gv x0) (hroot : Gu x0 = Gv x0)
    (hbij : Bijective (fderiv ℝ Gu x0 - fderiv ℝ Gv x0)) :
    ∃ C, IsShiftChart Gu Gv x0 C := by
  let := FiniteDimensional.complete ℝ E
  let := FiniteDimensional.complete ℝ F
  exact exists_shiftChart_of_hasStrictFDerivAt (hu.hasStrictFDerivAt one_ne_zero)
    (hv.hasStrictFDerivAt one_ne_zero) hroot hbij
theorem exists_shiftChart (hu : ContDiffAt ℝ 1 Gu x0) (hv : ContDiffAt ℝ 1 Gv x0)
    (hroot : Gu x0 = Gv x0) (hbij : Bijective (fderiv ℝ (Gu - Gv) x0)) :
    ∃ C, IsShiftChart Gu Gv x0 C := by
  rw [fderiv_sub (hu.differentiableAt one_ne_zero) (hv.differentiableAt one_ne_zero)] at hbij
  exact exists_shiftChart_of_bijective_sub hu hv hroot hbij
end ShiftChart
def planePairHomeomorphFin4 : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₜ (Fin 4 → ℝ) :=
  let e := (Homeomorph.finTwoArrow (X := ℝ)).symm
  (e.prodCongr e).trans (Fin.appendHomeomorph 2 2)
@[simp] theorem planePairHomeomorphFin4_apply_zero (z) : planePairHomeomorphFin4 z 0 = z.1.1 := rfl
@[simp] theorem planePairHomeomorphFin4_apply_one (z) : planePairHomeomorphFin4 z 1 = z.1.2 := rfl
@[simp] theorem planePairHomeomorphFin4_apply_two (z) : planePairHomeomorphFin4 z 2 = z.2.1 := rfl
@[simp] theorem planePairHomeomorphFin4_apply_three (z) : planePairHomeomorphFin4 z 3 = z.2.2 := rfl
end Erdos104.MatchingWall
