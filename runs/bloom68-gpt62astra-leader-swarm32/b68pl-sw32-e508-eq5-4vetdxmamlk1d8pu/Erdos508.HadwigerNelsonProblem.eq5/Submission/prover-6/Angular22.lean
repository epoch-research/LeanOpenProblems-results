import Mathlib

/-! # Conversion between unit-additive-circle and ordinary real angular a.e. statements -/
namespace HN
open Set Filter MeasureTheory

/-- No measurability hypothesis on the mark is needed. The quotient map preserves the
measure class from Lebesgue measure on the entire line, not merely on one period. -/
theorem ae_unitAddCircle_iff_coe (P : AddCircle (1 : ℝ) → Prop) :
    (∀ᵐ u : AddCircle (1:ℝ), P u) ↔ ∀ᵐ t : ℝ, P t := by
  constructor
  · intro h
    have hi : ⋃ k : ℤ, Ioc (k:ℝ) ((k:ℝ)+1) = univ := by
      apply eq_univ_iff_forall.mpr
      intro x
      refine mem_iUnion.mpr ⟨⌈x⌉-1, ?_⟩
      change (((⌈x⌉-1:ℤ):ℝ) < x ∧ x ≤ ((⌈x⌉-1:ℤ):ℝ)+1)
      push_cast; constructor <;> linarith [Int.ceil_lt_add_one x,Int.le_ceil x]
    have H := (ae_restrict_iUnion_iff (μ:=volume) (fun k : ℤ ↦ Ioc (k:ℝ) ((k:ℝ)+1))
      (fun x : ℝ ↦ P x)).2 (fun k ↦ (AddCircle.measurePreserving_mk 1 k).quasiMeasurePreserving.ae h)
    simpa only [hi, Measure.restrict_univ] using H
  · intro h
    let e := AddCircle.equivIoc (1:ℝ) (0:ℝ)
    have he : MeasurePreserving (fun u ↦ (e u : ℝ)) volume (volume.restrict (Ioc 0 (0+1))) :=
      (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc 1)
    have heq (u : AddCircle (1:ℝ)) : (((e u : ℝ) : AddCircle (1:ℝ))) = u := e.symm_apply_apply u
    simpa only [heq] using he.quasiMeasurePreserving.ae (ae_restrict_of_ae h)

/-- Converts normalized circle angles on `AddCircle 1` to unnormalized real angles in
radians, preserving and reflecting null sets, including nonmeasurable subsets of null sets. -/
theorem ae_toCircle_iff_circleExp (P : Circle → Prop) :
    (∀ᵐ u : AddCircle (1:ℝ), P u.toCircle) ↔ ∀ᵐ t : ℝ, P (Circle.exp t) := by
  rw [ae_unitAddCircle_iff_coe]
  simp only [AddCircle.toCircle_apply_mk,div_one]
  have hr : 2*Real.pi ≠ 0 := Real.two_pi_pos.ne'
  constructor
  · intro h
    have hp := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hr)).ae h
    simpa only [smul_eq_mul, ←mul_assoc,mul_inv_cancel₀ hr,one_mul] using hp
  · intro h
    exact (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hr).ae h

end HN
