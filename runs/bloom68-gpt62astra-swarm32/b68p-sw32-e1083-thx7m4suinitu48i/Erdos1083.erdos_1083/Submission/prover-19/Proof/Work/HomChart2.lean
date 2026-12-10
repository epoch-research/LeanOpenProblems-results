import Submission.Proof.Work.RootSlice
import Submission.Proof.Work.PolarRanks28

/-! # Homogeneous coordinates for an actual affine grade-one chart

The linear inclusion into the old ambient space has one more coordinate than the
space of directions.  Its grade column is the actual chart origin, even when the
space of directions is zero. Pullbacks along it restrict to both arguments of a form.
-/

noncomputable section
namespace RootSlice

/-- Homogeneous coordinates of an affine point, with the distinguished grade at `none`. -/
def gradeOne {n : ℕ} (z : Fin n → ℝ) (i : Option (Fin n)) : ℝ := i.elim 1 z

@[simp] theorem gradeOne_none {n : ℕ} (z : Fin n → ℝ) : gradeOne z none = 1 := rfl
@[simp] theorem gradeOne_some {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : gradeOne z (some i) = z i := rfl

namespace Chart
open Module (finrank)
open Erdos1083.PolarSection (formRank)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ℓ : V →ₗ[ℝ] ℝ} {U : Submodule ℝ V} {n : ℕ} (c : Chart ℓ U n)

/-- The homogeneous map for this chart, with the grade slot mapping to the
specified original origin and the remaining slots mapping by its direction map. -/
def homLift : (Option (Fin n) → ℝ) →ₗ[ℝ] V where
  toFun w := w none • c.x0 + c.A (fun i ↦ w (some i))
  map_add' x y := by
    change (x none + y none) • c.x0 + c.A ((fun i ↦ x (some i)) + (fun i ↦ y (some i))) = _
    rw [add_smul, map_add]
    abel
  map_smul' r x := by
    change (r * x none) • c.x0 + c.A (r • (fun i ↦ x (some i))) = r • (_ + _)
    rw [mul_smul, map_smul, smul_add]

@[simp] theorem homLift_gradeOne (z : Fin n → ℝ) : c.homLift (gradeOne z) = c.F z := by
  change (1 : ℝ) • c.x0 + c.A z = c.x0 + c.A z
  rw [one_smul]

@[simp] theorem ell_homLift (w : Option (Fin n) → ℝ) : ℓ (c.homLift w) = w none := by
  change ℓ (w none • c.x0 + c.A _) = _
  rw [map_add, map_smul, c.ell_x0, smul_eq_mul, mul_one]
  rw [show ℓ (c.A (fun i ↦ w (some i))) = 0 from (c.dir _).property, add_zero]

theorem homLift_injective : Function.Injective c.homLift := by
  intro v w h
  have h0 : v none = w none := by simpa only [c.ell_homLift] using congrArg ℓ h
  change v none • c.x0 + c.A _ = w none • c.x0 + c.A _ at h
  rw [h0] at h
  have hdir := c.A_injective (add_left_cancel h)
  funext i
  cases i with
  | none => exact h0
  | some j => exact congrFun hdir j

theorem homLift_mem (w : Option (Fin n) → ℝ) : c.homLift w ∈ U :=
  U.add_mem (U.smul_mem _ c.x0_mem) (c.dir _).val.property

/-- The homogeneous image is the *entire* old section, not its direction hyperplane. -/
theorem range_homLift : c.homLift.range = U := by
  refine le_antisymm (by rintro _ ⟨v, rfl⟩; exact c.homLift_mem v) ?_
  intro x hx
  have hx' : x - ℓ x • c.x0 ∈ c.A.range := by
    rw [c.range_A]
    refine ⟨U.sub_mem hx (U.smul_mem _ c.x0_mem), ?_⟩
    change ℓ (x - ℓ x • c.x0) = 0
    rw [map_sub, map_smul, c.ell_x0, smul_eq_mul, mul_one, sub_self]
  obtain ⟨z, hz⟩ := hx'
  refine ⟨fun i ↦ i.elim (ℓ x) z, ?_⟩
  change ℓ x • c.x0 + c.A z = x
  rw [hz, add_sub_cancel]

/-- The same inclusion as coordinates on the original section. -/
def homEquiv : (Option (Fin n) → ℝ) ≃ₗ[ℝ] U :=
  (LinearEquiv.ofInjective c.homLift c.homLift_injective).trans
    (LinearEquiv.ofEq _ _ c.range_homLift)

@[simp] theorem coe_homEquiv (w : Option (Fin n) → ℝ) : (c.homEquiv w : V) = c.homLift w := rfl

/-- The chart inclusion restricts to an isomorphism on *every* old test space. -/
def homCutEquiv (J : Submodule ℝ V) : J.comap c.homLift ≃ₗ[ℝ] (J ⊓ U : Submodule ℝ V) :=
  (Submodule.equivMapOfInjective c.homLift c.homLift_injective (J.comap c.homLift)).trans
    (LinearEquiv.ofEq _ _ (by rw [Submodule.map_comap_eq, c.range_homLift, inf_comm]))

@[simp] theorem coe_homCutEquiv (J : Submodule ℝ V) (w : J.comap c.homLift) :
    (c.homCutEquiv J w : V) = c.homLift w := rfl

theorem finrank_homCut (J : Submodule ℝ V) :
    finrank ℝ (J.comap c.homLift) = finrank ℝ (J ⊓ U : Submodule ℝ V) := (c.homCutEquiv J).finrank_eq

/-- Restricting a pulled-back form corresponds to pulling back the genuine restricted
form by the restricted coordinate equivalence and its dual. This statement requires
neither a nonsingular nor a symmetric form. -/
theorem formRank_homCut (B : LinearMap.BilinForm ℝ V) (J : Submodule ℝ V) :
    formRank (B.compl₁₂ c.homLift c.homLift) (J.comap c.homLift) = formRank B (J ⊓ U) := by
  let e := c.homCutEquiv J
  have h : LinearMap.BilinForm.restrict (B.compl₁₂ c.homLift c.homLift) (J.comap c.homLift) =
      e.dualMap.toLinearMap.comp (LinearMap.comp (B.restrict (J ⊓ U)) e.toLinearMap) := by ext; rfl
  rw [formRank, h, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e.range,
    LinearEquiv.finrank_map_eq]

end Chart
end RootSlice
