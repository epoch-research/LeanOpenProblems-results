import Submission.E101.Topology.RadialPowers

/-! # A compactified subspace inside a larger chart

For the induced norm, no extra choice of chart on the subspace is needed.
The closed locus is exactly the closure of its finite polynomials/vectors.
-/
namespace E101.Radial
open Metric Set
noncomputable section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Include the radial ball of a subspace, isometrically. -/
def subFiber (S : Submodule ℝ V) : C(Fiber S, Fiber V) where
  toFun x := ⟨x.val.val, mem_closedBall_zero_iff.mpr (norm_le_one x)⟩
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem isometry_subFiber (S : Submodule ℝ V) : Isometry (subFiber S) := fun _ _ => rfl

@[simp] theorem subFiber_finite (S : Submodule ℝ V) (v : S) : subFiber S (finite v) = finite v.val := rfl

theorem range_subFiber (S : Submodule ℝ V) : range (subFiber S) = {x : Fiber V | x.val ∈ S} := by
  ext x
  exact ⟨fun ⟨y, h⟩ => h ▸ y.val.property, fun h => ⟨⟨⟨x.val, h⟩, mem_closedBall_zero_iff.mpr (norm_le_one x)⟩, rfl⟩⟩

variable [FiniteDimensional ℝ V]

theorem closure_finite_subspace (S : Submodule ℝ V) : closure (finite '' (S : Set V)) = range (subFiber S) := by
  apply le_antisymm
  · rw [range_subFiber]
    exact closure_minimal (by rintro _ ⟨v, hv, rfl⟩; exact S.smul_mem _ hv)
      (S.closed_of_finiteDimensional.preimage continuous_subtype_val)
  · rintro _ ⟨y, rfl⟩
    apply closure_mono _ (image_closure_subset_closure_image (subFiber S).continuous
      (mem_image_of_mem _ (denseRange_finite y)))
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v.val, v.property, rfl⟩

/-- The ambient transport restricted to a transported subspace is its intrinsic
radial transport, even on infinite arguments. -/
theorem transport_subFiber (E : V ≃ₗ[ℝ] W) (S : Submodule ℝ V) (R : Submodule ℝ W)
    (h : S.map E.toLinearMap = R) (x : Fiber S) :
    transport E (subFiber S x) = subFiber R (transport (E.ofSubmodules S R h) x) := rfl

omit [FiniteDimensional ℝ V] in
/-- In particular a translation-stable polynomial subspace inherits
unipotence from any padded coefficient envelope. -/
theorem nilpotent_on_subspace (E : V ≃ₗ[ℝ] V) (hU : IsNilpotent (delta E)) (S : Submodule ℝ V)
    (h : S.map E.toLinearMap = S) : IsNilpotent (delta (E.ofSubmodules S S h)) := by
  have hp (v : S) (n : ℕ) : ((delta (E.ofSubmodules S S h) ^ n) v).val = (delta E ^ n) v.val := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Module.End.mul_apply, delta_apply, Submodule.coe_sub, LinearEquiv.ofSubmodules_apply, ih]
  obtain ⟨n, hn⟩ := hU
  exact ⟨n, LinearMap.ext fun v => Subtype.ext (by simpa only [hn, LinearMap.zero_apply, Submodule.coe_zero] using hp v n)⟩

end
end E101.Radial
