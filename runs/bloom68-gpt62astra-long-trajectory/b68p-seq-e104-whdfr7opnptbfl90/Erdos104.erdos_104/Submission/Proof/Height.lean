import Submission.Proof.HeightReduction
import Submission.Proof.HeightChart

/-!
# Scalar heights for the pole layers

Public entry point. The places in these statements are not an axiomatized family:
they are all normalized discrete valuations trivial on `k`. The field may be *any*
finite extension of `RatFunc k`, with its compatible `k`-algebra structure.

For a finite computation `exists_common_support` permits a single place list for
all poles and all pairs. A smaller list still satisfies the upper capacities.
-/

namespace Audit104.Height
noncomputable section
open scoped Classical
open IntermediateField
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Chord form, with oriented turns `u/w`. This is local; no conjugate place is needed. -/
theorem Place.pole_trace_ratio (P : Place k F) {u w : F} (hu : u ≠ 0) (hw : w ≠ 0) :
    P.pole (2 - u / w - w / u) = (P.ord u - P.ord w).natAbs := by
  simpa only [inv_div, P.ord_div hu hw] using P.pole_trace_turn (div_ne_zero hu hw)

private theorem sum_finset_le {ι : Type*} (s : Finset ι) {f : ι → ℕ} (hf : f.HasFiniteSupport) :
    ∑ i ∈ s, f i ≤ ∑ᶠ i, f i := by
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hf.toFinset)
    (fun i hi ↦ Finset.mem_union_right _ (hf.mem_toFinset.mpr hi))]
  exact Finset.sum_le_sum_of_subset Finset.subset_union_left

variable (k) [hc : IsAlgClosed k] [hz : CharZero k] [ar : Algebra (RatFunc k) F]
  [tower : IsScalarTower k (RatFunc k) F] [ff : FunctionField k F]
include hc hz ar tower ff

/-- Height zero singles out exactly the constants, not an unspecified degree-zero part. -/
theorem height_eq_zero_iff (f : F) : height k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  constructor
  · intro h
    by_cases ha : IsAlgebraic k f
    · have : FiniteDimensional k k⟮f⟯ := adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp ha)
      obtain ⟨c, hc'⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮f⟯)).2
        (AdjoinSimple.gen k f)
      exact ⟨c, congrArg (fun x : k⟮f⟯ ↦ (x : F)) hc'⟩
    · have := FunctionField.finiteDimensional_of_adjoin_transcendental ha
      rw [height_eq_finrank k ha] at h
      exact False.elim ((Module.finrank_pos (R := k⟮f⟯) (M := F)).ne' h)
  · rintro ⟨c, rfl⟩; exact height_const k c

/-- Choose one finite list of places simultaneously for hub functions and endpoint pairs.
The finsets in this statement may also be the images of finite lists of physical pins. -/
theorem exists_common_support (A B : Finset F) :
    ∃ s : Finset (Place k F),
      (∀ f ∈ A, Function.support (fun P : Place k F ↦ P.pole f) ⊆ ↑s) ∧
      ∀ f ∈ B, ∀ g ∈ B, Function.support (fun P : Place k F ↦ P.contact f g) ⊆ ↑s := by
  let s₁ := A.biUnion fun f ↦ (finite_pole k f).toFinset
  let s₂ := (B ×ˢ B).biUnion fun fg ↦ (finite_contact k fg.1 fg.2).toFinset
  refine ⟨s₁ ∪ s₂, fun f hf P hP ↦ Finset.mem_union_left _ ?_,
    fun f hf g hg P hP ↦ Finset.mem_union_right _ ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨f, hf, (finite_pole k f).mem_toFinset.mpr hP⟩
  · exact Finset.mem_biUnion.mpr ⟨(f, g), Finset.mem_product.mpr ⟨hf, hg⟩,
      (finite_contact k f g).mem_toFinset.mpr hP⟩

theorem sum_pole_le_height (s : Finset (Place k F)) (f : F) :
    ∑ P ∈ s, P.pole f ≤ height k f := sum_finset_le s (finite_pole k f)

theorem sum_contact_le (s : Finset (Place k F)) {f g : F} (h : f ≠ g) :
    ∑ P ∈ s, P.contact f g ≤ height k f + height k g :=
  (sum_finset_le s (finite_contact k f g)).trans_eq (sum_contact k h)

end
end Audit104.Height
