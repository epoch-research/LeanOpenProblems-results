import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.Module.Submodule.Union

/-! # Which generic sheet reads a given special point?

Normality is needed for the *Noether parameter ring*, not for the component
or the old point. In a finite extension of that ring every geometric generic
root of an element comes from an embedding of the whole algebra. Once all
sheets are integral at a reading, a finite union of proper linear subspaces
cannot prevent one sheet from realizing the entire old homomorphism.
-/
namespace Audit104.JetDeform
noncomputable section
open Polynomial Algebra Module

variable {R A Ω : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
  [Algebra R A] [Algebra.IsIntegral R A] [Field Ω] [Algebra R Ω]

/-- A generic sheet of an integral domain over an injective base is injective. -/
theorem sheet_injective [FaithfulSMul R Ω] (e : A →ₐ[R] Ω) : Function.Injective e := by
  apply (RingHom.injective_iff_ker_eq_bot e.toRingHom).mpr
  apply Ideal.eq_bot_of_comap_eq_bot (R := R)
  rw [RingHom.comap_ker]
  rw [show e.toRingHom.comp (algebraMap R A) = algebraMap R Ω from RingHom.ext e.commutes]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R Ω)

/-- Every root of the monic minimal polynomial comes from a whole sheet.
The coefficient ring is normal; the source algebra need not be normal. -/
theorem exists_sheet_at_root [IsTorsionFree R A] [IsIntegrallyClosed R]
    [FaithfulSMul R Ω] [IsAlgClosed Ω] (a : A) (y : Ω) (hy : aeval y (minpoly R a) = 0) :
    ∃ e : A →ₐ[R] Ω, e a = y := by
  let B := Algebra.adjoin R ({a} : Set A)
  let b : B := ⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩
  let pb := Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := R) a)
  have hb : pb.gen = b := Algebra.adjoin.powerBasis'_gen _
  have hm : minpoly R b = minpoly R a := (minpoly.algHom_eq B.val Subtype.val_injective b).symm
  let f : B →ₐ[R] Ω := pb.lift y (by rw [hb, hm]; exact hy)
  let : Algebra B Ω := f.toRingHom.toAlgebra
  have : IsScalarTower R B Ω := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.IsIntegral R B := ⟨fun z ↦ (isIntegral_algHom_iff B.val Subtype.val_injective).1
    (Algebra.IsIntegral.isIntegral (R := R) (z : A))⟩
  have : FaithfulSMul B Ω := (faithfulSMul_iff_algebraMap_injective B Ω).mpr (sheet_injective f)
  have : Algebra.IsIntegral B A := .tower_top R
  let g : A →ₐ[B] Ω := IsAlgClosed.lift
  refine ⟨g.restrictScalars R, ?_⟩
  change g (algebraMap B A b) = _
  rw [g.commutes]; change f b = _; rw [← hb]; exact pb.lift_gen _ _

/-- If each single value agrees on some member of a finite list of linear
maps, one member agrees everywhere. The target can be a field extension. -/
theorem joint_match {k M N ι : Type*} [Field k] [Infinite k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [Finite ι] (s : M →ₗ[k] N) (u : ι → M →ₗ[k] N)
    (h : ∀ a, ∃ i, u i a = s a) : ∃ i, u i = s := by
  by_contra! hn
  have hk (i) : LinearMap.ker (u i - s) ≠ ⊤ := fun ht ↦ hn i
    (sub_eq_zero.mp (LinearMap.ker_eq_top.mp ht))
  obtain ⟨a,ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hk
  obtain ⟨i,hi⟩ := h a
  exact ha i (by simpa only [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero] using hi)

section Reduction
variable {O K : Type*} [CommRing O] [IsDomain O] [Field K]
  [IsTorsionFree R A] [IsIntegrallyClosed R] [FaithfulSMul R Ω] [IsAlgClosed Ω]

/-- Reduction on all integral sheets hits each prescribed scalar. The map
from the integral reading ring into the ambient closure must be injective;
no injectivity at all is demanded of the reading itself. -/
theorem match_scalar (i : R →+* O) (v : O →+* Ω) (hv : Function.Injective v)
    (hi : v.comp i = algebraMap R Ω) (r : O →+* K) (s : A →+* K)
    (hs : s.comp (algebraMap R A) = r.comp i)
    (lift : (A →ₐ[R] Ω) → A →+* O) (hlift : ∀ e a, v (lift e a) = e a) (a : A) :
    ∃ e, r (lift e a) = s a := by
  let p := minpoly R a
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := R) a)
  let q := p.map i
  have heq : q.map v = p.map (algebraMap R Ω) := by rw [Polynomial.map_map,hi]
  have roots (y : Ω) (hy : y ∈ (q.map v).roots) : ∃ e : A →ₐ[R] Ω, e a = y := by
    apply exists_sheet_at_root
    rw [← eval_map_algebraMap, ← heq]; exact (mem_roots'.mp hy).2
  have hq : q.Splits := Splits.of_splits_map_of_injective hv (IsAlgClosed.splits _) fun y hy ↦ by
    obtain ⟨e,rfl⟩ := roots y hy; exact ⟨_,hlift e a⟩
  have hz : s a ∈ (q.map r).roots := by
    apply mem_roots'.mpr
    refine ⟨((hm.map i).map r).ne_zero, ?_⟩
    change (q.map r).eval (s a) = 0
    dsimp only [q]; rw [Polynomial.map_map,← hs,← Polynomial.map_map,eval_map_apply,eval_map_algebraMap]
    simp [p]
  rw [hq.roots_map_of_ne_zero ((hm.map i).map r).ne_zero] at hz
  obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp hz
  obtain ⟨e,he'⟩ := roots (v z) (by rw [hq.roots_map_of_injective hv]; exact Multiset.mem_map.mpr ⟨z,hz,rfl⟩)
  exact ⟨e, (congrArg r (hv ((hlift e a).trans he'))).trans he⟩
end Reduction
end
end Audit104.JetDeform
