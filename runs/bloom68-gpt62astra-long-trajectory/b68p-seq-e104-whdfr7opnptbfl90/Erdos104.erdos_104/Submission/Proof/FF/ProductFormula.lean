import Submission.Proof.FF.ZeroFiber
import Mathlib.NumberTheory.FunctionField
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Unweighted product formula on all normalized places

For a transcendental `z` the chart with `X ↦ z` has normalization finite over `k[X]`
(separability follows from characteristic zero). Count its fibre above zero, then
repeat with `z⁻¹`. The two rational subfields are equal. Algebraic elements have order
zero at every place. No finiteness of the set of places, genus bound, or separate
product-formula / ramification hypothesis is assumed.
-/

namespace Audit104.Height
noncomputable section
open Polynomial IntermediateField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Zeros counted with their actual normalized orders, without residue-degree weights. -/
theorem zeroFiber [IsAlgClosed k] [CharZero k] {z : F} (hz : Transcendental k z)
    [FiniteDimensional k⟮z⟯ F] :
    ∃ s : Finset (Place k F), (∀ P, P ∈ s ↔ 0 < P.ord z) ∧
      ∑ P ∈ s, P.ord z = (Module.finrank k⟮z⟯ F : ℤ) := by
  let K := k⟮z⟯
  let : Algebra k[X] K := (aeval (AdjoinSimple.gen k z)).toRingHom.toAlgebra
  let : Algebra k[X] F := (aeval z).toRingHom.toAlgebra
  let e : RatFunc k ≃ₐ[k[X]] K :=
    AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental z hz).toRingEquiv)
      (RatFunc.algEquivOfTranscendental_algebraMap z hz)
  have : IsFractionRing k[X] K := IsFractionRing.of_algEquiv e
  have : IsScalarTower k[X] K F := .of_algebraMap_eq fun p ↦
    aeval_algebraMap_apply F (AdjoinSimple.gen k z) p
  have : IsScalarTower k k[X] F := .of_algebraMap_eq fun c ↦ (aeval_C z c).symm
  let S := integralClosure k[X] F
  have : CharZero K := inferInstanceAs (CharZero k⟮z⟯)
  have : IsFractionRing S F := integralClosure.isFractionRing_of_finite_extension K F
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain k[X] K F S
  have : IsNoetherian k[X] S := IsIntegralClosure.isNoetherian k[X] K F S
  have : Module.Finite k[X] S := inferInstance
  have : Module.IsTorsionFree k[X] S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraMap_injective_of_field_isFractionRing k[X] S K F)
  let : Algebra k S := ((algebraMap k[X] S).comp (algebraMap k k[X])).toAlgebra
  have : IsScalarTower k S F := .of_algebraMap_eq fun c ↦
    (IsScalarTower.algebraMap_apply k k[X] F c).trans (IsScalarTower.algebraMap_apply k[X] S F _)
  rw [IsFractionRing.finrank_eq k[X] K S F]
  exact zeroFiber_of_chart S z (fun _ ↦ rfl)

/-- The multiplicity of a zero; zero at a pole or a unit and totalized by zero at `f=0`. -/
def Place.zeroOrder (P : Place k F) (f : F) : ℕ := (P.ord f).toNat

/-- The multiplicity of a pole (the negative part of the signed order). -/
def Place.pole (P : Place k F) (f : F) : ℕ := (-P.ord f).toNat

@[simp] theorem Place.zeroOrder_inv (P : Place k F) (f : F) : P.zeroOrder f⁻¹ = P.pole f := by
  simp [Place.zeroOrder, Place.pole]

@[simp] theorem Place.pole_inv (P : Place k F) (f : F) : P.pole f⁻¹ = P.zeroOrder f := by
  simp [Place.zeroOrder, Place.pole]

theorem Place.ord_eq_zeroOrder_sub_pole (P : Place k F) (f : F) :
    P.ord f = (P.zeroOrder f : ℤ) - P.pole f := by unfold Place.pole Place.zeroOrder; omega

/-- Pole degree, on the complete collection of places (not just the finite chart). -/
def height (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F] (f : F) : ℕ :=
  ∑ᶠ P : Place k F, P.pole f

/-- Casting a sum of naturals over an arbitrary index type into the signed orders. -/
theorem cast_finsum {ι : Type*} (f : ι → ℕ) :
    ((∑ᶠ i, f i : ℕ) : ℤ) = ∑ᶠ i, (f i : ℤ) :=
  (Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective f

-- Adapted from TauCeti `FieldTheory/IntermediateField/Adjoin/Inv` (Apache-2.0).
private theorem adjoin_inv (x : F) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))

section Global
variable (k) [hc : IsAlgClosed k] [hz : CharZero k] [ar : Algebra (RatFunc k) F]
  [tower : IsScalarTower k (RatFunc k) F] [ff : FunctionField k F]
include hc hz ar tower ff

private theorem zeros_of_transcendental {z : F} (h : Transcendental k z) :
    (fun P : Place k F ↦ P.zeroOrder z).HasFiniteSupport ∧
      (∑ᶠ P : Place k F, P.zeroOrder z) = Module.finrank k⟮z⟯ F := by
  have := FunctionField.finiteDimensional_of_adjoin_transcendental h
  obtain ⟨s, hs, hsum⟩ := zeroFiber h
  have hsub : Function.support (fun P : Place k F ↦ P.zeroOrder z) ⊆ ↑s := by
    intro P hP
    apply (hs P).mpr
    change (P.ord z).toNat ≠ 0 at hP
    omega
  refine ⟨s.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub]
  apply Int.ofNat_inj.mp
  push_cast
  convert hsum using 1
  exact Finset.sum_congr rfl fun P hP ↦ Int.toNat_of_nonneg ((hs P).mp hP).le

theorem finite_zeroOrder (f : F) : (fun P : Place k F ↦ P.zeroOrder f).HasFiniteSupport := by
  by_cases h : IsAlgebraic k f
  · simpa [Place.zeroOrder, fun P : Place k F ↦ P.ord_eq_zero_of_isAlgebraic h] using
      (Function.hasFiniteSupport_zero : Function.HasFiniteSupport (0 : Place k F → ℕ))
  · exact (zeros_of_transcendental k h).1

theorem finite_pole (f : F) : (fun P : Place k F ↦ P.pole f).HasFiniteSupport := by
  simpa only [Place.zeroOrder_inv] using finite_zeroOrder k f⁻¹

theorem finite_ord (f : F) : (fun P : Place k F ↦ P.ord f).HasFiniteSupport := by
  simp_rw [Place.ord_eq_zeroOrder_sub_pole]
  exact ((finite_zeroOrder k f).fun_comp (g := (↑· : ℕ → ℤ)) rfl).sub
    ((finite_pole k f).fun_comp (g := (↑· : ℕ → ℤ)) rfl)

/-- A transcendental function defines a cover of degree exactly its pole degree. -/
theorem height_eq_finrank {f : F} (hf : Transcendental k f) :
    height k f = Module.finrank k⟮f⟯ F := by
  have hi : Transcendental k f⁻¹ := fun h ↦ hf (IsAlgebraic.inv_iff.mp h)
  have h := (zeros_of_transcendental k hi).2
  rw [adjoin_inv (k := k) f] at h
  simpa only [Place.zeroOrder_inv, height] using h

theorem sum_zeroOrder_eq_height (f : F) : (∑ᶠ P : Place k F, P.zeroOrder f) = height k f := by
  by_cases h : IsAlgebraic k f
  · simp [height, Place.zeroOrder, Place.pole, fun P : Place k F ↦ P.ord_eq_zero_of_isAlgebraic h]
  · exact (zeros_of_transcendental k h).2.trans (height_eq_finrank k h).symm

@[simp] theorem height_inv (f : F) : height k f⁻¹ = height k f := by
  simpa only [height, Place.pole_inv] using sum_zeroOrder_eq_height k f

/-- The signed product formula. The zero input satisfies the identity only by the explicit
convention `ord 0 = 0`; for every nonzero input this is the degree of the principal divisor. -/
theorem productFormula (f : F) : (∑ᶠ P : Place k F, P.ord f) = 0 := by
  simp_rw [Place.ord_eq_zeroOrder_sub_pole]
  rw [finsum_sub_distrib ((finite_zeroOrder k f).fun_comp (g := (↑· : ℕ → ℤ)) rfl)
      ((finite_pole k f).fun_comp (g := (↑· : ℕ → ℤ)) rfl)]
  rw [← cast_finsum, ← cast_finsum, sum_zeroOrder_eq_height, height, sub_self]

end Global
end
end Audit104.Height
