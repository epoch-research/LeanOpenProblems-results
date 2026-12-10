import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! # Velocities of a tuple in a field extension

`Vel K x` consists of the rows `i ↦ δ (x i)` of actual `K`-derivations of the ambient
field `F`. In characteristic zero, prescribed values on an algebraically independent
family extend to a derivation, even in an ambient field of infinite transcendence degree.
Consequently one can compute this image, its dimension and a field of definition inside
the much smaller coordinate field `K(x)`.
-/

set_option autoImplicit false

namespace Erdos1083.Velocities13

open Module KaehlerDifferential
noncomputable section

variable (K : Type*) {F I : Type*} [Field K] [Field F] [Algebra K F]











def velocity (x : I → F) : Derivation K F F →ₗ[F] (I → F) where
  toFun δ i := δ (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


def Vel (x : I → F) : Submodule F (I → F) := (velocity K x).range





private theorem deriv_eqOn_adjoin {M : Type*} [AddCommGroup M] [Module K M] [Module F M]
    {s : Set F} {δ ε : Derivation K F M} (h : Set.EqOn δ ε s) :
    Set.EqOn δ ε (IntermediateField.adjoin K s) := by
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha => exact h ha
  | algebraMap r => rw [δ.map_algebraMap, ε.map_algebraMap]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | inv a _ ha => rw [δ.leibniz_inv, ε.leibniz_inv, ha]
  | mul a b _ _ ha hb => rw [δ.leibniz, ε.leibniz, ha, hb]








section Differentials

variable {K} [CharZero F]

open scoped IntermediateField.algebraAdjoinAdjoin in
open MvPolynomial in



private theorem basis_differentials {t : I → F} (ht : IsTranscendenceBasis K t) :
    ∃ b : Basis I F Ω[F⁄K], ∀ i, b i = D K F (t i) := by
  let P := MvPolynomial I K
  let E := IntermediateField.adjoin K (Set.range t)
  let S := Algebra.adjoin K (Set.range t)
  let : Algebra P E := ((algebraMap S E).comp ht.1.aevalEquiv.toRingHom).toAlgebra
  let : Algebra P F := (aeval t).toRingHom.toAlgebra
  have : IsScalarTower K P F := IsScalarTower.of_algebraMap_eq fun r => ((aeval t).commutes r).symm
  have : IsScalarTower P E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsFractionRing P E := IsFractionRing.of_ringEquiv_left ht.1.aevalEquiv.toRingEquiv
    (fun _ => rfl)
  have : Algebra.IsAlgebraic E F := ht.isAlgebraic_field
  have : Algebra.FormallyEtale E F := Algebra.FormallyEtale.of_isSeparable E F
  have : Algebra.FormallyEtale P E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P F := Algebra.FormallyEtale.comp P E F
  let bc := isBaseChange_of_formallyEtale K P F
  refine ⟨bc.basis (mvPolynomialBasis K I), fun i => ?_⟩
  rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D]
  exact congrArg (D K F) (aeval_X t i)


theorem exists_derivation_of_independent {x : I → F} (hx : AlgebraicIndependent K x) (v : I → F) :
    ∃ δ : Derivation K F F, ∀ i, δ (x i) = v i := by
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset (s := Set.range x) hx.coe_range
  obtain ⟨b, hb⟩ := basis_differentials hs
  let g (i : I) : s := ⟨x i, hxs ⟨i, rfl⟩⟩
  have hg : Function.Injective g := fun _ _ h => hx.injective (congrArg Subtype.val h)
  let w := Function.extend g v 0
  refine ⟨(b.constr F w).compDer (D K F), fun i => ?_⟩
  change b.constr F w (D K F (g i : F)) = v i
  rw [← hb, Basis.constr_basis]
  exact hg.extend_apply v 0 i

omit [CharZero F] in
private theorem deriv_ext_of_diff_basis {M : Type*} [AddCommGroup M] [Module K M] [Module F M]
    [IsScalarTower K F M] {t : I → F} (b : Basis I F Ω[F⁄K]) (hb : ∀ i, b i = D K F (t i))
    {δ ε : Derivation K F M} (h : ∀ i, δ (t i) = ε (t i)) : δ = ε := by
  have he : δ.liftKaehlerDifferential = ε.liftKaehlerDifferential :=
    b.ext fun i => by rw [hb, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h]
  exact Derivation.ext fun a => by
    simpa only [Derivation.liftKaehlerDifferential_comp_D] using LinearMap.congr_fun he (D K F a)

variable (K) in


theorem exists_extend_derivation (E : IntermediateField K F) (d : Derivation K E F) :
    ∃ δ : Derivation K F F, δ.compAlgebraMap E = d := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  obtain ⟨b, hb⟩ := basis_differentials hs
  obtain ⟨δ, hδ⟩ := exists_derivation_of_independent (hs.1.map' E.val.injective) (fun u : s => d u)
  exact ⟨δ, deriv_ext_of_diff_basis b hb hδ⟩

end Differentials


















variable [CharZero F]


































































section Base

omit [CharZero F]







theorem mem_vel_over_iff (E : IntermediateField K F) (x : I → F) (v : I → F) :
    v ∈ Vel E x ↔ ∃ δ : Derivation K F F, velocity K x δ = v ∧ ∀ a ∈ E, δ a = 0 := by
  constructor
  · rintro ⟨δ, hv⟩
    exact ⟨δ.restrictScalars K, hv, fun a ha => δ.map_algebraMap (⟨a, ha⟩ : E)⟩
  · rintro ⟨δ, hv, hE⟩
    let ε : Derivation E F F := {
      toFun := δ
      map_add' := map_add δ
      map_smul' := fun c a => by
        change δ ((c : F) * a) = (c : F) * δ a
        rw [δ.leibniz, hE _ c.property, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz }
    exact ⟨ε, hv⟩


theorem mem_vel_adjoin_iff (s : Set F) (x : I → F) (v : I → F) :
    v ∈ Vel (IntermediateField.adjoin K s) x ↔
      ∃ δ : Derivation K F F, velocity K x δ = v ∧ ∀ a ∈ s, δ a = 0 := by
  rw [mem_vel_over_iff]
  constructor
  · rintro ⟨δ, hv, hd⟩
    exact ⟨δ, hv, fun a ha => hd a (IntermediateField.subset_adjoin K s ha)⟩
  · rintro ⟨δ, hv, hd⟩
    have he : Set.EqOn δ (0 : Derivation K F F) s := fun _ ha => hd _ ha
    exact ⟨δ, hv, fun _ ha => deriv_eqOn_adjoin K he ha⟩











end Base









section Anchors

variable {J : Type*}


abbrev otherField (z : J → I → F) (i : J) :=
  IntermediateField.adjoin K {a | ∃ j, j ≠ i ∧ a ∈ Set.range (z j)}

omit [CharZero F] in


theorem mem_vel_other_iff (z : J → I → F) (i : J) (v : I → F) :
    v ∈ Vel (otherField K z i) (z i) ↔ ∃ δ : Derivation K F F,
      velocity K (z i) δ = v ∧ ∀ j, j ≠ i → ∀ a, δ (z j a) = 0 := by
  rw [otherField, mem_vel_adjoin_iff]
  constructor
  · rintro ⟨δ, hv, hδ⟩
    exact ⟨δ, hv, fun j hj a => hδ _ ⟨j, hj, a, rfl⟩⟩
  · rintro ⟨δ, hv, hδ⟩
    refine ⟨δ, hv, ?_⟩
    rintro _ ⟨j, hj, a, rfl⟩
    exact hδ j hj a
















variable [Fintype J] [Finite I]












































end Anchors
end
end Erdos1083.Velocities13
