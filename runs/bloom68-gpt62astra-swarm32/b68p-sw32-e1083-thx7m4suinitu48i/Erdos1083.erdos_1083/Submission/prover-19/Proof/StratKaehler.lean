import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! .                                                                      

                                                                                      
                                                                                         
                                                                                           
-/

namespace Erdos1083.Strat
open MvPolynomial KaehlerDifferential Module
noncomputable section

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero A]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- .                                                                        -/
theorem exists_basis_differentials {ι : Type*} {x : ι → A} (hx : IsTranscendenceBasis K x) :
    ∃ b : Basis ι A Ω[A⁄K], ∀ i, b i = D K A (x i) := by
  let P := MvPolynomial ι K
  let F := IntermediateField.adjoin K (Set.range x)
  let S := Algebra.adjoin K (Set.range x)
  let : Algebra P F := ((algebraMap S F).comp hx.1.aevalEquiv.toRingHom).toAlgebra
  let : Algebra P A := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq fun r => ((aeval x).commutes r).symm
  have : IsScalarTower P F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsFractionRing P F := IsFractionRing.of_ringEquiv_left hx.1.aevalEquiv.toRingEquiv
    (fun _ => rfl)
  have : Algebra.IsAlgebraic F A := hx.isAlgebraic_field
  have : Algebra.FormallyEtale F A := Algebra.FormallyEtale.of_isSeparable F A
  have : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P A := Algebra.FormallyEtale.comp P F A
  let bc := isBaseChange_of_formallyEtale K P A
  refine ⟨bc.basis (mvPolynomialBasis K ι), fun i => ?_⟩
  rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D]
  exact congrArg (D K A) (aeval_X x i)

/-- .                                                                                  
                                                               -/
theorem linearIndependent_differentials {ι : Type*} {x : ι → A} (hx : AlgebraicIndependent K x) :
    LinearIndependent A (fun i => D K A (x i)) := by
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset (s := Set.range x) hx.coe_range
  obtain ⟨b, hb⟩ := exists_basis_differentials hs
  let g (i : ι) : s := ⟨x i, hxs ⟨i, rfl⟩⟩
  have hg : Function.Injective g := fun _ _ h => hx.injective (congrArg Subtype.val h)
  simpa only [Function.comp_def, hb, g] using b.linearIndependent.comp g hg

variable (K A) in
/-- .                                                                                             -/
theorem rank_kaehler_eq_trdeg : Module.rank A Ω[A⁄K] = Algebra.trdeg K A := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K A
  obtain ⟨b, _⟩ := exists_basis_differentials hs
  exact b.mk_eq_rank''.symm.trans hs.cardinalMk_eq_trdeg

variable (K A) in
/-- .                                                                                    -/
theorem finite_kaehler_of_finTrdeg [FinTrdeg K A] : Module.Finite A Ω[A⁄K] :=
  Module.rank_lt_aleph0_iff.mp ((rank_kaehler_eq_trdeg K A).trans_lt (trdeg_lt_aleph0 K A))

variable (K A) in
/-- .                                                                                          -/
theorem finite_derivation_of_finTrdeg [FinTrdeg K A] : Module.Finite A (Derivation K A A) := by
  have := finite_kaehler_of_finTrdeg K A
  exact Module.Finite.equiv (linearMapEquivDerivation K A (M := A))

variable (K A) in
/-- .                                                                                        -/
theorem finrank_derivation_eq_trdeg [FinTrdeg K A] :
    (finrank A (Derivation K A A) : Cardinal) = Algebra.trdeg K A := by
  have := finite_kaehler_of_finTrdeg K A
  rw [← (linearMapEquivDerivation K A (M := A)).finrank_eq, Subspace.dual_finrank_eq,
    Module.finrank_eq_rank, rank_kaehler_eq_trdeg]

end
end Erdos1083.Strat
