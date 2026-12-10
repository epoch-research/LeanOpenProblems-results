import Submission.Proof.JetDeformDerivation
import Submission.Proof.NonstationaryDerivation
import Submission.Proof.SliceLineUnique
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Separate function fields in an arbitrary common overfield

To glue *specified* embeddings, it is not sufficient to take a map on a
polynomial ring. We prove injectivity on the entire tensor product, using a
shortest linear relation and extensions of coefficient derivations. -/
namespace Audit104.ChordDivisor
noncomputable section
open IntermediateField Module
open scoped TensorProduct

variable {k A B E : Type*} [Field k] [Field A] [Field B] [Field E]
  [Algebra k A] [Algebra k B] [Algebra k E]

/-- A separating one-variable parameter. No finiteness bound on the cover. -/
abbrev Parameter (k : Type*) [Field k] {L : Type*} [Field L] [Algebra k L] (x : L) : Prop :=
  IsTranscendenceBasis k (fun _ : Unit ↦ x)

theorem Parameter.trans {x : B} (h : Parameter k x) : Transcendental k x := h.1.transcendental ()

theorem Parameter.alg {x : B} (h : Parameter k x) : Algebra.IsAlgebraic k⟮x⟯ B := by
  have he : Set.range (fun _ : Unit ↦ x) = {x} := Set.range_const
  rw [← he]; exact h.isAlgebraic_field

theorem parameter_of_alg {x : B} (h : Transcendental k x) (ha : Algebra.IsAlgebraic k⟮x⟯ B) :
    Parameter k x := by
  apply (algebraicIndependent_unique_type_iff.mpr h).isTranscendenceBasis_iff_isAlgebraic.mpr
  rw [show Set.range (fun _ : Unit ↦ x) = {x} from Set.range_const]
  exact IntermediateField.isAlgebraic_adjoin_iff_top.mp ha

variable [IsAlgClosed k] [CharZero k] [Algebra A E] [IsScalarTower k A E]

private theorem independent_fin {t : B} (ht : Parameter k t) (j : B →ₐ[k] E)
    (hind : Transcendental A (j t)) {n : ℕ} (v : Fin n → B) (hv : LinearIndependent k v) :
    LinearIndependent A (j ∘ v) := by
  classical
  have := Algebra.charZero_of_charZero k A
  have := Algebra.charZero_of_charZero k B
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    obtain ⟨htail,h0⟩ := linearIndependent_finSucc.mp hv
    have hi := ih (Fin.tail v) htail
    refine linearIndependent_finSucc.mpr ⟨hi, fun hmem ↦ h0 ?_⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    have hc' : ∑ i, algebraMap A E (c i) * j (v i.succ) = j (v 0) := by
      simpa only [Algebra.smul_def, Fin.tail, Function.comp_apply] using hc
    have hconst (i : Fin n) : IsAlgebraic k (c i) := by
      by_contra hn
      obtain ⟨d,hd⟩ := Nonstationary.exists_derivation_one hn
      obtain ⟨D,hD,hDt⟩ := JetDeform.extend_killing d hind
      have hB := SliceLine.stationary_of_parameters _ ht j (AlgHom.id k E) D (fun _ ↦ hDt)
      have hz := congrArg D hc'
      simp only [map_sum, D.leibniz, smul_eq_mul, hD, hB, mul_zero, zero_add] at hz
      have hz' : ∑ l, (d (c l)) • (j ∘ Fin.tail v) l = 0 := by
        simpa only [Algebra.smul_def, Function.comp_apply, Fin.tail, mul_comm] using hz
      have he := Fintype.linearIndependent_iff.mp hi _ hz' i
      exact one_ne_zero (hd.symm.trans he)
    have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k A)
    have hc'' (i : Fin n) : ∃ r : k, algebraMap k A r = c i :=
      IntermediateField.mem_bot.mp (hbot ▸ mem_algebraicClosure_iff.mpr (hconst i))
    choose r hr using hc''
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨r, j.injective ?_⟩
    change j (∑ i, r i • v i.succ) = j (v 0)
    simpa only [← hr, ← IsScalarTower.algebraMap_apply, map_sum, map_smul,
      Algebra.smul_def, map_mul, j.commutes] using hc'

/-- The tensor of the two embedded fields maps injectively. Only the moving
parameter needs to be transcendental over the entire frozen field. -/
theorem tensor_injective {t : B} (ht : Parameter k t) (j : B →ₐ[k] E)
    (hind : Transcendental A (j t)) : Function.Injective
      (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k A E) j (fun _ _ ↦ .all ..)) := by
  classical
  let l := Algebra.TensorProduct.lift (Algebra.ofId A E) j (fun _ _ ↦ .all ..)
  let b := Module.Free.chooseBasis k B
  change Function.Injective l.toLinearMap
  apply LinearMap.injective_of_linearIndependent (b.baseChange A).span_eq
  have he : l ∘ (b.baseChange A) = j ∘ b := by ext i; simp [l]
  change LinearIndependent A (l ∘ (b.baseChange A)); rw [he]
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let e := (Fintype.equivFin s).symm
  apply (linearIndependent_equiv e).mp
  exact independent_fin ht j hind (b ∘ Subtype.val ∘ e) (b.linearIndependent.comp _
    (Subtype.val_injective.comp e.injective))

end
end Audit104.ChordDivisor
