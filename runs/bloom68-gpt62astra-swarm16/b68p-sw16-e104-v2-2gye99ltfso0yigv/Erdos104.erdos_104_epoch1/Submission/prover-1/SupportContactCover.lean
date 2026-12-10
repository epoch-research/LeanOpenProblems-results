import Submission.SupportPairTransport
import Submission.SplitFoldJet
namespace Erdos104.SupportMonodromy
noncomputable section
open Polynomial IntermediateField SplitFoldJet UnaryCurve
open scoped IntermediateField
variable {k : Type*} [Field k]
def genericCenter (k : Type*) [Field k] : Center k (CenterField k) where
  U := coord k 0
  V := coord k 1
  independent := by
    let j := IsScalarTower.toAlgHom k (Plane k) (CenterField k)
    have hj : Function.Injective j := IsFractionRing.injective _ _
    have e : j ∘ (MvPolynomial.X : Fin 2 → Plane k) = ![coord k 0,coord k 1] := by
      funext i; fin_cases i <;> rfl
    rw [← e]; exact (MvPolynomial.algebraicIndependent_X _ _).map hj.injOn
  span := by
    let E := k⟮coord k 0,coord k 1⟯
    have vars (i : Fin 2) : coord k i ∈ E := by
      fin_cases i
      · exact mem_adjoin_pair_left k (coord k 0) (coord k 1)
      · exact mem_adjoin_pair_right k (coord k 0) (coord k 1)
    have polys (g : Plane k) : algebraMap (Plane k) (CenterField k) g ∈ E := by
      induction g using MvPolynomial.induction_on with
      | C t => exact E.algebraMap_mem t
      | add f g hf hg => simpa using E.add_mem hf hg
      | mul_X f i h => rw [map_mul]; exact E.mul_mem h (vars i)
    apply top_unique
    intro x _
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Plane k) x
    exact E.div_mem (polys _) (polys _)
def nest (k : Type*) [Field k] : Plane k ≃ₐ[k] k[X][X] :=
  ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv k 1)).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)))
@[simp] theorem nest_z : nest k (MvPolynomial.X 0) = C X := by
  simp only [nest,AlgEquiv.trans_apply,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,Equiv.swap_apply_left]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide, MvPolynomial.finSuccEquiv_X_succ]
  simp [Polynomial.coe_mapAlgEquiv,MvPolynomial.uniqueAlgEquiv_apply]
@[simp] theorem nest_w : nest k (MvPolynomial.X 1) = X := by
  simp [nest, MvPolynomial.renameEquiv_apply, MvPolynomial.finSuccEquiv_X_zero, Polynomial.coe_mapAlgEquiv]
theorem eval_nest {R : Type*} [CommRing R] [Algebra k R] (g : Plane k) (z w : R) :
    (nest k g).eval₂ (aeval z).toRingHom w = SplitFoldJet.val g z w := by
  induction g using MvPolynomial.induction_on with
  | C t =>
    rw [show nest k (MvPolynomial.C t) = C (C t) from (nest k).commutes t]
    simp [SplitFoldJet.val]
  | add f g hf hg => rw [map_add,eval₂_add,hf,hg]; exact (map_add _ _ _).symm
  | mul_X f i h =>
    rw [map_mul,eval₂_mul,h]; fin_cases i <;> simp [SplitFoldJet.val]
theorem ordinary_contact {L : Type*} [Field L] [Algebra k L] [Algebra (CenterField k) L]
    [IsScalarTower k (CenterField k) L] (g : Plane k) (hg : g ≠ 0)
    {x : L} (hx : x ∈ (ordinary g).rootSet L) : At (genericCenter k) (nest k g) x := by
  have he := aeval_eq_zero_of_mem_rootSet hx
  have hU : Transcendental k (coord k 0) := (genericCenter k).independent.transcendental 0
  have hedge := (contact_edges g (coord k 0) (coord k 1)).1
  have h0 : x ≠ 0 := by
    rintro rfl
    have hz : algebraMap (CenterField k) L ((ordinary g).eval 0) = 0 := by rwa [← coeff_zero_eq_eval_zero, coeff_zero_eq_aeval_zero']
    apply hU; refine ⟨_,face_ne hg 1 0 (by decide),?_⟩
    rw [← hedge]; exact (algebraMap (CenterField k) L).injective (hz.trans (map_zero _).symm)
  refine ⟨h0, ?_⟩
  change (nest k g).eval₂ _ _ = 0
  rw [eval_nest]
  rw [ordinary,contact_aeval _ _ _ (mul_inv_cancel₀ h0)] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h0)
end
end Erdos104.SupportMonodromy
