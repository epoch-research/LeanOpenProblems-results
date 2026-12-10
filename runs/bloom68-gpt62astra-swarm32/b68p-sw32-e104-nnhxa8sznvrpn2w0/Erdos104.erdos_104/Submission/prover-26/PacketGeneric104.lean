import Submission.PacketClass104
import Submission.TupleAmalgam104

/-!
# Generic coordinates in a separated tensor product

A free tuple on the right stays free over the whole left field in the
tensor ring. A split lens discriminant with a free column and a moving
row admits a simple diagonal specialization, hence is not a square.
-/

namespace Erdos104.PacketGeneric

noncomputable section
open Function Algebra TensorProduct
open scoped TensorProduct

variable {k F G : Type*} [Field k] [Field F] [Field G] [Algebra k F] [Algebra k G]

theorem independent_right_tensor {ι : Type*} {v : ι → G} (hv : AlgebraicIndependent k v) :
    AlgebraicIndependent F (fun i => (1 ⊗ₜ[k] v i : F ⊗[k] G)) := by
  let E := MvPolynomial.algebraTensorAlgEquiv (σ:=ι) k F
  let A := MvPolynomial.aeval (R:=k) v
  let T := Algebra.TensorProduct.lTensor (S:=F) F A
  have he : T.comp E.symm.toAlgHom = MvPolynomial.aeval (fun i => (1 ⊗ₜ[k] v i : F ⊗[k] G)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [T,A,E]
  have hT : Injective T := by
    exact Module.Flat.lTensor_preserves_injective_linearMap (M:=F) A.toLinearMap hv
  unfold AlgebraicIndependent
  rw [←he]
  exact hT.comp E.symm.injective

universe u
variable {k F G K : Type u} [Field k] [Field F] [Field G] [Field K]
    [Algebra k F] [Algebra k G] [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]

theorem not_square [CharZero k] [IsAlgClosed k] [FinTrdeg k F] (x : F × F) (y : G × G)
    (hx : Transcendental k x.1) (hy : AlgebraicIndependent k ![y.1,y.2]) :
    ¬IsSquare (algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x y)) := by
  let H := RatFunc F
  let τ : F →ₐ[k] H := IsScalarTower.toAlgHom k F H
  let t : H := RatFunc.X
  have h₁ : AlgebraicIndependent k (fun _ : Fin 1 => x.1) := algebraicIndependent_unique_type_iff.mpr hx
  have h₂ : AlgebraicIndependent F (fun _ : Fin 1 => t) :=
    algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X
  have hind := h₁.sumElim_comp h₂
  let e : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inr 0,Sum.inl 0]
  have einj : Injective e := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [e]
  have hXY : AlgebraicIndependent k ![τ x.1,t] := by
    convert! hind.comp e einj using 1; ext i; fin_cases i <;> rfl
  obtain ⟨W,_,_,γ,ψ,hp⟩ := TupleAmalgam.exists_identify hXY hy
  have h0 : (γ.comp τ) x.1 = ψ y.1 := hp 0
  have ht : γ t = ψ y.2 := hp 1
  intro hs
  have ht' := MixedTaylor.second_eq_of_mixed_square (γ.comp τ) ψ x y hs
    (by rintro ⟨a,ha⟩; exact hx (ha ▸ isAlgebraic_algebraMap a)) h0
  have htF : algebraMap F H x.2 = t := γ.injective (ht'.trans ht.symm)
  apply h₂.transcendental 0
  change IsAlgebraic F t
  rw [←htF]
  exact isAlgebraic_algebraMap _

end
end Erdos104.PacketGeneric
