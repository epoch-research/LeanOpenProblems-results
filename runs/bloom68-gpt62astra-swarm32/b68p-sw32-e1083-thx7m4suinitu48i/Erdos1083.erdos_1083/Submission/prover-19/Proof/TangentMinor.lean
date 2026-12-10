import FormalConjecturesUtil

/-!
.                                                       

                                                                                           
                                                                                       
                                                               

                                                                                    
                                                                                   
                                                                                 
             
-/

namespace TangentMinor

open Matrix MvPolynomial
open scoped BigOperators Matrix

noncomputable section

/-- .                                                                              -/
abbrev Poly (I J R : Type*) [CommRing R] := MvPolynomial (I ⊕ J) R

section Tangent

variable {I J R : Type*} [CommRing R] (f : J → Poly I J R)

/-- .                                                                           -/
def depJacobian : Matrix J J (Poly I J R) :=
  of fun a j => pderiv (Sum.inr j) (f a)

/-- .                                                             -/
def freeColumn (i : I) : J → Poly I J R := fun a => pderiv (Sum.inl i) (f a)

variable [Fintype J] [DecidableEq J]

/-- .                                                                               -/
def correction (i : I) : J → Poly I J R := (depJacobian f).adjugate *ᵥ freeColumn f i

/-- .                                                                                                            -/
def tangentField (i : I) : Derivation R (Poly I J R) (Poly I J R) :=
  (depJacobian f).det • pderiv (Sum.inl i) - ∑ j, correction f i j • pderiv (Sum.inr j)

/-- .                                                 -/
theorem tangentField_apply (i : I) (ψ : Poly I J R) :
    tangentField f i ψ = (depJacobian f).det * pderiv (Sum.inl i) ψ -
      ∑ j, correction f i j * pderiv (Sum.inr j) ψ := by
  rw [tangentField, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  congr 1
  change Derivation.coeFnAddMonoidHom (∑ j, correction f i j • pderiv (Sum.inr j)) ψ = _
  rw [map_sum, Finset.sum_apply]
  rfl

/-- .                                                                                      -/
@[simp] theorem tangentField_equation (i : I) (a : J) : tangentField f i (f a) = 0 := by
  rw [tangentField_apply, sub_eq_zero]
  change (depJacobian f).det * freeColumn f i a = correction f i ⬝ᵥ depJacobian f a
  rw [dotProduct_comm]
  change _ = (depJacobian f *ᵥ ((depJacobian f).adjugate *ᵥ freeColumn f i)) a
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  rfl

end Tangent

section Bordered

variable {J S : Type*} [Fintype J] [DecidableEq J] [CommRing S]

/-- .                                                                                
                                                                                            -/
theorem det_bordered (A : Matrix J J S) (b c : J → S) (d : S) :
    (fromBlocks A (replicateCol Unit b) (replicateRow Unit c) (of fun _ _ => d)).det =
      A.det * d - c ⬝ᵥ (A.adjugate *ᵥ b) := by
  let M := fromBlocks A (replicateCol Unit b) (replicateRow Unit c) (of fun _ _ => d)
  change M.det = _
  have corner : M.adjugate (.inr ()) (.inr ()) = A.det := by
    rw [adjugate_apply]
    have h : M.updateRow (.inr ()) (Pi.single (.inr ()) 1) =
        fromBlocks A (replicateCol Unit b) 0 (1 : Matrix Unit Unit S) := by
      ext (a | ⟨⟩) (j | ⟨⟩) <;> simp [M, updateRow_apply]
    rw [h, det_fromBlocks_zero₂₁, det_one, mul_one]
  have cofactor (k : J) : M.adjugate (.inl k) (.inr ()) = -(A.adjugate *ᵥ b) k := by
    rw [adjugate_apply, ← cramer_eq_adjugate_mulVec, cramer_apply]
    --                                                                                            
    let N := fromBlocks (A.updateCol k b) (replicateCol Unit (fun a => A a k)) 0
      (1 : Matrix Unit Unit S)
    have h : M.updateRow (.inr ()) (Pi.single (.inl k) 1) =
        N.submatrix id (Equiv.swap (.inl k) (.inr ())) := by
      ext a j
      rcases j with j | ⟨⟩
      · by_cases hj : j = k <;> rcases a with a | ⟨⟩ <;>
          simp [M, N, submatrix_apply, updateRow_apply, Equiv.swap_apply_def, hj]
      · rcases a with a | ⟨⟩ <;> simp [M, N, submatrix_apply, updateRow_apply]
    rw [h, det_permute']
    simp [N, Equiv.Perm.sign_swap (Sum.inl_ne_inr : (Sum.inl k : J ⊕ Unit) ≠ .inr ())]
  rw [det_eq_sum_mul_adjugate_row M (.inr ()), Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, cofactor, corner]
  change (∑ j, c j * (-(A.adjugate *ᵥ b) j)) + d * A.det = _
  simp only [mul_neg, Finset.sum_neg_distrib, dotProduct]
  ring

end Bordered

section Extension

variable {I J R : Type*} [CommRing R]

/-- .                                                                           -/
def augmentedJacobian (f : J → Poly I J R) (ψ : Poly I J R) :
    Matrix (J ⊕ Unit) (I ⊕ J) (Poly I J R) :=
  of fun a x => pderiv x (Sum.elim f (fun _ => ψ) a)

/-- .                                                                              -/
def enlargedCoords (i : I) : (J ⊕ Unit) ↪ (I ⊕ J) where
  toFun := Sum.elim Sum.inr (fun _ => Sum.inl i)
  inj' := by rintro (j | ⟨⟩) (k | ⟨⟩) h <;> simp_all

/-- .                                                                               -/
def enlargedJacobian (f : J → Poly I J R) (i : I) (ψ : Poly I J R) :
    Matrix (J ⊕ Unit) (J ⊕ Unit) (Poly I J R) :=
  (augmentedJacobian f ψ).submatrix id (enlargedCoords i)

variable (f : J → Poly I J R) (i : I) (ψ : Poly I J R)

theorem enlargedJacobian_eq_fromBlocks : enlargedJacobian f i ψ =
    fromBlocks (depJacobian f) (replicateCol Unit (freeColumn f i))
      (replicateRow Unit (fun j => pderiv (Sum.inr j) ψ)) (of fun _ _ => pderiv (Sum.inl i) ψ) := by
  ext (a | _) (j | _) <;> rfl

variable [Fintype J] [DecidableEq J]

/-- .                                                                                 
                                         -/
theorem tangentField_eq_det : tangentField f i ψ = (enlargedJacobian f i ψ).det := by
  simp only [tangentField_apply, enlargedJacobian_eq_fromBlocks, det_bordered]
  exact congrArg ((depJacobian f).det * pderiv (Sum.inl i) ψ - ·)
    (dotProduct_comm (correction f i) (fun j => pderiv (Sum.inr j) ψ))

/-- .                                                                                    -/
theorem eval_tangentField_eq_det (p : I ⊕ J → R) :
    eval p (tangentField f i ψ) = ((enlargedJacobian f i ψ).map (eval p)).det := by
  rw [tangentField_eq_det]
  exact (eval p).map_det _

end Extension

/-- .                                                                             
                                                                                      -/
theorem regular_extension {I J K : Type*} [Field K] [Fintype J] [DecidableEq J]
    (f : J → Poly I J K) (i : I) (ψ : Poly I J K) (p : I ⊕ J → K)
    (h : eval p (tangentField f i ψ) ≠ 0) :
    IsUnit ((enlargedJacobian f i ψ).map (eval p)) ∧
      LinearIndependent K (fun a => ((augmentedJacobian f ψ).map (eval p)) a) := by
  have hd : ((enlargedJacobian f i ψ).map (eval p)).det ≠ 0 := by
    rwa [← eval_tangentField_eq_det]
  refine ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd), ?_⟩
  apply LinearIndependent.of_comp (LinearMap.funLeft K K (enlargedCoords (J := J) i))
  exact Matrix.linearIndependent_rows_of_det_ne_zero hd

end
end TangentMinor

#print axioms TangentMinor.tangentField_apply
#print axioms TangentMinor.tangentField_equation
#print axioms TangentMinor.det_bordered
#print axioms TangentMinor.tangentField_eq_det
#print axioms TangentMinor.eval_tangentField_eq_det
#print axioms TangentMinor.regular_extension
