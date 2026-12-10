import Submission.Proof.StratKaehler
import Mathlib.LinearAlgebra.Matrix.Rank

/-! .                                              

                                                                                     
                                                                                    
                                                                                 
                                                          
-/

namespace Erdos1083.Strat
open MvPolynomial Module
noncomputable section

section Velocity
variable {N ι K A : Type*} [Field K] [Field A] [Algebra K A]

/-- .                                                           -/
def velocity (K : Type*) [Field K] [Algebra K A] (p : N → A) :
    Derivation K A A →ₗ[A] (N → A) where
  toFun D i := D (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- .                                                                                  -/
theorem velocity_injective {p : N → A} (hp : IntermediateField.adjoin K (Set.range p) = ⊤) :
    Function.Injective (velocity K p) := by
  intro D E h
  apply Derivation.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin K (Set.range p) := hp.symm ▸ trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact congrFun h i
  | algebraMap r => rw [D.map_algebraMap, E.map_algebraMap]
  | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | inv _ _ h₁ => rw [D.leibniz_inv, E.leibniz_inv, h₁]
  | mul _ _ _ _ h₁ h₂ => rw [D.leibniz, E.leibniz, h₁, h₂]

/-- .                                                                                      -/
theorem derivation_aeval [Fintype N] (D : Derivation K A A) (p : N → A) (f : MvPolynomial N K) :
    D (aeval p f) = ∑ i, aeval p (pderiv i f) * D (p i) := by
  let P := MvPolynomial N K
  let : Algebra P A := (aeval p).toRingHom.toAlgebra
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq fun r => ((aeval p).commutes r).symm
  let δ := D.compAlgebraMap P
  let b := KaehlerDifferential.mvPolynomialBasis K N
  calc
    _ = δ.liftKaehlerDifferential (KaehlerDifferential.D K P f) :=
      (δ.liftKaehlerDifferential_comp_D f).symm
    _ = _ := by
      conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D K P f)]
      simp only [map_sum, map_smul, b, P, KaehlerDifferential.mvPolynomialBasis_repr_apply,
        KaehlerDifferential.mvPolynomialBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
      apply Finset.sum_congr rfl
      intro i _
      change aeval p (pderiv i f) * D (aeval p (X i : MvPolynomial N K)) = _
      rw [aeval_X]

/-- .                                                                              -/
def evalJacobian (p : N → A) (f : ι → MvPolynomial N K) : Matrix ι N A :=
  .of fun r i => aeval p (pderiv i (f r))

/-- .                                                                      -/
def equationTangent [Fintype N] (p : N → A) (f : ι → MvPolynomial N K) : Submodule A (N → A) :=
  (evalJacobian p f).mulVecLin.ker

/-- .                                                                              
                                                                                             -/
theorem finrank_tangent_add_eq_of_minor [Fintype N] [Fintype ι] [DecidableEq ι]
    {p : N → A} {f : ι → MvPolynomial N K} (col : ι → N)
    (hm : ((evalJacobian p f).submatrix id col).det ≠ 0) :
    finrank A (equationTangent p f) + Fintype.card ι = Fintype.card N := by
  have h := (evalJacobian p f).rank_submatrix_le id col
  rw [Matrix.rank_of_det_ne_zero hm] at h
  have hr := le_antisymm (evalJacobian p f).rank_le_card_height h
  rw [add_comm, ← hr, equationTangent, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi]

/-- .                                                         -/
theorem velocity_mem_tangent [Fintype N] {p : N → A} {f : ι → MvPolynomial N K}
    (hf : ∀ r, aeval p (f r) = 0) (D : Derivation K A A) :
    velocity K p D ∈ equationTangent p f := by
  apply _root_.funext
  intro r
  change ∑ i, aeval p (pderiv i (f r)) * D (p i) = 0
  rw [← derivation_aeval, hf, map_zero]

/-- .                                                                               
                            -/
theorem finrank_derivation_add_jacobian_rank_le [Fintype N] {p : N → A}
    {f : ι → MvPolynomial N K} (hp : IntermediateField.adjoin K (Set.range p) = ⊤)
    (hf : ∀ r, aeval p (f r) = 0) :
    finrank A (Derivation K A A) + (evalJacobian p f).rank ≤ Fintype.card N := by
  have hle : (velocity K p).range ≤ (evalJacobian p f).mulVecLin.ker := by
    rintro _ ⟨D, rfl⟩; exact velocity_mem_tangent hf D
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (velocity_injective hp)] at hdim
  have heq := (evalJacobian p f).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at heq
  unfold Matrix.rank
  omega
end Velocity

section PointField
variable {N ι K A : Type*} [Field K] [Field A] [Algebra K A]

/-- .                                                      -/
abbrev PointField (K : Type*) [Field K] [Algebra K A] (p : N → A) :=
  IntermediateField.adjoin K (Set.range p)

/-- .                                                         -/
def pointLift (K : Type*) [Field K] [Algebra K A] (p : N → A) (i : N) : PointField K p :=
  ⟨p i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

@[simp] theorem pointLift_val (p : N → A) (i : N) : (pointLift K p i : A) = p i := rfl

/-- .                                                                                    -/
theorem adjoin_pointLift_eq_top (p : N → A) :
    IntermediateField.adjoin K (Set.range (pointLift K p)) = ⊤ := by
  apply IntermediateField.map_injective (PointField K p).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  rfl

/-- .                                                               -/
theorem coe_aeval_pointLift (p : N → A) (g : MvPolynomial N K) :
    ((aeval (pointLift K p) g : PointField K p) : A) = aeval p g :=
  AlgHom.congr_fun (comp_aeval (pointLift K p) (PointField K p).val) g

variable [Fintype N] [CharZero A]

/-- .                                                                            
                                                                                        -/
theorem trdeg_add_minor_le {p : N → A} {f : ι → MvPolynomial N K}
    (hf : ∀ r, aeval p (f r) = 0) {S : Type*} [Fintype S] [DecidableEq S]
    (row : S → ι) (col : S → N) (hm : ((evalJacobian p f).submatrix row col).det ≠ 0) :
    Algebra.trdeg K (PointField K p) + (Fintype.card S : Cardinal) ≤ (Fintype.card N : Cardinal) := by
  let F := PointField K p
  let q := pointLift K p
  have : Algebra.EssFiniteType K F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range p))
  have hq (r) : aeval q (f r) = 0 := Subtype.ext ((coe_aeval_pointLift p (f r)).trans (hf r))
  have hdim := finrank_derivation_add_jacobian_rank_le (adjoin_pointLift_eq_top p) hq
  let M := (evalJacobian q f).submatrix row col
  have hmap : F.val.mapMatrix M = (evalJacobian p f).submatrix row col := by
    ext i j; exact coe_aeval_pointLift p _
  have hm' : M.det ≠ 0 := by
    intro h
    apply hm
    rw [← hmap, ← AlgHom.map_det, h, map_zero]
  have hminor := (evalJacobian q f).rank_submatrix_le row col
  change M.rank ≤ _ at hminor
  rw [Matrix.rank_of_det_ne_zero hm'] at hminor
  have hb : finrank F (Derivation K F F) + Fintype.card S ≤ Fintype.card N :=
    (Nat.add_le_add_left hminor _).trans hdim
  rw [← finrank_derivation_eq_trdeg K F, ← Nat.cast_add]
  exact_mod_cast hb

/-- .                                                                           
                                                             -/
theorem trdeg_le_card_sub_minor {p : N → A} {f : ι → MvPolynomial N K}
    (hf : ∀ r, aeval p (f r) = 0) {S : Type*} [Fintype S] [DecidableEq S]
    (row : S → ι) (col : S → N) (hm : ((evalJacobian p f).submatrix row col).det ≠ 0) :
    Algebra.trdeg K (PointField K p) ≤ ((Fintype.card N - Fintype.card S : ℕ) : Cardinal) := by
  have : Algebra.EssFiniteType K (PointField K p) := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range p))
  have H := trdeg_add_minor_le hf row col hm
  rw [← finrank_derivation_eq_trdeg K (PointField K p)] at H ⊢
  norm_cast at H ⊢
  omega

/-- .                                                                                    
                                                                   -/
theorem independent_card_add_minor_le {p : N → A} {f : ι → MvPolynomial N K}
    (hf : ∀ r, aeval p (f r) = 0) {S : Type*} [Fintype S] [DecidableEq S]
    (row : S → ι) (col : S → N) (hm : ((evalJacobian p f).submatrix row col).det ≠ 0)
    {J : Type*} [Fintype J] (coord : J → N) (hj : AlgebraicIndependent K (p ∘ coord)) :
    Fintype.card J + Fintype.card S ≤ Fintype.card N := by
  have hq : AlgebraicIndependent K (pointLift K p ∘ coord) := .of_comp (PointField K p).val hj
  have H := trdeg_add_minor_le hf row col hm
  have hle := hq.lift_cardinalMk_le_trdeg
  have hle' : (Fintype.card J : Cardinal) ≤ Algebra.trdeg K (PointField K p) := by
    apply Cardinal.lift_le.mp
    simpa only [Cardinal.mk_fintype, Cardinal.lift_natCast] using hle
  exact_mod_cast (add_le_add hle' le_rfl).trans H

end PointField
end
end Erdos1083.Strat
