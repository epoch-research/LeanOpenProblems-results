import Submission.CylinderAffine
import Submission.ProjectedCharge
import Submission.KummerGeometry

/-!
# The visible cylinder for a Kummer power map

The power map may have different positive weights on the hidden variables. If
all visible weights are one, the lift fixes the visible subalgebra pointwise.
Thus the pullback of an extended visible prime has just one component: the
same extended prime. In particular there is no hidden-degree factor in the
root charge.
-/

namespace Erdos1083.ProjectedCharge

open MvPolynomial KummerPieces WeightedDescent
open Erdos1083.Cylinder (cylinder mem_minimalPrimes_iff prime_cylinder map_fixed affine_dim degree_le)

variable {K V H : Type*} [Field K] [Fintype V] [Fintype H]
variable (w : V ⊕ H → ℕ) (hw : ∀ i, 0 < w i) (hvis : ∀ v : V, w (.inl v) = 1)

include hvis in
private theorem lift_inl_X (v : V) : lift (K := K) w (X (.inl v)) = X (.inl v) := by
  classical
  have he : raiseExp w (Finsupp.single (.inl v) 1) = Finsupp.single (.inl v) 1 := by
    ext i
    by_cases hi : Sum.inl v = i
    · subst i; simp [hvis]
    · simp [hi]
  simp only [X, lift_monomial, he]

include hvis in
/-- The lift fixes every visible polynomial, not just its total degree. -/
theorem kummerLift_rename_inl (f : MvPolynomial V K) :
    lift w (rename Sum.inl f) = rename Sum.inl f := by
  have he : (lift (K := K) w).comp (rename Sum.inl) = rename (Sum.inl : V → V ⊕ H) := by
    apply MvPolynomial.algHom_ext
    intro v
    simpa only [AlgHom.comp_apply, rename_X] using lift_inl_X (K := K) w hvis v
  exact DFunLike.congr_fun he f

variable (hppVis : ∀ P : Ideal (MvPolynomial V K), P.IsPrime → ∃ e, Affine.HasDegree P e)
variable (hppAug : ∀ P : Ideal (MvPolynomial (V ⊕ H) K), P.IsPrime → ∃ e, Affine.HasDegree P e)

/-- The canonical projected-charge cylinder for any positive power map which
fixes its visible coordinates. The two `HasDegree` inputs are ordinary
(unweighted) affine degree witnesses. -/
noncomputable def kummerCylinder :
    Cylinder (lift (K := K) w) (KummerGeometry w hw hppAug) (rename (Sum.inl : V → V ⊕ H)) where
  dim := Affine.dim K
  deg := Affine.degree
  hidden := Fintype.card H
  light f := by
    rw [kummerLift_rename_inl w hvis f]
    exact totalDegree_rename_le _ f
  minpr I R := (mem_minimalPrimes_iff I R).trans (exists_congr fun _ => and_congr_right' eq_comm)
  free_dim P _ := affine_dim P
  free_deg := by
    classical
    intro P hP
    change Affine.liftWeight (lift w).toRingHom Affine.degree (cylinder H P) ≤ Affine.degree P
    rw [Affine.liftWeight, map_fixed P _ (lift_inl_X w hvis)]
    have : (cylinder H P).IsPrime := prime_cylinder P
    have hs : Affine.components (cylinder H P) = {cylinder H P} := by
      ext Q
      simp only [Affine.mem_components, Ideal.minimalPrimes_eq_subsingleton_self,
        Set.mem_singleton_iff, Finset.mem_singleton]
    rw [hs, Finset.sum_singleton]
    exact degree_le P ⟨_, (Affine.hasDegree_degree (hppVis P hP)).upper⟩
  dim_le P _ := (affineDim_le_card P).trans_eq Nat.card_eq_fintype_card.symm

@[simp] theorem kummerCylinder_dim : (kummerCylinder w hw hvis hppVis hppAug).dim = Affine.dim K := rfl

@[simp] theorem kummerCylinder_deg : (kummerCylinder w hw hvis hppVis hppAug).deg = Affine.degree := rfl

@[simp] theorem kummerCylinder_hidden : (kummerCylinder w hw hvis hppVis hppAug).hidden = Fintype.card H := rfl

/-- The uniform hidden-weight specialization: visible weight one, hidden weight `D`. -/
noncomputable abbrev kummerCylinderD (D : ℕ) (hD : 0 < D)
    (hppVis : ∀ P : Ideal (MvPolynomial V K), P.IsPrime → ∃ e, Affine.HasDegree P e)
    (hppAug : ∀ P : Ideal (MvPolynomial (V ⊕ H) K), P.IsPrime → ∃ e, Affine.HasDegree P e) :=
  kummerCylinder (Sum.elim (fun _ : V => 1) (fun _ : H => D))
    (by rintro (v | h); exact Nat.zero_lt_one; exact hD) (fun _ => rfl) hppVis hppAug

end Erdos1083.ProjectedCharge
