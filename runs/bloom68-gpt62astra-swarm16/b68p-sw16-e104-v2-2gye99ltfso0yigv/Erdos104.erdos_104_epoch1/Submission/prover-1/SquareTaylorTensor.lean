import Submission.SquareTaylor
import Submission.DiameterAffine

/-!
# Specialization of a generic tensor square

Over a characteristic-zero field, a regular element of a tensor product of two fields that is
square in its fraction field specializes to a square under *every* field-valued evaluation.
This also works if the proposed rational root is `p/q` with `q` in the evaluation kernel.
The proof uses one-variable Taylor lifts; it does not assume normality of the tensor ring.
-/

noncomputable section

namespace Erdos104.SquareTaylor

open scoped TensorProduct
open PowerSeries Algebra.TensorProduct

universe t

section Universal

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
variable {ι : Type*}

private theorem productMap_comp_apply {B C : Type*} [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] (f : B →ₐ[k] C) (e : E →ₐ[k] B) (l : L →ₐ[k] B) (z : E ⊗[k] L) :
    productMap (f.comp e) (f.comp l) z = f (productMap e l z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul => simp
  | add a b ha hb => simp [ha, hb]

/-- The linear relation vanishes at every evaluation (in the indicated universe) where `z`
would not be a square. -/
private def stablyZero (_model : Type t) (z : E ⊗[k] L) (e : ι → E) (s : Finset ι) (v : ι → L) :=
  ∀ (F : Type t) [Field F] [Algebra k F] (ε : E →ₐ[k] F) (σ : L →ₐ[k] F),
    ¬ IsSquare (productMap ε σ z) → ∑ i ∈ s, ε (e i) * σ (v i) = 0

/-- Further Taylor lifts preserve a witness of nonsquareness, so their first coefficients
give new stably vanishing relations. -/
private theorem stablyZero_deriv [CharZero k] {F₀ : Type t} {z : E ⊗[k] L} {e : ι → E}
    {s : Finset ι} {v : ι → L} (h : stablyZero F₀ z e s v) (D : Derivation k L L) :
    stablyZero F₀ z e s (fun i => D (v i)) := by
  intro F _ _ ε σ hbad
  let P := FractionRing F⟦X⟧
  let I := IsScalarTower.toAlgHom k F⟦X⟧ P
  let e' := (IsScalarTower.toAlgHom k F F⟦X⟧).comp ε
  let l' := taylorAlgHom σ D
  have hbad' : ¬ IsSquare (productMap (I.comp e') (I.comp l') z) := by
    rw [productMap_comp_apply]
    change ¬ IsSquare (algebraMap F⟦X⟧ P (tensorTaylor ε σ D z))
    intro hs
    apply hbad
    simpa only [constantCoeff_tensorTaylor] using (isSquare_of_isSquare_fraction hs).map constantCoeff
  have h' := h P (I.comp e') (I.comp l') hbad'
  have hseries : ∑ i ∈ s, C (ε (e i)) * taylorAlgHom σ D (v i) = 0 := by
    apply IsFractionRing.injective F⟦X⟧ P
    simp only [map_zero, map_sum, map_mul]
    exact h'
  simpa only [map_zero, map_sum, coeff_C_mul, coeff_one_taylorAlgHom] using congrArg (coeff 1) hseries

/-- On the algebraic part of the right role, evaluation is automatically injective:
the smaller tensor ring embeds in the tensor domain, and is algebraic over a field. -/
private theorem algebraicPart_eval_injective [IsDomain (E ⊗[k] L)] {F : Type*} [Field F] [Algebra k F]
    (ε : E →ₐ[k] F) (σ : L →ₐ[k] F) :
    Function.Injective (productMap ε (σ.comp (algebraicClosure k L).val)) := by
  let U := algebraicClosure k L
  let g := Algebra.TensorProduct.map (AlgHom.id k E) U.val
  have hg : Function.Injective g :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id : E →ₗ[k] E) U.val.toLinearMap
      Function.injective_id U.val.injective
  let : IsDomain (E ⊗[k] U) := hg.isDomain g.toRingHom
  have hfield := Algebra.TensorProduct.isField_of_isAlgebraic k E U (Or.inr inferInstance)
  let : Field (E ⊗[k] U) := hfield.toField
  let : NonAssocRing (E ⊗[k] U) := Ring.toNonAssocRing
  exact (productMap ε (σ.comp U.val)).toRingHom.injective

private theorem zero_of_algebraic_coeffs [IsDomain (E ⊗[k] L)] {F : Type*} [Field F] [Algebra k F]
    (ε : E →ₐ[k] F) (σ : L →ₐ[k] F) (b : Module.Basis ι k E) (s : Finset ι) (v : ι → L)
    (hv : ∀ i ∈ s, IsAlgebraic k (v i)) (hz : ∑ i ∈ s, ε (b i) * σ (v i) = 0) :
    ∀ j ∈ s, v j = 0 := by
  classical
  let U := algebraicClosure k L
  let w (i : ι) : U := if hi : i ∈ s then ⟨v i, mem_algebraicClosure_iff.2 (hv i hi)⟩ else 0
  have h : (∑ i ∈ s, b i ⊗ₜ[k] w i) = 0 := by
    apply algebraicPart_eval_injective ε σ
    simp only [map_zero, map_sum, productMap_apply_tmul, AlgHom.comp_apply]
    simpa +contextual [w, U] using hz
  intro j hj
  let ρ := TensorProduct.equivFinsuppOfBasisLeft (N := ↥U) b
  have hj' := congrArg (fun a => ρ a j) h
  simp only [map_zero, map_sum, Finsupp.zero_apply, Finsupp.finsetSum_apply, ρ,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self,
    Finsupp.single_apply, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', hj, if_true] at hj'
  simpa [w, hj] using congrArg Subtype.val hj'

private theorem exists_deriv_one [CharZero k] {a : L} (ha : Transcendental k a) :
    ∃ D : Derivation k L L, D a = 1 := by
  obtain ⟨D, hD⟩ := DiameterAffine.exists_derivation (t := fun _ : Unit => a)
    (algebraicIndependent_unique_type_iff.2 ha) (fun _ => 1)
  exact ⟨D, hD ()⟩

/-- Pivot on one nonzero coefficient (normalize it to 1). Differentiating removes the pivot.
Induction on the remaining support forces every normalized coefficient to be algebraic over
`k`, where ordinary linear independence is preserved. -/
private theorem zero_of_stablyZero [CharZero k] [IsDomain (E ⊗[k] L)] {F : Type t}
    [Field F] [Algebra k F] (ε : E →ₐ[k] F) (σ : L →ₐ[k] F) {z : E ⊗[k] L}
    (hbad : ¬ IsSquare (productMap ε σ z)) (b : Module.Basis ι k E) (s : Finset ι) :
    ∀ (v : ι → L), stablyZero F z b s v → ∀ j ∈ s, v j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro v h
    by_cases hvi : v i = 0
    · have h' : stablyZero F z b s v := by
        intro B _ _ f g hbad'
        simpa [Finset.sum_insert hi, hvi] using h B f g hbad'
      simpa only [Finset.forall_mem_insert, hvi, true_and] using ih v h'
    · exfalso
      let w (j : ι) := v j / v i
      have hwi : w i = 1 := div_self hvi
      have hw : stablyZero F z b (insert i s) w := by
        intro B _ _ f g hbad'
        simpa only [w, map_div₀, ← mul_div_assoc, ← Finset.sum_div, zero_div] using
          congrArg (· / g (v i)) (h B f g hbad')
      have halg : ∀ j ∈ insert i s, IsAlgebraic k (w j) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hwi]; exact isAlgebraic_one
        · by_contra htr
          obtain ⟨D, hD⟩ := exists_deriv_one htr
          have hD' : stablyZero F z b s (fun j => D (w j)) := by
            intro B _ _ f g hbad'
            simpa [Finset.sum_insert hi, hwi] using stablyZero_deriv hw D B f g hbad'
          exact one_ne_zero (hD.symm.trans (ih _ hD' j hj))
      have hzero := zero_of_algebraic_coeffs ε σ b _ w halg (hw F ε σ hbad) i (Finset.mem_insert_self ..)
      exact one_ne_zero (hwi.symm.trans hzero)

/-- **Generic tensor square specializes everywhere.** If an element `z` of the tensor ring
of two fields over a characteristic-zero field is square in its fraction field, it remains
square under any pair of field embeddings into a third field. The tensor evaluation can have
a kernel, and the given rational presentation of the root need not be evaluable.
-/
theorem isSquare_productMap_of_fraction [CharZero k] {Q : Type*} [Field Q]
    [Algebra (E ⊗[k] L) Q] [IsFractionRing (E ⊗[k] L) Q] {F : Type*} [Field F] [Algebra k F]
    (ε : E →ₐ[k] F) (σ : L →ₐ[k] F) {z : E ⊗[k] L} (hs : IsSquare (algebraMap (E ⊗[k] L) Q z)) :
    IsSquare (productMap ε σ z) := by
  classical
  have hinj := IsFractionRing.injective (E ⊗[k] L) Q
  let : IsDomain (E ⊗[k] L) := hinj.isDomain (algebraMap _ Q)
  obtain ⟨r, hr⟩ := hs.exists_sq
  obtain ⟨a, q, hq, rfl⟩ := IsFractionRing.div_surjective (E ⊗[k] L) r
  have hqQ := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := Q) hq
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hqQ)] at hr
  have he : z * q ^ 2 = a ^ 2 := hinj (by simpa only [map_mul, map_pow] using hr)
  let b := Module.Free.chooseBasis k E
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left b q
  have H : stablyZero F z b c.support c := by
    intro B _ _ f g hbad
    let φ := productMap f g
    have hφ : φ q = 0 := by
      by_contra hne
      apply hbad
      apply (isSquare_iff_exists_sq _).2
      refine ⟨φ a / φ q, ?_⟩
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hne)]
      exact (show φ z * φ q ^ 2 = φ a ^ 2 by simpa only [map_mul, map_pow] using congrArg φ he)
    rw [← hc] at hφ
    simpa only [φ, Finsupp.sum, map_sum, productMap_apply_tmul] using hφ
  by_contra hbad
  have H0 := zero_of_stablyZero ε σ hbad b c.support c H
  exact nonZeroDivisors.ne_zero hq (hc ▸ Finset.sum_eq_zero (fun i hi => by rw [H0 i hi]; simp))

end Universal

section Application

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [CharZero k]
variable {Q : Type*} [Field Q] [Algebra (E ⊗[k] L) Q] [IsFractionRing (E ⊗[k] L) Q]

/-- Normal target ring version; for instance the target can be `K⟦X⟧`. -/
theorem isSquare_productMap_to_normal {B : Type*} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra k B] (e : E →ₐ[k] B) (l : L →ₐ[k] B) {z : E ⊗[k] L}
    (hs : IsSquare (algebraMap (E ⊗[k] L) Q z)) : IsSquare (productMap e l z) := by
  let I := IsScalarTower.toAlgHom k B (FractionRing B)
  have h := isSquare_productMap_of_fraction (I.comp e) (I.comp l) hs
  rw [productMap_comp_apply] at h
  exact isSquare_of_isSquare_fraction (Q := FractionRing B) h

variable {K : Type*} [Field K] [Algebra k K] (ε : E →ₐ[k] K) (σ : L →ₐ[k] K)

/-- Unconditional transport of the generic square to the Taylor power series ring. -/
theorem isSquare_tensorTaylor_of_fraction (D : Derivation k L L) {z : E ⊗[k] L}
    (hs : IsSquare (algebraMap (E ⊗[k] L) Q z)) : IsSquare (tensorTaylor ε σ D z) :=
  isSquare_productMap_to_normal _ _ hs

variable {x y x' y' : E} {u v u' v' : L}

/-- The generic two-time square in any fraction model of the tensor ring induces the two-time
Taylor square in any fraction model of the power series ring (in particular Laurent series). -/
theorem isSquare_taylor_disc_product (F : Type*) [Field F] [Algebra K⟦X⟧ F] [IsFractionRing K⟦X⟧ F]
    (D : Derivation k L L) (hs : IsSquare (algebraMap (E ⊗[k] L) Q
      (disc (tensorD k x y u v) * disc (tensorD k x' y' u' v')))) :
    IsSquare (algebraMap K⟦X⟧ F (disc (taylorD σ D (ε x) (ε y) u v) *
      disc (taylorD σ D (ε x') (ε y') u' v'))) := by
  simpa only [map_mul, tensorTaylor_disc, tensorTaylor_tensorD] using
    (isSquare_tensorTaylor_of_fraction ε σ D hs).map (algebraMap K⟦X⟧ F)

/-- **Necessary equation on the specialized fiber.** The old right-hand coordinates need only
be algebraically independent. At either nondegenerate coordinate collision, or at every old
diameter, the fresh discriminant vanishes. No derivation, choice of fraction presentation,
disjointness over the fiber, or Noetherian condition is required from the caller. -/
theorem disc_eq_zero_of_tensor_square (hind : AlgebraicIndependent k ![u, v])
    (hbranch : (ε x = σ u ∧ ε y ≠ σ v) ∨ (ε y = σ v ∧ ε x ≠ σ u) ∨
      splitD (ε x) (ε y) (σ u) (σ v) = 4)
    (hs : IsSquare (algebraMap (E ⊗[k] L) Q
      (disc (tensorD k x y u v) * disc (tensorD k x' y' u' v')))) :
    disc (splitD (ε x') (ε y') (σ u') (σ v')) = 0 := by
  by_cases hy : ε y = σ v ∧ ε x ≠ σ u
  · obtain ⟨D, hD⟩ := DiameterAffine.exists_derivation hind ![0, 1]
    exact disc_eq_zero_of_y_direction (hD 0) (hD 1) (.inl hy)
      (isSquare_taylor_disc_product ε σ (LaurentSeries K) D hs)
  · obtain ⟨D, hD⟩ := DiameterAffine.exists_derivation hind ![1, 0]
    exact disc_eq_zero_of_x_direction (hD 0) (hD 1)
      (hbranch.elim Or.inl fun h => Or.inr (h.resolve_left hy))
      (isSquare_taylor_disc_product ε σ (LaurentSeries K) D hs)

/-- At a joint collision the first-order product test alone need not detect an odd zero.
First deform `v` while keeping `u` fixed; over the auxiliary fraction field only the `x`
collision remains. Then take the constant coefficient of the resulting fresh equation.
Thus the necessary condition actually holds on the whole old branch locus. -/
theorem disc_eq_zero_on_old_branch (hind : AlgebraicIndependent k ![u, v])
    (h0 : disc (splitD (ε x) (ε y) (σ u) (σ v)) = 0)
    (hs : IsSquare (algebraMap (E ⊗[k] L) Q
      (disc (tensorD k x y u v) * disc (tensorD k x' y' u' v')))) :
    disc (splitD (ε x') (ε y') (σ u') (σ v')) = 0 := by
  by_cases hboth : ε x = σ u ∧ ε y = σ v
  · obtain ⟨D, hD⟩ := DiameterAffine.exists_derivation hind ![0, 1]
    have hu : D u = 0 := hD 0
    have hv : D v = 1 := hD 1
    let F := FractionRing K⟦X⟧
    let I := IsScalarTower.toAlgHom k K⟦X⟧ F
    let e := I.comp ((IsScalarTower.toAlgHom k K K⟦X⟧).comp ε)
    let l := I.comp (taylorAlgHom σ D)
    have hx : e x = l u := congrArg I (show C (ε x) = taylorAlgHom σ D u by
      rw [taylorAlgHom_of_deriv_zero σ D hu, hboth.1])
    have hy : e y ≠ l v := by
      intro he
      have h := IsFractionRing.injective K⟦X⟧ F he
      change C (ε y) = taylorAlgHom σ D v at h
      simpa [hv] using congrArg (coeff 1) h
    have he := disc_eq_zero_of_tensor_square e l hind (.inl ⟨hx, hy⟩) hs
    have ht : disc (taylorD σ D (ε x') (ε y') u' v') = 0 := by
      apply IsFractionRing.injective K⟦X⟧ F
      change disc (splitD (algebraMap K⟦X⟧ F (C (ε x'))) (algebraMap K⟦X⟧ F (C (ε y')))
        (algebraMap K⟦X⟧ F (taylorAlgHom σ D u')) (algebraMap K⟦X⟧ F (taylorAlgHom σ D v'))) = 0 at he
      simpa only [disc, taylorD, splitD, map_zero, map_mul, map_sub, map_ofNat] using he
    simpa only [constantCoeff_disc, constantCoeff_taylorD, map_zero] using congrArg constantCoeff ht
  · apply disc_eq_zero_of_tensor_square ε σ hind _ hs
    rcases disc_splitD_eq_zero_iff.1 h0 with hx | hy | h4
    · exact Or.inl ⟨hx, fun hy => hboth ⟨hx, hy⟩⟩
    · exact Or.inr (.inl ⟨hy, fun hx => hboth ⟨hx, hy⟩⟩)
    · exact Or.inr (.inr h4)

end Application

end Erdos104.SquareTaylor
