import Submission.CoordinateDerivations

/-! # Algebraic independence and differential rank -/

namespace Erdos1083.DifferentialRank

open Module Set
open Erdos1083.CoordinateDerivations

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]

theorem linearIndependent_D_of_algebraicIndependent {y : ι → F} (hy : AlgebraicIndependent k y) :
    LinearIndependent F (fun i => KaehlerDifferential.D k F (y i)) := by
  obtain ⟨t, hsub, hb⟩ := exists_isTranscendenceBasis_superset (s := range y) hy.to_subtype_range
  let f : ι → t := fun i => ⟨y i, hsub (mem_range_self i)⟩
  have hfi : Function.Injective f := fun i j he => hy.injective (congrArg Subtype.val he)
  simpa only [Function.comp_def, basis_apply] using (basis hb).linearIndependent.comp f hfi

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem algebraicIndependent_of_linearIndependentD_finite [Finite ι] {y : ι → F}
    (hdy : LinearIndependent F (fun i => KaehlerDifferential.D k F (y i))) :
    AlgebraicIndependent k y := by
  classical
  let _ := Fintype.ofFinite ι
  let E := IntermediateField.adjoin k (range y)
  let v : ι → E := fun i => ⟨y i, IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  have topE : IntermediateField.adjoin k (range v) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have algE : Algebra.IsAlgebraic (IntermediateField.adjoin k (range v)) E := by
    rw [topE]
    infer_instance
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range v)) E := IntermediateField.isAlgebraic_adjoin_iff_top.mp algE
  obtain ⟨s, hsv, hsb⟩ := exists_isTranscendenceBasis_subset (R := k) (range v)
  have : Finite s := (Set.finite_range v).subset hsv
  let _ := Fintype.ofFinite s
  have hli : LinearIndependent E (fun i => KaehlerDifferential.D k E (v i)) := by
    apply LinearIndependent.of_comp (KaehlerDifferential.map k k E F)
    simp only [Function.comp_def, KaehlerDifferential.map_D]
    apply LinearIndependent.restrict_scalars' E (K := F)
    exact hdy
  have : FiniteDimensional E Ω[E⁄k] := Module.Finite.of_basis (basis hsb)
  have hle : Fintype.card ι ≤ Fintype.card s := by
    rw [← Module.finrank_eq_card_basis (basis hsb)]
    exact hli.fintype_card_le_finrank
  choose f hf using fun i : s => hsv i.property
  have hf_inj : Function.Injective f := fun i j hij => Subtype.ext <| (hf i).symm.trans (hij ▸ hf j)
  have hf_surj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, (Fintype.card_le_of_injective f hf_inj).antisymm hle⟩).2
  let g := Function.surjInv hf_surj
  have hr := Function.rightInverse_surjInv hf_surj
  have hai := (hsb.1.comp g hr.injective).map' E.val.injective
  have hfun : E.val ∘ Subtype.val ∘ g = y := by
    funext i
    change ((g i : s) : F) = y i
    have hie : f (g i) = i := hr i
    have hi' : v i = ((g i : s) : E) := (congrArg v hie.symm).trans (hf (g i))
    exact congrArg Subtype.val hi'.symm
  simpa only [hfun] using hai

theorem algebraicIndependent_iff_linearIndependent_D (y : ι → F) :
    AlgebraicIndependent k y ↔ LinearIndependent F (fun i => KaehlerDifferential.D k F (y i)) := by
  refine ⟨linearIndependent_D_of_algebraicIndependent, fun h => ?_⟩
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Finite t := ht
  exact algebraicIndependent_of_linearIndependentD_finite (h.comp _ Subtype.val_injective)

/-- Jacobian with output coordinates as rows and basis derivatives as columns. -/
noncomputable def jac {τ : Type*} {x : ι → F} (h : IsTranscendenceBasis k x) (y : τ → F) :
    Matrix τ ι F := fun j i => coordDer h i (y j)

/-- Any family of projected coordinates is algebraically independent iff its
rows of first derivatives are linearly independent. -/
theorem algebraicIndependent_iff_rows [Finite ι] {τ : Type*} {x : ι → F}
    (h : IsTranscendenceBasis k x) (y : τ → F) :
    AlgebraicIndependent k y ↔ LinearIndependent F (jac h y).row := by
  rw [algebraicIndependent_iff_linearIndependent_D]
  have he := (basis h).equivFun.toLinearMap.linearIndependent_iff
    (v := fun j => KaehlerDifferential.D k F (y j)) (basis h).equivFun.ker
  have hfun : (jac h y).row = (fun j k => (basis h).repr (KaehlerDifferential.D _ F (y j)) k) := by
    funext j i
    rfl
  rw [hfun]
  simpa only [Function.comp_def, LinearEquiv.coe_coe, Basis.equivFun_apply] using he.symm

/-- Full Jacobian rank criterion for arbitrary numbers of source and target
coordinates in a characteristic zero function field. -/
theorem algebraicIndependent_iff_rank [Fintype ι] {τ : Type*} [Fintype τ] {x : ι → F}
    (h : IsTranscendenceBasis k x) (y : τ → F) :
    AlgebraicIndependent k y ↔ (jac h y).rank = Fintype.card τ := by
  rw [algebraicIndependent_iff_rows h, linearIndependent_iff_card_eq_finrank_span,
    Matrix.rank_eq_finrank_span_row]
  exact eq_comm

/-- A square Jacobian with full rank gives a new transcendence basis of the
same function field. -/
theorem isTranscendenceBasis_iff_rank [Fintype ι] {x : ι → F}
    (h : IsTranscendenceBasis k x) (y : ι → F) :
    IsTranscendenceBasis k y ↔ (jac h y).rank = Fintype.card ι := by
  rw [← algebraicIndependent_iff_rank h]
  exact ⟨(·.1), fun hy => hy.isTranscendenceBasis_of_lift_trdeg_le_of_finite h.lift_cardinalMk_eq_trdeg.ge⟩

end Erdos1083.DifferentialRank
