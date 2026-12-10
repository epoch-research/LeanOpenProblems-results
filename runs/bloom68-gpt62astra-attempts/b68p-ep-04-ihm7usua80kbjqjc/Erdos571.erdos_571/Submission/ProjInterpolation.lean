import Submission.PolySpec

/-! # A nonsingular evaluation minor

The bounded monomials span all functions on any indexed family of distinct points:
to separate one point, take a product of affine linear forms, one per other point.
Extracting a basis from the spanning columns gives a square pivot matrix.
-/

namespace E571.Poly.ProjectionProof

open Fintype Finset MvPolynomial

variable {X Z L : Type} [Fintype X] [Fintype Z]

/-- The evaluation matrix restricted to the columns of a chart. -/
def pivotMatrix {R : Type} [CommSemiring R] (e : Z ↪ Mon X Z) (x : Z → X → R) :
    Matrix Z Z R := Matrix.of fun z w => value (e w) (x z)

variable [Field L]

private theorem eval_mem_span (x : Z → X → L) (p : MvPolynomial X L)
    (hp : ∀ i, p.degreeOf i ≤ card Z) :
    (fun z => eval (x z) p) ∈ Submodule.span L (Set.range fun m : Mon X Z =>
      fun z => value m (x z)) := by
  classical
  let mon (d : p.support) : Mon X Z := fun i =>
    ⟨d.val i, Nat.lt_succ_of_le ((monomial_le_degreeOf i d.property).trans (hp i))⟩
  have hexp : (fun z => eval (x z) p) =
      ∑ d : p.support, p.coeff d.val • (fun z => value (mon d) (x z)) := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, value, eval_eq']
    exact (Finset.sum_coe_sort p.support _).symm
  rw [hexp]
  apply Submodule.sum_mem
  intro d _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨mon d, rfl⟩)

private theorem span_columns (x : Z → X → L) (hx : Function.Injective x) :
    Submodule.span L (Set.range fun m : Mon X Z => fun z => value m (x z)) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun L Z).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  -- A separating coordinate for each other point (no default coordinate is needed).
  have hsep (w : {w : Z // w ≠ z}) : ∃ i, x z i ≠ x w.val i := by
    by_contra! h
    exact w.property (hx (funext h)).symm
  choose i hi using hsep
  let q (w : {w : Z // w ≠ z}) : MvPolynomial X L :=
    MvPolynomial.X (i w) - C (x w.val (i w))
  let p := ∏ w, q w
  have hdeg (j : X) : p.degreeOf j ≤ card Z := calc
    p.degreeOf j ≤ ∑ w, (q w).degreeOf j := degreeOf_prod_le j _ _
    _ ≤ ∑ _w : {w : Z // w ≠ z}, 1 := by
      apply Finset.sum_le_sum
      intro w _
      apply (degreeOf_sub_le j _ _).trans
      simp [degreeOf_X, apply_ite (· ≤ 1)]
    _ ≤ card Z := by simp
  have hn : eval (x z) p ≠ 0 := by
    rw [show p = ∏ w, q w from rfl, map_prod, Finset.prod_ne_zero_iff]
    intro w _
    simpa [q] using sub_ne_zero.mpr (hi w)
  have hv {w : Z} (hw : w ≠ z) : eval (x w) p = 0 := by
    rw [show p = ∏ v, q v from rfl, map_prod]
    apply Finset.prod_eq_zero (i := ⟨w, hw⟩) (mem_univ _)
    simp [q]
  have he : (Pi.basisFun L Z) z = (eval (x z) p)⁻¹ • (fun w => eval (x w) p) := by
    funext w
    by_cases hw : w = z
    · subst w; simp [Pi.basisFun_apply, hn]
    · simp [Pi.basisFun_apply, Pi.single_eq_of_ne hw, hv hw]
  rw [he]
  exact Submodule.smul_mem _ _ (eval_mem_span x p hdeg)

/-- Some injection of column indices gives a minor invertible at these points. -/
theorem exists_pivot [DecidableEq Z] (x : Z → X → L) (hx : Function.Injective x) :
    ∃ e : Z ↪ Mon X Z, (pivotMatrix e x).det ≠ 0 := by
  classical
  let v (m : Mon X Z) := fun z => value m (x z)
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' L v
  let b := Module.Basis.mk hli (by rw [hsp, show Submodule.span L (Set.range v) = ⊤ from
    span_columns x hx])
  let f : Z ≃ κ := (Pi.basisFun L Z).indexEquiv b
  let e : Z ↪ Mon X Z := ⟨a ∘ f, ha.comp f.injective⟩
  refine ⟨e, ((Matrix.isUnit_iff_isUnit_det _).mp ?_).ne_zero⟩
  exact Matrix.linearIndependent_cols_iff_isUnit.mp (hli.comp f f.injective)

end E571.Poly.ProjectionProof
