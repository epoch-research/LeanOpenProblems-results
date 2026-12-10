import Submission.ProjInterpolation
import Submission.ProjDependence

/-! # Elimination on an evaluation chart

The inputs on a chart are all point parameters and all nonpivot coefficients. For
each table, the adjugate of the pivot matrix recovers its pivot coefficients up to
the common factor `det`. Use this same denominator for the other retained outputs.
-/

namespace E571.Poly.ProjectionProof

open Fintype Finset MvPolynomial Matrix

private abbrev Other {Z M : Type} (e : Z ↪ M) := {m : M // m ∉ Set.range e}

private noncomputable def splitCols {Z M : Type} (e : Z ↪ M) : Z ⊕ Other e ≃ M := by
  classical
  exact ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))

@[simp] private theorem split_inl {Z M : Type} (e : Z ↪ M) (z : Z) :
    splitCols e (.inl z) = e z := rfl

@[simp] private theorem split_inr {Z M : Type} (e : Z ↪ M) (t : Other e) :
    splitCols e (.inr t) = t.val := rfl

/-- Cramer's numerators specialize correctly if the specialized system has solution `v`. -/
private theorem map_solution {R L Z : Type} [CommRing R] [CommRing L] [Fintype Z] [DecidableEq Z]
    (f : R →+* L) (M : Matrix Z Z R) (b : Z → R) (v : Z → L)
    (hb : f ∘ b = f.mapMatrix M *ᵥ v) (z : Z) :
    f ((M.adjugate *ᵥ b) z) = f M.det * v z := by
  rw [f.map_mulVec, ← RingHom.mapMatrix_apply, f.map_adjugate, hb, mulVec_mulVec,
    adjugate_mul, smul_mulVec, one_mulVec, f.map_det]
  rfl

variable {A X Z J S : Type} [Fintype X] [Fintype Z]

open scoped Classical in
private theorem pivot_equations {L : Type} [Field L] (e : Z ↪ Mon X Z) (x : Z → X → L)
    (c : CF A X Z → L) (a : A) (ht : ∀ z, test c a (x z) = 0) :
    pivotMatrix e x *ᵥ (fun w => c (a, e w)) =
      fun z => -∑ t : Other e, c (a, t.val) * value t.val (x z) := by
  classical
  funext z
  apply eq_neg_of_add_eq_zero_left
  have h := ht z
  rw [test, ← (splitCols e).sum_comp (fun m => c (a, m) * value m (x z)),
    Fintype.sum_sum_type] at h
  simpa [mulVec, dotProduct, pivotMatrix, mul_comm] using h

variable [Fintype A] [Fintype J] [Fintype S] [DecidableEq Z]

/-- A nonzero relation for the outputs on one pivot chart. -/
theorem chart_relation (hc : card J < card A * card Z + card S) (pt : Z → X → J)
    (key : S → J) (e : Z ↪ Mon X Z) :
    ∃ P : MvPolynomial (CF A X Z ⊕ S) (ZMod 2), P ≠ 0 ∧
      ∀ {L : Type} [Field L] [Algebra (ZMod 2) L] (c : CF A X Z → L) (y : J → L),
        (pivotMatrix e (fun z i => y (pt z i))).det ≠ 0 →
        (∀ z a, test c a (fun i => y (pt z i)) = 0) →
        aeval (Sum.elim c (fun s => y (key s))) P = 0 := by
  classical
  let I := J ⊕ A × Other e
  have hcount : card I < card (CF A X Z ⊕ S) := by
    have hm := Fintype.card_congr (splitCols e)
    rw [Fintype.card_sum] at hm
    simp only [I, CF, Fintype.card_sum, Fintype.card_prod]
    rw [← hm, Nat.mul_add]
    omega
  let R := MvPolynomial I (ZMod 2)
  let g (z : Z) (i : X) : R := MvPolynomial.X (.inl (pt z i))
  let M := pivotMatrix e g
  let free (a : A) (t : Other e) : R := MvPolynomial.X (.inr (a, t))
  let b (a : A) (z : Z) : R := -∑ t : Other e, free a t * value t.val (g z)
  let num (a : A) : Z ⊕ Other e → R :=
    Sum.elim (M.adjugate *ᵥ b a) (fun t => M.det * free a t)
  let N : CF A X Z ⊕ S → R := Sum.elim (fun d => num d.1 ((splitCols e).symm d.2))
    (fun s => M.det * MvPolynomial.X (.inl (key s)))
  obtain ⟨P, hP, hrel⟩ := rational_relation hcount M.det N
  refine ⟨P, hP, ?_⟩
  intro L _ _ c y he ht
  let x (z : Z) (i : X) := y (pt z i)
  let params : I → L := Sum.elim y (fun t : A × Other e => c (t.1, t.2.val))
  let f : R →ₐ[ZMod 2] L := aeval params
  have hvar (v : I) : f (MvPolynomial.X v) = params v := aeval_X params v
  have hM : f.mapMatrix M = pivotMatrix e x := by
    ext z w
    simp [AlgHom.mapMatrix_apply, M, pivotMatrix, value, g, hvar, params, x]
  have hD : f M.det ≠ 0 := by rwa [f.map_det, hM]
  have hb (a : A) : f ∘ b a = f.mapMatrix M *ᵥ (fun w => c (a, e w)) := by
    rw [hM, pivot_equations e x c a (fun z => ht z a)]
    funext z
    simp [Function.comp_apply, b, free, value, g, hvar, params, x]
  apply hrel f _ hD
  rintro (⟨a, m⟩ | s)
  · obtain ⟨k, rfl⟩ := (splitCols e).surjective m
    change f (num a ((splitCols e).symm (splitCols e k))) = f M.det * c (a, splitCols e k)
    rw [Equiv.symm_apply_apply]
    cases k with
    | inl z => exact map_solution f.toRingHom M (b a) _ (hb a) z
    | inr t => simp [num, free, hvar, params]
  · simp [N, hvar, params]

end E571.Poly.ProjectionProof
