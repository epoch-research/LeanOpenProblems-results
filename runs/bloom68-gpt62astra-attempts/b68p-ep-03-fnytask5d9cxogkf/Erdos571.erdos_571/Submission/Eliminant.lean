import Submission.Framework

/-! # An eliminant for a polynomial family of full-row-rank systems

On a pivot chart, the free columns and the inverse pivot determinant give
polynomial formulas for all the outputs.  The number of chart variables is
strictly smaller than the number of outputs, so the outputs satisfy a
nonzero polynomial relation over the base field.
-/

namespace E571

open MvPolynomial
open scoped BigOperators

private abbrev Poly (V : Type) := MvPolynomial V (ZMod 2)

/-- Dependence here is a polynomial identity, not just an identity of
functions on the finite base field. -/
private theorem exists_poly_relation {I J : Type} [Fintype I] [Fintype J]
    (f : I → Poly J) (h : Fintype.card J < Fintype.card I) :
    ∃ R : Poly I, R ≠ 0 ∧ aeval f R = 0 := by
  by_contra hrel
  have hi : AlgebraicIndependent (ZMod 2) f := algebraicIndependent_iff.mpr fun p hp =>
    Classical.byContradiction fun hne => hrel ⟨p, hne, hp⟩
  have hle : Fintype.card I ≤ Fintype.card J := by
    simpa [Poly, Cardinal.mk_fintype] using hi.cardinalMk_le_trdeg
  exact h.not_ge hle

private abbrev ChartVars (P N : Type) := P ⊕ (N ⊕ Unit)

private theorem chart_card_lt {P N U C O : Type}
    [Fintype P] [Fintype N] [Fintype U] [Fintype C] [Fintype O]
    (q : U ⊕ N ≃ C) (h : Fintype.card P + 1 < Fintype.card U + Fintype.card O) :
    Fintype.card (ChartVars P N) < Fintype.card (C ⊕ O) := by
  have hq := Fintype.card_congr q
  simp only [ChartVars, Fintype.card_sum, Fintype.card_unit] at hq ⊢
  omega

variable {P C U O : Type} [Fintype P] [Fintype C] [Fintype U] [Fintype O]

open scoped Classical Matrix in
/-- A chart with pivot columns `q ∘ Sum.inl` and free columns `q ∘ Sum.inr`. -/
private theorem chart_relation {N : Type} [Fintype N] (q : U ⊕ N ≃ C)
    (A : U → C → Poly P) (y : U → Poly P) (z : O → Poly P)
    (h : Fintype.card P + 1 < Fintype.card U + Fintype.card O) :
    ∃ R : Poly (C ⊕ O), R ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (x : P → K) (c : C → K),
        (Matrix.of fun i j => aeval x (A i (q (.inl j)))).det ≠ 0 →
        (∀ i, ∑ j, aeval x (A i j) * c j = aeval x (y i)) →
        aeval (Sum.elim c (fun o => aeval x (z o))) R = 0 := by
  -- The single variable `d` will be specialized to the inverse determinant.
  let liftP : Poly P →ₐ[ZMod 2] Poly (ChartVars P N) := rename Sum.inl
  let t (n : N) : Poly (ChartVars P N) := X (.inr (.inl n))
  let d : Poly (ChartVars P N) := X (.inr (.inr ()))
  let M : Matrix U U (Poly P) := Matrix.of fun i j => A i (q (.inl j))
  let b (i : U) := liftP (y i) - ∑ n, liftP (A i (q (.inr n))) * t n
  let pivot (i : U) := d * ∑ k, liftP (M.adjugate i k) * b k
  let out : C ⊕ O → Poly (ChartVars P N) :=
    Sum.elim (fun j => Sum.elim pivot t (q.symm j)) (fun o => liftP (z o))
  obtain ⟨R, hn, hR⟩ := exists_poly_relation out (chart_card_lt q h)
  refine ⟨R, hn, ?_⟩
  intro K _ _ x c hdet hy
  let Mx : Matrix U U K := Matrix.of fun i j => aeval x (A i (q (.inl j)))
  change Mx.det ≠ 0 at hdet
  let cp (i : U) := c (q (.inl i))
  let v : ChartVars P N → K :=
    Sum.elim x (Sum.elim (fun n => c (q (.inr n))) (fun _ => Mx.det⁻¹))
  let ev : Poly (ChartVars P N) →ₐ[ZMod 2] K := aeval v
  have ev_lift (p : Poly P) : ev (liftP p) = aeval x p := aeval_rename Sum.inl v p
  have ev_t (n : N) : ev (t n) = c (q (.inr n)) := aeval_X v _
  have ev_d : ev d = Mx.det⁻¹ := aeval_X v _
  have ev_adj (i k : U) : ev (liftP (M.adjugate i k)) = Mx.adjugate i k := by
    rw [ev_lift]
    exact congrArg (fun m : Matrix U U K => m i k) ((aeval x).map_adjugate M)
  -- Subtracting the free-column contribution leaves the pivot system.
  have ev_b (i : U) : ev (b i) = (Mx *ᵥ cp) i := by
    simp only [b, map_sub, map_sum, map_mul, ev_lift, ev_t]
    apply sub_eq_iff_eq_add.mpr
    rw [← hy i, ← q.sum_comp (fun j => aeval x (A i j) * c j), Fintype.sum_sum_type]
    rfl
  have hadj : Mx.adjugate *ᵥ Mx *ᵥ cp = Mx.det • cp := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have ev_pivot (i : U) : ev (pivot i) = cp i := calc
    ev (pivot i) = Mx.det⁻¹ * (Mx.adjugate *ᵥ Mx *ᵥ cp) i := by
      simp only [pivot, map_mul, map_sum, ev_d, ev_adj, ev_b, Matrix.mulVec, dotProduct]
    _ = cp i := by rw [hadj]; exact inv_mul_cancel_left₀ hdet (cp i)
  have hout : (fun i => ev (out i)) = Sum.elim c (fun o => aeval x (z o)) := by
    funext i
    cases i with
    | inl j =>
      obtain ⟨k, rfl⟩ := q.surjective j
      cases k <;> simp only [out, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
        ev_pivot, ev_t, cp]
    | inr o => exact ev_lift (z o)
  rw [← hout, ← comp_aeval_apply out ev, hR, map_zero]

open scoped Classical in
/-- A single nonzero relation for all full-row-rank solutions, valid over
every field algebra over `ZMod 2`. Neither the polynomial nor its coefficients
depend on the pivot chosen at a solution. -/
theorem exists_eliminant
    (A : U → C → MvPolynomial P (ZMod 2)) (y : U → MvPolynomial P (ZMod 2))
    (z : O → MvPolynomial P (ZMod 2))
    (h : Fintype.card P + 1 < Fintype.card U + Fintype.card O) :
    ∃ R : MvPolynomial (C ⊕ O) (ZMod 2), R ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (x : P → K) (c : C → K),
        (∃ e : U ↪ C, (Matrix.of fun i j => aeval x (A i (e j))).det ≠ 0) →
        (∀ i, ∑ j, aeval x (A i j) * c j = aeval x (y i)) →
        aeval (Sum.elim c (fun o => aeval x (z o))) R = 0 := by
  let q (e : U ↪ C) : U ⊕ ↥((Set.range e)ᶜ) ≃ C :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))
  choose R hn hR using fun e : U ↪ C => chart_relation (q e) A y z h
  refine ⟨∏ e : U ↪ C, R e, Finset.prod_ne_zero_iff.mpr (fun e _ => hn e), ?_⟩
  rintro K _ _ x c ⟨e, hd⟩ hy
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ e) (hR e K x c hd hy)

/-- Version of `exists_eliminant` in which `Matrix.det` uses the caller's
row equality decider, rather than a fixed classical one. -/
theorem exists_eliminant_decidableEq [dU : DecidableEq U]
    (A : U → C → MvPolynomial P (ZMod 2)) (y : U → MvPolynomial P (ZMod 2))
    (z : O → MvPolynomial P (ZMod 2))
    (h : Fintype.card P + 1 < Fintype.card U + Fintype.card O) :
    ∃ R : MvPolynomial (C ⊕ O) (ZMod 2), R ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (x : P → K) (c : C → K),
        (∃ e : U ↪ C, (Matrix.of fun i j => aeval x (A i (e j))).det ≠ 0) →
        (∀ i, ∑ j, aeval x (A i j) * c j = aeval x (y i)) →
        aeval (Sum.elim c (fun o => aeval x (z o))) R = 0 := by
  cases Subsingleton.elim dU (Classical.decEq U)
  exact exists_eliminant A y z h

end E571
