import Submission.AlgBase

/-! Interpolation and the finite choice of pivot columns. -/

namespace T571.Alg.Obstruction

open MvPolynomial

/-- A chart labels the selected columns first and the free columns second. -/
abbrev Chart (H : Type) [Fintype H] (M : ℕ) :=
  (Fin M ⊕ Fin (Fintype.card H - M)) ≃ H

noncomputable def column {K : Type} [CommSemiring K] {M d : ℕ}
    (x : Fin M → Fin d → K) (h : Fin d → Fin M) (e : Fin M) : K :=
  ∏ j, x e j ^ (h j).val

noncomputable def pivotMatrix {K : Type} [CommSemiring K] {M d : ℕ}
    (x : Fin M → Fin d → K) (s : Chart (Fin d → Fin M) M) : Matrix (Fin M) (Fin M) K :=
  Matrix.of fun e q ↦ column x (s (.inl q)) e

/-- A normalized product of linear separators interpolates one coordinate vector. -/
private theorem separator {K : Type} [Field K] {M d : ℕ}
    (x : Fin M → Fin d → K) (hinj : Function.Injective x) (e : Fin M) :
    ∃ p : MvPolynomial (Fin d) K, p.totalDegree < M ∧
      (fun t ↦ eval (x t) p) = Pi.single e (1 : K) := by
  classical
  let O := {t : Fin M // t ≠ e}
  have sep (t : O) : ∃ j, x e j ≠ x t j := by
    by_contra! h
    exact t.property (hinj (funext h)).symm
  choose j hj using sep
  let f (t : O) : MvPolynomial (Fin d) K :=
    C ((x e (j t) - x t (j t))⁻¹) * (X (j t) - C (x t (j t)))
  have deg (t : O) : (f t).totalDegree ≤ 1 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
  refine ⟨∏ t, f t, ?_, ?_⟩
  · calc
      _ ≤ ∑ t, (f t).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _t : O, 1 := Finset.sum_le_sum fun t _ ↦ deg t
      _ = Fintype.card O := by simp
      _ < M := by simpa [O] using Fintype.card_subtype_lt (p := fun t : Fin M ↦ t ≠ e) (x := e) (not_not_intro rfl)
  · funext t
    rw [map_prod]
    by_cases ht : t = e
    · subst t
      simp [f, sub_ne_zero.mpr, hj]
    · rw [Pi.single_eq_of_ne ht]
      exact Finset.prod_eq_zero (i := (⟨t, ht⟩ : O)) (Finset.mem_univ _) (by simp [f])

/-- Evaluating any polynomial of total degree below `M` gives a vector in the column span. -/
private theorem eval_mem_span {K : Type} [Field K] {M d : ℕ} (x : Fin M → Fin d → K)
    (p : MvPolynomial (Fin d) K) (hp : p.totalDegree < M) :
    (fun t ↦ eval (x t) p) ∈ Submodule.span K (Set.range (column x)) := by
  classical
  have hexp : (fun t ↦ eval (x t) p) = ∑ u ∈ p.support,
      p.coeff u • (fun t ↦ ∏ j, x t j ^ u j) := by
    funext t
    conv_lhs => rw [p.as_sum, map_sum]
    simp only [eval_monomial, Finsupp.prod_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hexp]
  apply Submodule.sum_mem
  intro u hu
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨fun j ↦ ⟨u j, lt_of_le_of_lt ((monomial_le_degreeOf j hu).trans (degreeOf_le_totalDegree p j)) hp⟩, rfl⟩

private theorem complete_chart {H : Type} [Fintype H] {M : ℕ} (p : Fin M ↪ H) :
    ∃ s : Chart H M, ∀ q, s (.inl q) = p q := by
  classical
  let l := Equiv.ofInjective p p.injective
  let U := fun h : H ↦ h ∈ Set.range p
  have hr : Fintype.card {h // ¬ U h} = Fintype.card H - M := by
    rw [Fintype.card_subtype_compl]
    have h : Fintype.card {h // U h} = Fintype.card (Fin M) := Fintype.card_congr l.symm
    rw [h, Fintype.card_fin]
  let r := (Fintype.equivFinOfCardEq hr).symm
  refine ⟨(l.sumCongr r).trans (Equiv.sumCompl U), fun q ↦ ?_⟩
  rfl

/-- Distinct row inputs are covered by the finitely indexed nonsingular charts. -/
theorem exists_chart {K : Type} [Field K] {M d : ℕ} (x : Fin M → Fin d → K)
    (hinj : Function.Injective x) :
    ∃ s : Chart (Fin d → Fin M) M, (pivotMatrix x s).det ≠ 0 := by
  classical
  have htop : ⊤ ≤ Submodule.span K (Set.range (column x)) := by
    rw [← (Pi.basisFun K (Fin M)).span_eq, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    obtain ⟨p, hp, he⟩ := separator x hinj e
    rw [Pi.basisFun_apply, ← he]
    exact eval_mem_span x p hp
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' K (column x)
  let B := Module.Basis.mk hli (hs ▸ htop)
  let l := (Pi.basisFun K (Fin M)).indexEquiv B
  let p : Fin M ↪ (Fin d → Fin M) := ⟨a ∘ l, ha.comp l.injective⟩
  obtain ⟨s, hs'⟩ := complete_chart p
  refine ⟨s, Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_col ?_)⟩
  have hcol : (pivotMatrix x s).col = (column x ∘ a) ∘ l := by
    funext q e
    change column x (s (.inl q)) e = _
    rw [hs']
    rfl
  rw [hcol]
  exact hli.comp _ l.injective

end T571.Alg.Obstruction
