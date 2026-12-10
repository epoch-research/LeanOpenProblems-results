import Submission.Lower.Polynomial

/-! Reindex the polynomial chart bound and include the diagonal loci of repeated tuples. -/

namespace RootPow571.GridAux
open MvPolynomial
open scoped Classical
noncomputable section

variable {k J C : Type} [Field k] [Fintype J] [Fintype C] {t : ℕ}

/-- Transport the source and parameter coordinates to `Fin` for `boundCoveredGrids`. -/
private theorem boundCharts (D : J → Type) [∀ j, Fintype (D j)]
    (hd : ∀ j, Fintype.card (D j) < t + Fintype.card C)
    (f : ∀ j, (Fin t ⊕ C) → MvPolynomial (D j) k) :
    ∃ B N : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], N ≤ Fintype.card K →
      ∃ c : C → K, ∀ s : Finset K,
        (∀ v : Fin t → K, (∀ a, v a ∈ s) → ∃ j, ∃ w : D j → K,
          (fun a ↦ aeval w (f j a)) = Sum.elim v c) → s.card ≤ B := by
  let u := Fintype.equivFin C
  let d j := Fintype.card (D j)
  let g (j : J) (a : Fin t ⊕ Fin (Fintype.card C)) : MvPolynomial (Fin (d j)) k :=
    rename (Fintype.equivFin (D j)) (f j (Sum.map id u.symm a))
  obtain ⟨H, hH, B, hB⟩ := RootPow571.Algebra.boundCoveredGrids k d hd g
  refine ⟨B, H.totalDegree + 1, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c, hc⟩ := RootPow571.Algebra.goodParameter k K H hH hK
  refine ⟨c ∘ u, ?_⟩
  intro s hs
  apply hB K c hc s
  intro v hv
  obtain ⟨j,w,hw⟩ := hs v hv
  let e := Fintype.equivFin (D j)
  refine ⟨j, w ∘ e.symm, ?_⟩
  have he : (w ∘ e.symm) ∘ e = w := by funext i; simp
  funext a
  change aeval (w ∘ e.symm) (rename e (f j (Sum.map id u.symm a))) = _
  rw [aeval_rename, he, congrFun hw (Sum.map id u.symm a)]
  cases a <;> simp

private abbrev Diag (t : ℕ) := {ij : Fin t × Fin t // ij.1 ≠ ij.2}

/-- On `v i = v j`, the coordinate at `i` may use the variable for `j`. -/
private def collapse (ij : Diag t) (a : Fin t) : {b : Fin t // b ≠ ij.1.1} :=
  if h : a = ij.1.1 then ⟨ij.1.2, ij.2.symm⟩ else ⟨a,h⟩

/-- If the injective tuples belong to finitely many lower-dimensional charts, a single
parameter choice in every large enough finite field bounds the entire grid. -/
theorem boundInjectiveCharts (D : J → Type) [∀ j, Fintype (D j)]
    (hd : ∀ j, Fintype.card (D j) < t + Fintype.card C)
    (f : ∀ j, (Fin t ⊕ C) → MvPolynomial (D j) k) :
    ∃ B N : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], N ≤ Fintype.card K →
      ∃ c : C → K, ∀ s : Finset K,
        (∀ v : Fin t → K, Function.Injective v → (∀ a, v a ∈ s) → ∃ j, ∃ w : D j → K,
          (fun a ↦ aeval w (f j a)) = Sum.elim v c) → s.card ≤ B := by
  let D' : Diag t ⊕ J → Type :=
    Sum.elim (fun ij ↦ {b : Fin t // b ≠ ij.1.1} ⊕ C) D
  let _ : ∀ j, Fintype (D' j) := by
    intro j
    cases j <;> dsimp [D'] <;> infer_instance
  let f' : ∀ j, (Fin t ⊕ C) → MvPolynomial (D' j) k
    | .inl ij => fun a ↦ X (Sum.map (collapse ij) id a)
    | .inr j => f j
  have hd' : ∀ j, Fintype.card (D' j) < t + Fintype.card C := by
    rintro (ij|j)
    · have hh := Fintype.card_subtype_lt (p := fun a : Fin t ↦ a ≠ ij.1.1)
          (x := ij.1.1) (not_not_intro rfl)
      change Fintype.card ({b : Fin t // b ≠ ij.1.1} ⊕ C) < _
      simpa only [Fintype.card_sum, Fintype.card_fin, Nat.add_lt_add_iff_right] using hh
    · exact hd j
  obtain ⟨B,N,h⟩ := boundCharts D' hd' f'
  refine ⟨B,N,?_⟩
  intro K _ _ _ hK
  obtain ⟨c,hc⟩ := h K hK
  refine ⟨c, ?_⟩
  intro s hs
  apply hc s
  intro v hv
  by_cases hinj : Function.Injective v
  · obtain ⟨j,w,hw⟩ := hs v hinj hv
    exact ⟨.inr j, w, hw⟩
  · simp only [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a,b,hab,hne⟩ := hinj
    let ij : Diag t := ⟨(a,b), hne⟩
    let w : D' (.inl ij) → K := Sum.elim (fun i ↦ v i.1) c
    refine ⟨.inl ij,w,?_⟩
    funext i
    cases i with
    | inl i =>
      refine (aeval_X (R := k) w (.inl (collapse ij i))).trans ?_
      change v (collapse ij i).val = v i
      by_cases hi : i = a
      · subst i; simpa [collapse, ij] using hab.symm
      · simp [collapse, ij, hi]
    | inr l => exact aeval_X w _

end
end RootPow571.GridAux
