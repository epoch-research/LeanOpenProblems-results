import Submission.E571LowerChart

/-! Polynomial charts with arbitrary finite parameter and coefficient index types. -/
namespace E571Lower
noncomputable section
open MvPolynomial
variable {K O P F : Type} [Field K] [Fintype P] [Field F] [Algebra K F]

private def polyChart (f : O → MvPolynomial P K) : Chart K O where
  dim := Fintype.card P
  denom := 1
  valid := one_ne_zero
  coord o := algebraMap _ _ (rename (Fintype.equivFin P) (f o))

private theorem polyChart_covers (f : O → MvPolynomial P K) (v : P → F) (z : O → F)
    (hv : ∀ o, aeval v (f o) = z o) : (polyChart f).Covers z := by
  classical
  let e := Fintype.equivFin P
  let x := v ∘ e.symm
  let P' := MvPolynomial (Fin (Fintype.card P)) K
  have hx : (aeval (R := K) x) (1:P') ≠ 0 := by rw [map_one]; exact one_ne_zero
  refine ⟨x,hx,?_⟩
  funext o
  change IsLocalization.Away.lift (S := Localization.Away (1:P')) (g := (aeval x).toRingHom) 1
    (isUnit_iff_ne_zero.mpr hx) (algebraMap P' _ (rename e (f o))) = z o
  rw [IsLocalization.Away.lift_eq]
  change aeval x (rename e (f o)) = z o
  simpa [aeval_rename,x,Function.comp_def] using hv o

/-- A convenient version of the fibre bound for polynomial parametrizations. -/
theorem finite_field_poly {C J : Type} [Fintype C] [Fintype J] {P : J → Type}
    [∀ k, Fintype (P k)] {h t : ℕ} (f : Fin t → (k : J) → Fin h ⊕ C → MvPolynomial (P k) K)
    (hd : ∀ k, Fintype.card (P k) < h + Fintype.card C) :
    ∃ N M : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F], N < Fintype.card F →
      ∃ c : C → F, ∀ B : Finset (Fin t → F),
        (∀ j (x : Fin h → Fin t → F), (∀ i, x i ∈ B) → ∃ (k : J) (v : P k → F),
          ∀ o, aeval v (f j k o) = Sum.elim (fun i => x i j) c o) → B.card ≤ M := by
  let e := Fintype.equivFin C
  let A (j : Fin t) (k : J) := polyChart (fun o => f j k (Sum.map id e.symm o))
  obtain ⟨N,M,hM⟩ := finite_field_fibers A (fun _ k => hd k)
  refine ⟨N,M,?_⟩
  intro F _ _ _ hF
  obtain ⟨u,hu⟩ := hM F hF
  refine ⟨u ∘ e, fun B hB => hu B fun j x hx => ?_⟩
  obtain ⟨k,v,hv⟩ := hB j x hx
  refine ⟨k,polyChart_covers _ v _ ?_⟩
  rintro (i|i)
  · exact hv (.inl i)
  · simpa using hv (.inr (e.symm i))

/-- Chart for a repeated coordinate: omit one variable and copy the other. -/
abbrev Collision (h : ℕ) := {q : Fin h × Fin h // q.1 ≠ q.2}
abbrev CollisionVars {h : ℕ} (q : Collision h) (C : Type) := {i : Fin h // i ≠ q.1.1} ⊕ C

def collisionPoly {h : ℕ} {C : Type} (q : Collision h) :
    Fin h ⊕ C → MvPolynomial (CollisionVars q C) K :=
  Sum.elim (fun i => if hi : i = q.1.1 then X (.inl ⟨q.1.2,q.2.symm⟩)
    else X (.inl ⟨i,hi⟩)) (fun c => X (.inr c))

theorem collisionRealizes {h : ℕ} {C : Type} (q : Collision h) (z : Fin h → F) (c : C → F)
    (hz : z q.1.1 = z q.1.2) : ∃ v : CollisionVars q C → F,
      ∀ o, aeval (R := K) v (collisionPoly q o) = Sum.elim z c o := by
  refine ⟨Sum.elim (fun i => z i.1) c,?_⟩
  rintro (i|i)
  · by_cases hi : i = q.1.1 <;> simp [collisionPoly,hi,hz]
  · simp [collisionPoly]

theorem collisionDim {h : ℕ} {C : Type} [Fintype C] (q : Collision h) :
    Fintype.card (CollisionVars q C) < h + Fintype.card C := by
  have hh := q.1.1.isLt
  simp [CollisionVars, Fintype.card_subtype_compl]
  omega

end
end E571Lower
