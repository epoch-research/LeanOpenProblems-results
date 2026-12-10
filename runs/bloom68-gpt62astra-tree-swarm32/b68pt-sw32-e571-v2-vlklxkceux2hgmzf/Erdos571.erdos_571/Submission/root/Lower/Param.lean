import Submission.Lower.Relation

open MvPolynomial
open scoped BigOperators Matrix

namespace Erdos571.Lower

private theorem block_relation {S E D J : Type} [Fintype S] [Fintype E] [Fintype D] [Fintype J]
    [DecidableEq E] (h : Fintype.card S < Fintype.card E + Fintype.card J)
    (B : Matrix E E (MvPolynomial S (ZMod 2))) (C : E → D → MvPolynomial S (ZMod 2))
    (Y : J → MvPolynomial S (ZMod 2)) (hB : B.det ≠ 0) :
    ∃ Q : MvPolynomial ((E ⊕ D) ⊕ J) (ZMod 2), Q ≠ 0 ∧
      ∀ {K : Type} [Field K] [Algebra (ZMod 2) K] (x : S → K) (u : E → K) (v : D → K),
      aeval x B.det ≠ 0 →
      (∀ e, (∑ i, aeval x (B e i) * u i) + ∑ d, aeval x (C e d) * v d = 0) →
      aeval (Sum.elim (Sum.elim u v) (fun j => aeval x (Y j))) Q = 0 := by
  classical
  let ins : MvPolynomial S (ZMod 2) →ₐ[ZMod 2] MvPolynomial (S ⊕ D) (ZMod 2) := rename Sum.inl
  let r (e : E) := -∑ d : D, ins (C e d) * X (Sum.inr d)
  let num : ((E ⊕ D) ⊕ J) → MvPolynomial (S ⊕ D) (ZMod 2) :=
    Sum.elim (Sum.elim (fun i => ∑ e, ins (B.adjugate i e) * r e) (fun d => X (Sum.inr d)))
      (fun j => ins (Y j))
  let den : ((E ⊕ D) ⊕ J) → MvPolynomial (S ⊕ D) (ZMod 2) :=
    Sum.elim (Sum.elim (fun _ => ins B.det) (fun _ => 1)) (fun _ => 1)
  have hd : ins B.det ≠ 0 := fun hz => hB <|
    (rename_injective Sum.inl (Sum.inl_injective (β := D))) (by simpa [ins] using hz)
  obtain ⟨Q, hQ, hrel⟩ := rational_relation (U := S ⊕ D) (V := (E ⊕ D) ⊕ J)
    (by simp only [Fintype.card_sum]; omega) num den (by
      rintro ((e|d)|j)
      · exact hd
      · exact one_ne_zero
      · exact one_ne_zero)
  refine ⟨Q, hQ, ?_⟩
  intro K _ _ x u v hdet huv
  let t : S ⊕ D → K := Sum.elim x v
  have hi (P : MvPolynomial S (ZMod 2)) : aeval t (ins P) = aeval x P :=
    aeval_rename Sum.inl t P
  have hr (e : E) : aeval t (r e) = ∑ i, aeval x (B e i) * u i := by
    simp only [r, map_neg, map_sum, map_mul, hi, aeval_X]
    exact neg_eq_of_add_eq_zero_left (huv e)
  let ev : MvPolynomial S (ZMod 2) →ₐ[ZMod 2] K := aeval x
  let L : Matrix E E K := ev.mapMatrix B
  have hadj (i e : E) : aeval x (B.adjugate i e) = L.adjugate i e :=
    congrArg (fun M : Matrix E E K => M i e) (ev.map_adjugate B)
  have hp (i : E) : (∑ e, aeval x (B.adjugate i e) * (∑ f, aeval x (B e f) * u f)) =
      aeval x B.det * u i := by
    simp only [hadj, AlgHom.map_det]
    change (L.adjugate *ᵥ (L *ᵥ u)) i = L.det * u i
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hden : ∀ k, aeval t (den k) ≠ 0 := by
    rintro ((e|d)|j)
    · exact hi _ ▸ hdet
    · simp [den]
    · simp [den]
  have heq : (fun k => aeval t (num k) / aeval t (den k)) =
      Sum.elim (Sum.elim u v) (fun j => aeval x (Y j)) := by
    funext k
    rcases k with (e|d)|j
    · change aeval t (∑ e', ins (B.adjugate e e') * r e') / aeval t (ins B.det) = u e
      rw [map_sum]
      simp only [map_mul, hi, hr, hp, mul_div_cancel_left₀ _ hdet]
    · simp [num, den, t]
    · simp [num, den, hi]
  exact heq ▸ hrel t hden

private theorem exists_pivot {E W K : Type} [Fintype E] [Fintype W] [DecidableEq E] [Field K]
    (A : Matrix E W K) (hs : Function.Surjective A.mulVec) :
    ∃ f : E ↪ W, (A.submatrix id f).det ≠ 0 := by
  classical
  have ht : ⊤ ≤ Submodule.span K (Set.range A.col) := by
    rw [← A.range_mulVecLin, LinearMap.range_eq_top.mpr hs]
  let b := Module.Basis.ofSpan ht
  let b' : Module.Basis E K (E → K) := b.reindex (b.indexEquiv (Pi.basisFun K E))
  have hb (i : E) : ∃ w : W, A.col w = b' i := Module.Basis.ofSpan_subset ht (by
    refine ⟨(b.indexEquiv (Pi.basisFun K E)).symm i, ?_⟩
    exact (Module.Basis.reindex_apply ..).symm)
  choose f hf using hb
  have hfinj : Function.Injective f := by
    intro i j heq
    exact b'.injective (by rw [← hf i, ← hf j, heq])
  let L : Matrix E E K := A.submatrix id f
  have hlin : LinearIndependent K L.col := by
    have hl : L.col = b' := funext hf
    rw [hl]; exact b'.linearIndependent
  exact ⟨⟨f,hfinj⟩, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det L).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hlin))⟩

private theorem pivot_relation {S E W J : Type} [Fintype S] [Fintype E] [Fintype W] [Fintype J]
    [DecidableEq E] (h : Fintype.card S < Fintype.card E + Fintype.card J)
    (A : E → W → MvPolynomial S (ZMod 2)) (Y : J → MvPolynomial S (ZMod 2)) (f : E ↪ W)
    (hB : (Matrix.of A |>.submatrix id f).det ≠ 0) :
    ∃ Q : MvPolynomial (W ⊕ J) (ZMod 2), Q ≠ 0 ∧
      ∀ {K : Type} [Field K] [Algebra (ZMod 2) K] (x : S → K) (p : W → K),
      aeval x (Matrix.of A |>.submatrix id f).det ≠ 0 →
      (∀ e, ∑ w, aeval x (A e w) * p w = 0) →
      aeval (Sum.elim p (fun j => aeval x (Y j))) Q = 0 := by
  classical
  let D := (Set.range f)ᶜ
  let σ : E ⊕ D ≃ W := ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl D)).trans
      (Equiv.Set.sumCompl (Set.range f))
  let _ : Fintype D := Fintype.ofFinite D
  let B := (Matrix.of A).submatrix id f
  let C (e : E) (d : D) := A e (σ (Sum.inr d))
  obtain ⟨Q, hQ, hp⟩ := block_relation h B C Y hB
  let g := σ.sumCongr (Equiv.refl J)
  refine ⟨rename g Q, fun hz => hQ (rename_injective g g.injective (by simpa using hz)), ?_⟩
  intro K _ _ x p hdet hkernel
  let u (i : E) := p (f i)
  let v (d : D) := p (σ (Sum.inr d))
  have hsum (e : E) : (∑ i, aeval x (B e i) * u i) + ∑ d, aeval x (C e d) * v d = 0 := by
    have z := (σ.sum_comp (fun w => aeval x (A e w) * p w)).trans (hkernel e)
    rw [Fintype.sum_sum_type] at z
    exact z
  rw [aeval_rename]
  have hg : Sum.elim p (fun j => aeval x (Y j)) ∘ g =
      Sum.elim (Sum.elim u v) (fun j => aeval x (Y j)) := by
    funext k; rcases k with (e|d)|j <;> rfl
  rw [hg]; exact hp x u v hdet hsum

/-- A family of linear kernels parameterized by too few polynomial variables
satisfies a polynomial equation on its full-row-rank locus. -/
theorem linear_family_relation {X E W J : Type} [Fintype X] [Fintype E] [Fintype W] [Fintype J]
    (h : Fintype.card X < Fintype.card E + Fintype.card J)
    (A : E → W → MvPolynomial X (ZMod 2)) (Y : J → MvPolynomial X (ZMod 2)) :
    ∃ Q : MvPolynomial (W ⊕ J) (ZMod 2), Q ≠ 0 ∧
      ∀ {K : Type} [Field K] [Algebra (ZMod 2) K] (x : X → K) (p : W → K),
      (Function.Surjective (fun v : W → K => fun e => ∑ w, aeval x (A e w) * v w)) →
      (∀ e, ∑ w, aeval x (A e w) * p w = 0) →
      aeval (Sum.elim p (fun j => aeval x (Y j))) Q = 0 := by
  classical
  let S := { f : E ↪ W // (Matrix.of A |>.submatrix id f).det ≠ 0 }
  have hc (f : S) := pivot_relation h A Y f.val f.property
  choose Q hQ he using hc
  refine ⟨∏ f : S, Q f, Finset.prod_ne_zero_iff.mpr (fun f _ => hQ f), ?_⟩
  intro K _ _ x p hsur hzero
  let ev : MvPolynomial X (ZMod 2) →ₐ[ZMod 2] K := aeval x
  let M := Matrix.of (fun e w => ev (A e w))
  obtain ⟨f, hf⟩ := exists_pivot M hsur
  let B := (Matrix.of A).submatrix id f
  have hb : ev B.det ≠ 0 := by rwa [ev.map_det B]
  let t : S := ⟨f, fun z => hb (by rw [show B.det = 0 from z, map_zero])⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ t) (he t x p hb hzero)

end Erdos571.Lower
