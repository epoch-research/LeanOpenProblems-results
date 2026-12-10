import Submission.Grid

/-! Polynomial charts for the kernels of full-row-rank incidence matrices.
The finite row, column and vertex-slot types need not be initial intervals. -/

namespace AlgebraicLower571
open MvPolynomial Function
open scoped Matrix

section Kernel
variable {R H L : Type} [Fintype R] [DecidableEq R] [Fintype L]

/-- The chart with pivot columns `e ∘ inl`. The free coordinates are scaled by the
pivot determinant so that every output is polynomial, including off the pivot locus. -/
private noncomputable def kernelOut {A : Type} [CommRing A] (M : Matrix R H A)
    (e : R ⊕ L ≃ H) (w : L → A) : H → A :=
  let P := M.submatrix id (fun i => e (.inl i))
  let T := M.submatrix id (fun j => e (.inr j))
  Sum.elim (-(P.adjugate *ᵥ (T *ᵥ w))) (P.det • w) ∘ e.symm

private lemma map_kernelOut {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (M : Matrix R H A) (e : R ⊕ L ≃ H) (w : L → A) (i : H) :
    f (kernelOut M e w i) = kernelOut (M.map f) e (f ∘ w) i := by
  let P := M.submatrix id (fun i => e (.inl i))
  let T := M.submatrix id (fun j => e (.inr j))
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    simp only [kernelOut, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.neg_apply, map_neg]
    congr 1
    change f ((P.adjugate *ᵥ (T *ᵥ w)) j) = ((f.mapMatrix P).adjugate *ᵥ ((T.map f) *ᵥ (f ∘ w))) j
    rw [f.map_mulVec, ← f.map_adjugate]
    congr 1
    funext i
    exact f.map_mulVec T w i
  | inr j =>
    simp only [kernelOut, comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul, map_mul, f.map_det]
    rfl

variable [Fintype H]

/-- Extract a square invertible minor, retaining an enumeration of *all* remaining columns. -/
private lemma exists_pivot {K : Type} [Field K] (M : Matrix R H K)
    (hs : Surjective M.mulVec) :
    ∃ e : R ⊕ Fin (Fintype.card H - Fintype.card R) ≃ H,
      (M.submatrix id (fun i => e (.inl i))).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' K M.col
  let _ := Fintype.ofInjective a ha
  have htop : Submodule.span K (Set.range (M.col ∘ a)) = ⊤ := by
    rw [hspan, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact hs
  have hcard : Fintype.card R = Fintype.card κ := by
    simpa using Module.finrank_eq_card_basis (Module.Basis.mk hlin htop.ge)
  let b := Fintype.equivOfCardEq hcard
  let u := a ∘ b
  have hu : Injective u := ha.comp b.injective
  let S := Set.range u
  let e₁ : R ≃ S := Equiv.ofInjective u hu
  let e₂ : Fin (Fintype.card H - Fintype.card R) ≃ ↥Sᶜ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_compl_set, ← Fintype.card_congr e₁])).symm
  let e := (e₁.sumCongr e₂).trans (Equiv.Set.sumCompl S)
  refine ⟨e, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ?_)⟩
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  exact hlin.comp b b.injective

private lemma exists_kernelOut {K : Type} [Field K] (M : Matrix R H K) (c : H → K)
    (hs : Surjective M.mulVec) (hc : M *ᵥ c = 0) :
    ∃ (e : R ⊕ Fin (Fintype.card H - Fintype.card R) ≃ H) (w : Fin (Fintype.card H - Fintype.card R) → K), c = kernelOut M e w := by
  classical
  obtain ⟨e, hd⟩ := exists_pivot M hs
  let P := M.submatrix id (fun i => e (.inl i))
  let T := M.submatrix id (fun j => e (.inr j))
  let x := fun i => c (e (.inl i))
  let y := fun j => c (e (.inr j))
  have he : P *ᵥ x + T *ᵥ y = 0 := by
    funext i
    have h := congrFun hc i
    change ∑ j, M i j * c j = 0 at h
    rw [← e.sum_comp (fun j => M i j * c j), Fintype.sum_sum_type] at h
    exact h
  let w := P.det⁻¹ • y
  have hy : y = P.det • w := by simp [w, smul_smul, hd, P]
  have ha : P *ᵥ x = -(T *ᵥ y) := eq_neg_of_add_eq_zero_left he
  have hb : P.det • x = -(P.adjugate *ᵥ (T *ᵥ y)) := by
    simpa [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec]
      using congrArg (fun v => P.adjugate *ᵥ v) ha
  have hx : x = -(P.adjugate *ᵥ (T *ᵥ w)) := by
    simpa [w, smul_smul, hd, P, Matrix.mulVec_smul] using congrArg (fun v => P.det⁻¹ • v) hb
  refine ⟨e, w, ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j => simpa only [kernelOut, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using congrFun hx j
  | inr j => simpa only [kernelOut, comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] using congrFun hy j
end Kernel

/-- Generic coefficients bound a coordinate grid of full-rank homogeneous incidences.
The index `G` can encode several orientations and choices of marked coordinate. -/
theorem incidence_grid {k G V H R : Type} [Field k] [Fintype G] [Fintype V] [Fintype H]
    [Fintype R] {w : ℕ} (M : G → Matrix R H (MvPolynomial V k))
    (mark : G → Fin w → V) (hdim : Fintype.card V < Fintype.card R + w) :
    ∃ (B : MvPolynomial H k) (D : ℕ), B ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (c : H → K), aeval c B ≠ 0 → ∀ S : Finset K,
      (∀ z : Fin w → K, (∀ j, z j ∈ S) → Injective z → ∃ (g : G) (u : V → K),
        (∀ j, z j = u (mark g j)) ∧ Surjective (((M g).map (aeval u)).mulVec) ∧
          (M g).map (aeval u) *ᵥ c = 0) → S.card ≤ D := by
  classical
  let L := Fin (Fintype.card H - Fintype.card R)
  let I := G × (R ⊕ L ≃ H)
  let v := Fintype.equivFin (V ⊕ L)
  let h := Fintype.equivFin H
  let uX : V → MvPolynomial _ k := fun i => X (v (.inl i))
  let wX : L → MvPolynomial _ k := fun j => X (v (.inr j))
  let chart (i : I) : Fin w ⊕ Fin (Fintype.card H) → MvPolynomial _ k :=
    Sum.elim (uX ∘ mark i.1) (kernelOut ((M i.1).map (aeval uX)) i.2 wX ∘ h.symm)
  have hd (i : I) : Fintype.card (V ⊕ L) < w + Fintype.card H := by
    have := hdim
    have Hc := Fintype.card_congr i.2
    simp only [Fintype.card_sum] at Hc ⊢
    omega
  obtain ⟨B,D,hB,hgrid⟩ := RootedFiberGrid.generic_injective_grid_bound _ chart hd
  refine ⟨rename h.symm B, D, ?_, ?_⟩
  · simpa only [map_zero] using (rename_injective (R := k) h.symm h.symm.injective).ne hB
  intro K _ _ c hc S hcover
  rw [aeval_rename] at hc
  apply hgrid K (c ∘ h.symm) hc S
  intro z hz hi
  obtain ⟨g,u,hm,hs,he⟩ := hcover z hz hi
  obtain ⟨e,w',hout⟩ := exists_kernelOut ((M g).map (aeval u)) c hs he
  let q := Sum.elim u w' ∘ v.symm
  let φ := (aeval q : MvPolynomial _ k →ₐ[k] K).toRingHom
  have hu (j) : φ (uX j) = u j := by simp [φ, uX, q]
  have hw : φ ∘ wX = w' := funext fun j => by simp [φ, wX, q]
  have hmat : ((M g).map (aeval uX)).map φ = (M g).map (aeval u) := by
    ext i j
    change aeval q (aeval uX _) = _
    rw [comp_aeval_apply]
    exact congrArg (fun x : V → K => aeval x (M g i j)) (funext hu)
  refine ⟨(g,e), q, ?_⟩
  rintro (j|j)
  · exact (hm j).trans (hu _).symm
  · change c (h.symm j) = φ (kernelOut ((M g).map (aeval uX)) e wX (h.symm j))
    rw [map_kernelOut, hmat, hw]
    exact congrFun hout _

end AlgebraicLower571
