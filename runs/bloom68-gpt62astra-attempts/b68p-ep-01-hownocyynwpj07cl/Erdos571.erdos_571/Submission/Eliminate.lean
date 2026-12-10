import Submission.Interfaces

/-!
# Elimination on full-rank matrix charts

A chart orders the columns as pivots followed by free columns. Its parameters are the
original variables and the coefficients in those free columns. The adjugate expresses all
coordinates with a common denominator, the pivot determinant. Working in the localization at
this one denominator gives both algebraic dependence and specialization at every point of the
chart. The product of the chart relations then works on the whole full-rank locus.
-/
open Finset MvPolynomial Matrix
namespace Erdos571.Work

/-- A spanning column family contains a basis; label it by the rows and label its complement. -/
private theorem existsPivotChart {I B K : Type} [Field K] [Fintype I] [Fintype B] [DecidableEq I]
    (A : Matrix I B K) (h : Function.Surjective A.mulVec) :
    ∃ e : (I ⊕ Fin (Fintype.card B - Fintype.card I)) ≃ B,
      (A.submatrix id (fun i => e (.inl i))).det ≠ 0 := by
  classical
  obtain ⟨J, a, ha, hspan, hind⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective a ha
  have hrange : A.mulVecLin.range = ⊤ := LinearMap.range_eq_top.mpr h
  let basis := Module.Basis.mk hind (by rw [hspan, ← A.range_mulVecLin, hrange])
  let q : I ≃ J := Fintype.equivOfCardEq <|
    (Module.finrank_pi K).symm.trans (Module.finrank_eq_card_basis basis)
  let p : I ↪ B := q.toEmbedding.trans ⟨a, ha⟩
  let S := Set.range p
  let N := ↥(Sᶜ : Set B)
  have hc : Fintype.card N = Fintype.card B - Fintype.card I := by
    rw [show Fintype.card N = Fintype.card B - Fintype.card S from Fintype.card_compl_set S,
      Fintype.card_congr (Equiv.ofInjective p p.injective).symm]
  let r : Fin (Fintype.card B - Fintype.card I) ≃ N := Fintype.equivOfCardEq (by simpa using hc.symm)
  let e := ((Equiv.ofInjective p p.injective).sumCongr r).trans (Equiv.Set.sumCompl S)
  refine ⟨e, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  exact hind.comp q q.injective

/-- More rational functions than parameters satisfy a polynomial relation. Using the
localization away from `d` ensures the relation specializes whenever `g d ≠ 0`. -/
private theorem ratioRelation {S T : Type} [Fintype S] [Fintype T]
    (hlt : Fintype.card S < Fintype.card T)
    (d : MvPolynomial S BaseField) (a : T → MvPolynomial S BaseField) :
    ∃ P : MvPolynomial T BaseField, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra BaseField K] (g : MvPolynomial S BaseField →ₐ[BaseField] K)
        (y : T → K), g d ≠ 0 → (∀ t, g (a t) = g d * y t) → aeval y P = 0 := by
  classical
  by_cases hd : d = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    intro K _ _ g y hg
    exact (hg (by simp [hd])).elim
  let R := MvPolynomial S BaseField
  let L := Localization.Away d
  have : IsDomain L := Localization.Away.isDomain hd
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr <|
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have : Algebra.IsAlgebraic R L := IsLocalization.isAlgebraic L (Submonoid.powers d)
  let u : T → L := fun t => IsLocalization.Away.invSelf d * algebraMap R L (a t)
  have hdep : ¬ AlgebraicIndependent BaseField u := by
    intro hu
    have hb := (IsTranscendenceBasis.mvPolynomial S BaseField).algebraMap_comp (A := L)
    have hle := hu.cardinalMk_le_trdeg.trans_eq hb.cardinalMk_eq_trdeg.symm
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype] at hle
    exact (Nat.not_le_of_lt hlt) (by exact_mod_cast hle)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨P, hP, hne⟩ := hdep
  refine ⟨P, hne, ?_⟩
  intro K _ _ g y hg hy
  let f : L →ₐ[BaseField] K := IsLocalization.Away.liftAlgHom d (isUnit_iff_ne_zero.mpr hg)
  have hcomp (r : R) : f (algebraMap R L r) = g r :=
    IsLocalization.Away.lift_eq d (g := g.toRingHom) (isUnit_iff_ne_zero.mpr hg) r
  have hspec : (fun t => f (u t)) = y := by
    funext t
    apply mul_left_cancel₀ hg
    have h : algebraMap R L d * u t = algebraMap R L (a t) := by
      simp only [u, ← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
    simpa only [map_mul, hcomp, hy] using congrArg f h
  rw [← hspec, ← comp_aeval_apply, hP, map_zero]

/-- Specialized Cramer numerators give the actual coordinates times the determinant. -/
private theorem specializeAdjugate {I R K : Type} [Fintype I] [DecidableEq I] [CommRing R] [CommRing K]
    (g : R →+* K) (A : Matrix I I R) (b : I → R) (v : I → K)
    (hv : g ∘ b = (g.mapMatrix A) *ᵥ v) (i : I) :
    g ((A.adjugate *ᵥ b) i) = g A.det * v i := by
  rw [g.map_mulVec]
  change (g.mapMatrix A.adjugate *ᵥ (g ∘ b)) i = _
  rw [g.map_adjugate, hv, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, g.map_det]
  rfl

/-- Eliminate the pivot coefficients on one chart, keeping the nonpivot coefficients formal. -/
private theorem chartRelation {V H B I N Z : Type} [Fintype V] [Fintype H] [Fintype B] [Fintype I]
    [Fintype N] [Fintype Z] [DecidableEq I] (e : I ⊕ N ≃ B)
    (hlt : Fintype.card (V ⊕ (H × N)) < Fintype.card ((H × B) ⊕ Z))
    (M : I → B → MvPolynomial V BaseField) (rhs : H → I → MvPolynomial V BaseField)
    (out : Z → MvPolynomial V BaseField) :
    ∃ P : MvPolynomial ((H × B) ⊕ Z) BaseField, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra BaseField K] (x : V → K) (c : H × B → K),
        (Matrix.of fun i j => aeval x (M i (e (.inl j)))).det ≠ 0 →
        (∀ h i, ∑ t, aeval x (M i t) * c (h, t) = aeval x (rhs h i)) →
        aeval (Sum.elim c (fun z => aeval x (out z))) P = 0 := by
  classical
  let R := MvPolynomial (V ⊕ (H × N)) BaseField
  let incl : MvPolynomial V BaseField →ₐ[BaseField] R := rename Sum.inl
  let A : Matrix I I R := Matrix.of fun i j => incl (M i (e (.inl j)))
  let free (h : H) (n : N) : R := X (.inr (h, n))
  let res (h : H) (i : I) := incl (rhs h i) - ∑ n, incl (M i (e (.inr n))) * free h n
  -- Give every coordinate the same denominator, including free coefficients and outputs.
  let num : ((H × B) ⊕ Z) → R := Sum.elim
    (fun hb => Sum.elim (A.adjugate *ᵥ res hb.1) (fun n => A.det * free hb.1 n) (e.symm hb.2))
    (fun z => A.det * incl (out z))
  obtain ⟨P, hP, hspec⟩ := ratioRelation hlt A.det num
  refine ⟨P, hP, ?_⟩
  intro K _ _ x c hdet heq
  let g : R →ₐ[BaseField] K := aeval (Sum.elim x (fun hn : H × N => c (hn.1, e (.inr hn.2))))
  have hpoly (p : MvPolynomial V BaseField) : g (incl p) = aeval x p := aeval_rename _ _ _
  have hfree (h n) : g (free h n) = c (h, e (.inr n)) := aeval_X _ _
  have hmatrix : g.toRingHom.mapMatrix A = Matrix.of fun i j => aeval x (M i (e (.inl j))) := by
    ext i j
    exact hpoly _
  have hd : g A.det ≠ 0 := by
    change g.toRingHom A.det ≠ 0
    rwa [g.toRingHom.map_det, hmatrix]
  have hres (h : H) : g.toRingHom ∘ res h = g.toRingHom.mapMatrix A *ᵥ fun j => c (h, e (.inl j)) := by
    funext i
    change g (incl (rhs h i) - ∑ n, incl (M i (e (.inr n))) * free h n) = _
    simp only [hmatrix, map_sub, map_sum, map_mul, hpoly, hfree, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    apply sub_eq_of_eq_add
    exact (heq h i).symm.trans ((e.sum_comp (fun t => aeval x (M i t) * c (h, t))).symm.trans
      (Fintype.sum_sum_type _))
  apply hspec K g _ hd
  rintro (⟨h, t⟩ | z)
  · obtain ⟨s, rfl⟩ := e.surjective t
    cases s with
    | inl j =>
      simp only [num, Sum.elim_inl, Equiv.symm_apply_apply]
      exact specializeAdjugate g.toRingHom A (res h) (fun j => c (h, e (.inl j))) (hres h) j
    | inr n => simp only [num, Sum.elim_inl, Equiv.symm_apply_apply, Sum.elim_inr, map_mul, hfree]
  · simp only [num, Sum.elim_inr, map_mul, hpoly]

/-- A single nonzero relation eliminates all full-rank solutions of the system. -/
theorem elimination : ElimLaw := by
  classical
  intro V H B I Z _ _ _ _ _ hlt M rhs out
  let N := Fin (Fintype.card B - Fintype.card I)
  have hcount : Fintype.card (V ⊕ (H × N)) < Fintype.card ((H × B) ⊕ Z) := by
    simpa only [N, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hlt
  choose P hP hspec using fun (e : I ⊕ N ≃ B) => chartRelation e hcount M rhs out
  refine ⟨∏ e, P e, Finset.prod_ne_zero_iff.mpr (fun e _ => hP e), ?_⟩
  intro K _ _ x c hsurj heq
  let A : Matrix I B K := Matrix.of fun i t => aeval x (M i t)
  obtain ⟨e, hdet⟩ := existsPivotChart A hsurj
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ e) (hspec e K x c hdet heq)

end Erdos571.Work
