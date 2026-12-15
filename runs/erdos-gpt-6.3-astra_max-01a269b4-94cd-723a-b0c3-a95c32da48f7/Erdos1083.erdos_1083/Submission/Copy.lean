import Submission.Rank

/-! # Countable bases and fresh copies in field extensions -/

noncomputable section
namespace Erdos1083

variable {K : Type} [Field K]

open Cardinal in
theorem count_adj (F : Subfield K) (hF : Countable F) (s : Finset K) : Countable (adj F s) :=
  mk_le_aleph0_iff.mp <| (IntermediateField.cardinalMk_adjoin_le F (s : Set K)).trans
    (max_le (max_le (mk_le_aleph0_iff.mpr hF) mk_le_aleph0) le_rfl)

open Cardinal in
theorem count_acl (F : Subfield K) (hF : Countable F) : Countable (acl F) :=
  mk_le_aleph0_iff.mp <| (Algebra.IsAlgebraic.cardinalMk_le_max F (algebraicClosure F K)).trans
    (max_le (mk_le_aleph0_iff.mpr hF) le_rfl)

/-- Any uncountable subfield contains arbitrarily long tuples algebraically independent
over a given countable subfield, whether or not it contains the latter. -/
theorem fresh_ai {F G : Subfield K} (hF : Countable F) (hG : Uncountable G)
    (I : Type) [Fintype I] : ∃ x : I → K, (∀ i, x i ∈ G) ∧ AlgebraicIndependent F x := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F K).exists_isBasis (G : Set K)
  obtain ⟨hi, sub, alg⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hinf : B.Infinite := by
    intro h
    have hs : (G : Set K) ⊆ acl (adj F h.toFinset) := by
      intro x hx
      rw [SetLike.mem_coe, acl_iff, adj, h.coe_toFinset]
      exact IntermediateField.isAlgebraic_adjoin_iff.mpr (alg x hx)
    exact hG.not_countable (Set.Countable.mono hs (count_acl _ (count_adj F hF h.toFinset)))
  have := hinf.to_subtype
  obtain ⟨e⟩ : Nonempty (I ↪ B) := (Cardinal.le_def I B).mp
    (Cardinal.mk_lt_aleph0.le.trans (Cardinal.aleph0_le_mk B))
  exact ⟨Subtype.val ∘ e, fun i ↦ sub (e i).2, hi.comp e e.injective⟩

/-- Fix a finite tuple of generators and regard the base field as the varying set in
the algebraic matroid. -/
private theorem closure_subfield (u : Finset K) (F : Subfield K) :
    (AlgebraicIndependent.matroid (Subfield.closure (u : Set K)) K).closure (F : Set K) =
      (acl (adj F u) : Set K) := by
  let B := Subfield.closure (u : Set K)
  have h : (IntermediateField.adjoin B (F : Set K)).toSubfield = adj F u := by
    simp [B, adj, Subfield.algebraMap_ofSubfield, Subfield.closure_union, sup_comm]
  rw [AlgebraicIndependent.matroid_closure_eq, ← h]
  ext x
  rw [SetLike.mem_coe, Subalgebra.mem_algebraicClosure, SetLike.mem_coe, acl_iff]
  exact IntermediateField.isAlgebraic_adjoin_iff.symm

/-- The rank of a finite set can already be computed over a countable subfield
containing any prescribed finite set of parameters. -/
theorem small_base (F : Subfield K) (s t : Finset K) (ht : ∀ x ∈ t, x ∈ F) :
    ∃ H : Subfield K, Countable H ∧ H ≤ F ∧ (∀ x ∈ t, x ∈ H) ∧ rk H s = rk F s := by
  obtain ⟨b, -, -, span⟩ := rk_basis F s
  let M := AlgebraicIndependent.matroid (Subfield.closure (vals b : Set K)) K
  have hs : (s : Set K) ⊆ M.closure (F : Set K) := by
    rw [closure_subfield]
    exact fun _ hx ↦ span _ hx
  obtain ⟨A, hA, hfin, -, hcl⟩ :=
    Matroid.exists_subset_finite_closure_of_subset_closure s.finite_toSet hs
  let H := Subfield.closure (A ∪ (t : Set K))
  have hHF : H ≤ F := Subfield.closure_le.mpr (Set.union_subset hA (fun _ hx ↦ ht _ hx))
  refine ⟨H, ?_, hHF, fun _ hx ↦ Subfield.subset_closure (.inr hx), ?_⟩
  · have := (hfin.union t.finite_toSet).to_subtype
    exact Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl))
  · have hs' : (s : Set K) ⊆ M.closure (H : Set K) :=
      hcl.trans (M.closure_mono (fun _ hx ↦ Subfield.subset_closure (.inl hx)))
    rw [closure_subfield] at hs'
    refine le_antisymm ((rk_le fun _ hx ↦ hs' hx).trans ?_) (rk_anti hHF s)
    simpa using rk_vals_le H b

/-- An assignment of a transcendence basis to any independent family extends to an
embedding of the whole field. The target family need not be maximal. -/
private theorem map_basis [IsAlgClosed K] {F : Subfield K} {I : Type} {v w : I → K}
    (hv : IsTranscendenceBasis F v) (hw : AlgebraicIndependent F w) :
    ∃ σ : K →ₐ[F] K, σ ∘ v = w := by
  let e := hv.1.aevalEquivField.symm.trans hw.aevalEquivField
  let f := (IntermediateField.adjoin F (Set.range w)).val.comp e.toAlgHom
  have := hv.isAlgebraic_field
  obtain ⟨σ, hσ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := K) f
  refine ⟨σ, ?_⟩
  funext i
  let p : FractionRing (MvPolynomial I F) :=
    algebraMap (MvPolynomial I F) _ (MvPolynomial.X i)
  have he := AlgHom.congr_fun hσ (hv.1.aevalEquivField p)
  change σ (hv.1.aevalEquivField p) =
    hw.aevalEquivField (hv.1.aevalEquivField.symm (hv.1.aevalEquivField p)) at he
  rw [AlgEquiv.symm_apply_apply] at he
  simpa only [Function.comp_apply, p, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
    MvPolynomial.aeval_X] using he

/-- Move an independent family so that it stays independent over a larger countable base.
There is room for the entire source basis inside a basis over the larger field. -/
private theorem move_ai [IsAlgClosed K] [Uncountable K] {F H : Subfield K}
    (h : F ≤ H) (hH : Countable H) {I : Type} {x : I → K} (hi : AlgebraicIndependent F x) :
    ∃ σ : K →ₐ[F] K, AlgebraicIndependent H (σ ∘ x) := by
  obtain ⟨B, hB, hv⟩ := exists_isTranscendenceBasis_superset hi.coe_range
  obtain ⟨C, hC⟩ := exists_isTranscendenceBasis H K
  obtain ⟨e⟩ : Nonempty (K ≃ C) := Cardinal.eq.mp
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hC
      (Cardinal.mk_le_aleph0_iff.mpr hH) Cardinal.aleph0_lt_mk)
  let w : B → K := Subtype.val ∘ e ∘ Subtype.val
  have hwH : AlgebraicIndependent (Subfield.extendScalars h) w :=
    hC.1.comp _ (e.injective.comp Subtype.val_injective)
  have hw : AlgebraicIndependent F w := AlgebraicIndependent.restrictScalars
    (algebraMap F (Subfield.extendScalars h)).injective hwH
  obtain ⟨σ, hσ⟩ := map_basis hv hw
  rw [← hσ] at hwH
  exact ⟨σ, hwH.comp (fun i ↦ ⟨x i, hB (Set.mem_range_self i)⟩)
    (fun _ _ he ↦ hi.injective (congrArg Subtype.val he))⟩

open scoped Classical in
/-- Embed a copy of `s` over `F` with no rank loss upon adjoining `t`. -/
theorem fresh_copy [IsAlgClosed K] [Uncountable K] {F : Subfield K} (hF : Countable F)
    (s t : Finset K) : ∃ σ : K →+* K, (∀ x ∈ F, σ x = x) ∧
      rk (adj F t) (s.image σ) = rk F s := by
  obtain ⟨b, hb, hi, -⟩ := rk_basis F s
  obtain ⟨σ, hi'⟩ := move_ai (le_adj F t) (count_adj F hF t) hi
  have fix : ∀ x ∈ F, σ.toRingHom x = x := fun x hx ↦ σ.commutes ⟨x, hx⟩
  refine ⟨σ.toRingHom, fix, le_antisymm ?_ ?_⟩
  · rw [← rk_map σ.toRingHom F s]
    apply rk_anti
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.mp hx
    rw [fix _ hy]
    exact le_adj F t hy
  · have sub : vals (σ ∘ b) ⊆ s.image σ.toRingHom := by
      intro x hx
      obtain ⟨i, rfl⟩ := (mem_vals _ _).mp hx
      exact Finset.mem_image_of_mem σ.toRingHom (hb i)
    simpa only [rk_vals_eq.mpr hi', Fintype.card_fin] using rk_mono (F := adj F t) sub

end Erdos1083
