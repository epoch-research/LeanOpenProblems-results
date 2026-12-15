import Submission.Dim

/-! # Rank of finite sets in a field extension -/

noncomputable section
namespace Erdos1083

variable {K : Type} [Field K]

theorem le_adj (F : Subfield K) (s : Finset K) : F ≤ adj F s := by
  intro x hx
  exact (IntermediateField.adjoin F (s : Set K)).algebraMap_mem ⟨x, hx⟩

theorem mem_adj {F : Subfield K} {s : Finset K} {x : K} (hx : x ∈ s) : x ∈ adj F s := by
  unfold adj
  rw [IntermediateField.mem_toSubfield]
  exact IntermediateField.subset_adjoin F (s : Set K) hx

theorem adj_le {F G : Subfield K} {s : Finset K} (h : F ≤ G) (hs : ∀ x ∈ s, x ∈ G) :
    adj F s ≤ G := by
  unfold adj
  exact IntermediateField.adjoin_le_subfield F (s : Set K) (by rintro _ ⟨x, rfl⟩; exact h x.2) (fun _ ↦ hs _)

open scoped Classical in
private theorem adjoin_union (F : Subfield K) (s t : Finset K) :
    IntermediateField.adjoin F (↑(s ∪ t) : Set K) = IntermediateField.restrictScalars F
      (IntermediateField.adjoin (IntermediateField.adjoin F (s : Set K)) (t : Set K)) := by
  rw [Finset.coe_union, IntermediateField.adjoin_union,
    IntermediateField.restrictScalars_adjoin_eq_sup]

open scoped Classical in
theorem adj_union (F : Subfield K) (s t : Finset K) : adj F (s ∪ t) = adj (adj F s) t :=
  congrArg IntermediateField.toSubfield (adjoin_union F s t)

theorem acl_iff {F : Subfield K} {x : K} : x ∈ acl F ↔ IsAlgebraic F x :=
  mem_algebraicClosure_iff

theorem le_acl (F : Subfield K) : F ≤ acl F :=
  fun x hx ↦ (algebraicClosure F K).algebraMap_mem ⟨x, hx⟩

theorem acl_mono {F G : Subfield K} (h : F ≤ G) : acl F ≤ acl G :=
  algebraicClosure.le_restrictScalars F (Subfield.extendScalars h) K

theorem acl_acl (F : Subfield K) : acl (acl F) = acl F :=
  congrArg IntermediateField.toSubfield
    (algebraicClosure.eq_restrictScalars_of_isAlgebraic F (algebraicClosure F K) K).symm

/-- A finite generating tuple bounds the transcendence degree, with equality exactly
when the tuple is algebraically independent. -/
private theorem trdeg_range {ι : Type} [Fintype ι] (F : Subfield K) (x : ι → K) :
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range x)) ≤ Cardinal.mk ι ∧
      (Algebra.trdeg F (IntermediateField.adjoin F (Set.range x)) = Cardinal.mk ι ↔
        AlgebraicIndependent F x) := by
  let E := IntermediateField.adjoin F (Set.range x)
  let y : ι → E := fun i ↦ ⟨x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  have top : IntermediateField.adjoin F (Set.range y) = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin, ← Set.range_comp, IntermediateField.lift_top]
    rfl
  have alg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range y)) E := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, top]
    infer_instance
  refine ⟨(Algebra.IsAlgebraic.trdeg_le_cardinalMk F (Set.range y)).trans Cardinal.mk_range_le, ?_⟩
  change Algebra.trdeg F E = Cardinal.mk ι ↔ AlgebraicIndependent F (E.val ∘ y)
  rw [E.val.algebraicIndependent_iff E.val.injective]
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  exact ⟨fun h ↦ (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F y h.ge).1,
    fun h ↦ (h.isTranscendenceBasis_iff_isAlgebraic.mpr alg).cardinalMk_eq_trdeg.symm⟩

private theorem trdeg_finset (F : Subfield K) (s : Finset K) :
    Algebra.trdeg F (IntermediateField.adjoin F (s : Set K)) ≤ Cardinal.mk s := by
  rw [← Subtype.range_coe (s := (s : Set K))]
  exact (trdeg_range F ((↑) : ↥(s : Set K) → K)).1

theorem rk_le_card (F : Subfield K) (s : Finset K) : rk F s ≤ s.card := by
  simpa [rk] using Cardinal.toNat_le_toNat (trdeg_finset F s) Cardinal.mk_lt_aleph0

theorem rk_vals_le {ι : Type} [Fintype ι] (F : Subfield K) (x : ι → K) :
    rk F (vals x) ≤ Fintype.card ι := by
  rw [rk, coe_vals]
  simpa using Cardinal.toNat_le_toNat (trdeg_range F x).1 Cardinal.mk_lt_aleph0

theorem rk_vals_eq {ι : Type} [Fintype ι] {F : Subfield K} {x : ι → K} :
    rk F (vals x) = Fintype.card ι ↔ AlgebraicIndependent F x := by
  rw [rk, coe_vals, ← Cardinal.mk_toNat_eq_card]
  obtain ⟨le, eq⟩ := trdeg_range F x
  exact (Cardinal.toNat_inj_of_lt_aleph0 (le.trans_lt Cardinal.mk_lt_aleph0)
    Cardinal.mk_lt_aleph0).trans eq

open scoped Classical in
theorem rk_union (F : Subfield K) (s t : Finset K) :
    rk F (s ∪ t) = rk F s + rk (adj F s) t := by
  let E := IntermediateField.adjoin F (s : Set K)
  let D := IntermediateField.adjoin E (t : Set K)
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  have : FaithfulSMul E D := (faithfulSMul_iff_algebraMap_injective E D).2 (algebraMap E D).injective
  have h := trdeg_add_eq F E (A := D)
  unfold rk
  rw [adjoin_union]
  change (Algebra.trdeg F D).toNat = (Algebra.trdeg F E).toNat + (Algebra.trdeg E D).toNat
  rw [← h]
  exact Cardinal.toNat_add ((trdeg_finset F s).trans_lt Cardinal.mk_lt_aleph0)
    ((trdeg_finset (adj F s) t).trans_lt Cardinal.mk_lt_aleph0)

theorem rk_zero {F : Subfield K} {s : Finset K} :
    rk F s = 0 ↔ ∀ x ∈ s, x ∈ acl F := by
  rw [rk, Cardinal.toNat_eq_zero,
    or_iff_left ((trdeg_finset F s).trans_lt Cardinal.mk_lt_aleph0).not_ge,
    trdeg_eq_zero_iff, IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [Finset.mem_coe, acl_iff]

theorem rk_mono {F : Subfield K} {s t : Finset K} (h : s ⊆ t) : rk F s ≤ rk F t := by
  classical
  simpa only [← rk_union, Finset.union_eq_right.mpr h] using
    Nat.le_add_right (rk F s) (rk (adj F s) t)

theorem rk_le {F : Subfield K} {s t : Finset K} (h : ∀ x ∈ s, x ∈ acl (adj F t)) :
    rk F s ≤ rk F t := by
  classical
  calc
    rk F s ≤ rk F (t ∪ s) := rk_mono (Finset.subset_union_right ..)
    _ = rk F t := by rw [rk_union, rk_zero.mpr h, add_zero]

private theorem card_le_rk {ι : Type} [Fintype ι] {F : Subfield K} {s : Finset K} {x : ι → K}
    (hi : AlgebraicIndependent F x) (h : ∀ i, x i ∈ s) : Fintype.card ι ≤ rk F s := by
  rw [← rk_vals_eq.mpr hi]
  apply rk_mono
  intro y hy
  obtain ⟨i, rfl⟩ := (mem_vals x y).mp hy
  exact h i

theorem rk_basis (F : Subfield K) (s : Finset K) :
    ∃ b : Fin (rk F s) → K, (∀ i, b i ∈ s) ∧ AlgebraicIndependent F b ∧
      ∀ x ∈ s, x ∈ acl (adj F (vals b)) := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid F K).exists_isBasis (s : Set K)
  obtain ⟨hi, sub, alg⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  let := (s.finite_toSet.subset sub).fintype
  change AlgebraicIndependent F ((↑) : B → K) at hi
  have span {t : Finset K} (ht : (t : Set K) = B) : ∀ x ∈ s, x ∈ acl (adj F t) := by
    intro x hx
    rw [acl_iff, adj, ht]
    exact IntermediateField.isAlgebraic_adjoin_iff.mpr (alg x hx)
  have hc : Fintype.card B = rk F s := by
    refine (card_le_rk hi (fun i ↦ sub i.2)).antisymm ?_
    rw [← rk_vals_eq.mpr hi]
    exact rk_le (span (by rw [coe_vals, Subtype.range_coe]))
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨Subtype.val ∘ e, fun i ↦ sub (e i).2, hi.comp e e.injective, span ?_⟩
  rw [coe_vals, e.surjective.range_comp, Subtype.range_coe]

theorem rk_anti {F G : Subfield K} (h : F ≤ G) (s : Finset K) : rk G s ≤ rk F s := by
  obtain ⟨b, hb, hi, -⟩ := rk_basis G s
  change AlgebraicIndependent (Subfield.extendScalars h) b at hi
  have hi' : AlgebraicIndependent F b :=
    AlgebraicIndependent.restrictScalars (algebraMap F (Subfield.extendScalars h)).injective hi
  simpa using card_le_rk hi' hb

theorem rk_acl (F : Subfield K) (s : Finset K) : rk (acl F) s = rk F s := by
  refine (rk_anti (le_acl F) s).antisymm ?_
  obtain ⟨b, hb, hi, -⟩ := rk_basis F s
  have hi' : AlgebraicIndependent (acl F) b := hi.extendScalars (algebraicClosure F K)
  simpa using card_le_rk hi' hb

open scoped Classical in
theorem rk_map {L : Type} [Field L] (φ : K →+* L) (F : Subfield K) (s : Finset K) :
    rk (F.map φ) (s.image φ) = rk F s := by
  let ψ : F →+* F.map φ := (φ.comp F.subtype).codRestrict (F.map φ)
    (fun x ↦ (Subfield.map_mem_map φ).mpr x.2)
  have surj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, hx, hy⟩ := Subfield.mem_map.mp y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hy⟩
  have comm : (algebraMap (F.map φ) L).comp ψ = φ.comp (algebraMap F K) := rfl
  apply le_antisymm
  · obtain ⟨b, hb, hi, -⟩ := rk_basis (F.map φ) (s.image φ)
    choose x hx he using fun i ↦ Finset.mem_image.mp (hb i)
    rw [← show φ ∘ x = b from funext he] at hi
    simpa using card_le_rk (hi.of_ringHom_of_comp_eq ψ φ ψ.injective comm) hx
  · obtain ⟨b, hb, hi, -⟩ := rk_basis F s
    simpa using card_le_rk (hi.ringHom_of_comp_eq ψ φ surj φ.injective comm)
      (fun i ↦ Finset.mem_image_of_mem φ (hb i))

end Erdos1083
