import Submission.Proof.RectangleIncidenceClocks
import Submission.Proof.RectangleIncidenceGerms

/-! # Algebraic specialization without analytic branches

Keep an entire field `E` fixed, including any sheets already algebraic over the
unfrozen clocks. Replace selected independent elements by germs of `k`-valued
functions. Algebraic correspondences can then be specialized *simultaneously*.
-/
namespace Audit104.RectangleIncidence
noncomputable section
open Filter Set IntermediateField Germs
universe u
variable {k : Type*} {L : Type u} [Field k] [Field L] [Algebra k L]

private theorem match_basis {E M ι : Type*} [Field E] [Field M] [Algebra E L] [Algebra E M]
    [IsAlgClosed M] {v : ι → L} {w : ι → M} (hv : IsTranscendenceBasis E v)
    (hw : AlgebraicIndependent E w) : ∃ g : L →ₐ[E] M, ∀ j, g (v j) = w j := by
  let e := hv.1.aevalEquivField.symm.trans hw.aevalEquivField
  let h := (adjoin E (range w)).val.comp e.toAlgHom
  have := hv.isAlgebraic_field
  obtain ⟨g,hg⟩ := (IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := L)) h
  refine ⟨g,fun j ↦ ?_⟩
  let p := algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) (MvPolynomial.X j)
  have eq (u : ι → L) (hu : AlgebraicIndependent E u) : (hu.aevalEquivField p : L) = u j :=
    (hu.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X ..)
  have eq' : (hw.aevalEquivField p : M) = w j :=
    (hw.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X ..)
  have hh := AlgHom.congr_fun hg (hv.1.aevalEquivField p)
  change g (hv.1.aevalEquivField p : L) = (hw.aevalEquivField (hv.1.aevalEquivField.symm (hv.1.aevalEquivField p)) : M) at hh
  rwa [eq v hv.1,AlgEquiv.symm_apply_apply,eq'] at hh

/-- We can freeze any jointly independent family over `E`, where `E` is
fixed *pointwise*. In particular no automorphism can switch the first sheet. -/
theorem freeze [Infinite k] [IsAlgClosed L] (E : IntermediateField k L) {ι : Type*} {v : ι → L}
    (hv : AlgebraicIndependent E v) : ∃ (I : Type u) (U : Ultrafilter I) (g : L →+* Germ U.toFilter L),
      (∀ a ∈ E, g a = fixed U L a) ∧
      ∀ j, ∃ w : I → k, g (v j) = seq U L (fun t ↦ algebraMap k L (w t)) := by
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset hv.coe_range
  obtain ⟨U,w,hw⟩ := generic k L s
  let I := Finset (MvPolynomial s L)
  let := (fixed U L).toAlgebra
  let := ((fixed U L).comp (algebraMap E L)).toAlgebra
  have htower : IsScalarTower E L (Germ U.toFilter L) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosed (Germ U.toFilter L) := closed U
  let V (j : s) := seq U L (fun i ↦ algebraMap k L (w j i))
  have hV : AlgebraicIndependent L V := hw
  have hVE : AlgebraicIndependent E V := @AlgebraicIndependent.restrictScalars s E _ V _ _ _ L _ _ _ htower (algebraMap E L).injective hV
  obtain ⟨g,hg⟩ := match_basis hs hVE
  exact ⟨I,U,g.toRingHom,fun a ha ↦ g.commutes (⟨a,ha⟩ : E),fun j ↦
    ⟨w ⟨_,hsub ⟨j,rfl⟩⟩,hg ⟨_,hsub ⟨j,rfl⟩⟩⟩⟩

/-- If all generators land in an algebraically closed intermediate field,
so does every element algebraic over them. -/
private theorem lands {M : Type*} [Field M] [Algebra k M] (g : L →ₐ[k] M)
    (B : IntermediateField k M) [IsAlgClosed B] {s : Set L}
    (h : ∀ a ∈ s, g a ∈ B) {z : L} (hz : z ∈ acl k s) : g z ∈ B := by
  have le : adjoin k s ≤ B.comap g := adjoin_le_iff.mpr h
  let f : adjoin k s →ₐ[k] B := (g.comp (adjoin k s).val).codRestrict B.toSubalgebra (fun a ↦ le a.2)
  have halg := (mem_acl.mp hz).ringHom_of_comp_eq f.toRingHom g.toRingHom f.injective (RingHom.ext fun _ ↦ rfl)
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure B M)
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp (eq ▸ mem_algebraicClosure_iff.mpr halg)
  exact hb ▸ b.2

/-- Algebraicity propagates membership in the field of germs represented by
functions into `A`. Only a **single** ultrafilter-large specialization will be
needed at the end. -/
theorem freeze_lands {I : Type*} (U : Ultrafilter I) (g : L →+* Germ U.toFilter L)
    (hg : ∀ c : k, g (algebraMap k L c) = fixed U L (algebraMap k L c))
    (A : IntermediateField k L) [IsAlgClosed A] {s : Set L}
    (h : ∀ a ∈ s, ∃ w : I → A, g a = seq U L (fun t ↦ (w t : L))) {z : L}
    (hz : z ∈ acl k s) : ∃ w : I → A, g z = seq U L (fun t ↦ (w t : L)) := by
  let G := Germ U.toFilter L
  let J := Germ U.toFilter A
  let := ((fixed U L).comp (algebraMap k L)).toAlgebra
  let := ((fixed U A).comp (algebraMap k A)).toAlgebra
  let Gg : L →ₐ[k] G := ⟨g,hg⟩
  let inc : J →ₐ[k] G := ⟨Germs.map U A.val.toRingHom,fun _ ↦ rfl⟩
  let B := inc.fieldRange
  have : IsAlgClosed J := closed U
  have : IsAlgClosed B := IsAlgClosed.of_ringEquiv J B (AlgEquiv.ofInjectiveField inc).toRingEquiv
  have hh : Gg z ∈ B := lands Gg B (fun a ha ↦ by
    obtain ⟨w,hw⟩ := h a ha; exact ⟨seq U A w,hw.symm⟩) hz
  obtain ⟨b,hb⟩ := hh
  obtain ⟨w,hw⟩ : ∃ w : I → A, seq U A w = b := Quotient.exists_rep _
  exact ⟨w,(hw ▸ hb).symm⟩

end
end Audit104.RectangleIncidence
