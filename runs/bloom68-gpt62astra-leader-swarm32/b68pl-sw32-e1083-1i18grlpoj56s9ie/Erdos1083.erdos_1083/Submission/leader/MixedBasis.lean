import Submission.MixedFrameField

/-! # Transcendence bases on a scalar extension of a constant component

If `W=k(x)` is linearly disjoint from the frame field `E` in `L=E(x)`, any
transcendence basis of `W/k` is a transcendence basis of `L/E`. Both fields and
the inclusion here are the *actual* embedded ones at the generic point.
-/

noncomputable section
namespace Erdos1083.MixedFrameField
open Set MvPolynomial Module
variable {k E L ι σ : Type*} [Field k] [Field E] [Field L]
  [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]

/-- Independence over the frame field in the other direction of linear disjointness. -/
theorem independent_left_of_disjoint (W : IntermediateField k L) (h : W.LinearDisjoint E)
    (z : ι → W) (hz : AlgebraicIndependent k z) : AlgebraicIndependent E (W.val ∘ z) := by
  have hi := (MvPolynomial.basisMonomials ι k).linearIndependent.map' (aeval z).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hz))
  have hi0 : LinearIndependent k (fun m : ι →₀ ℕ => m.prod fun i n => z i ^ n) := by
    simpa [coe_basisMonomials, Function.comp_def, aeval_monomial] using hi
  have hi' : LinearIndependent E (fun m : ι →₀ ℕ => m.prod fun j n => W.val (z j) ^ n) := by
    convert h.linearIndependent_left hi0 using 1
    ext1 m
    simp only [Function.comp_apply, map_finsuppProd, map_pow]
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hs : ∑ i ∈ p.support, p.coeff i • (i.prod fun j e => W.val (z j) ^ e) = 0 := by
    rw [← p.support_sum_monomial_coeff] at hp
    simpa only [map_sum, aeval_monomial, Algebra.smul_def, Function.comp_apply] using hp
  have hu := linearIndependent_iff'.mp hi' _ _ hs
  exact MvPolynomial.ext_iff.mpr fun m => by
    by_cases hm : m ∈ p.support
    · simpa using hu m hm
    · simpa using MvPolynomial.notMem_support_iff.mp hm

/-- On extending constants, `E(z)` contains the image of `k(z)`, so images of every
algebraic-over-`k(z)` point of `W` are still algebraic over `E(z)`. -/
theorem algebraic_over_adjoin_map (W : IntermediateField k L) (z : ι → W) (w : W)
    (hw : IsAlgebraic (IntermediateField.adjoin k (range z)) w) :
    IsAlgebraic (IntermediateField.adjoin E (range (W.val ∘ z))) (W.val w) := by
  let S := IntermediateField.adjoin E (range (W.val ∘ z))
  let D := IntermediateField.adjoin k (range z)
  have hDS : D ≤ (S.restrictScalars k).comap W.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin E _ (Set.mem_range_self i : (W.val ∘ z) i ∈ _)
  let f : D →+* S := (W.val.toRingHom.comp D.val.toRingHom).codRestrict S (fun t => hDS t.property)
  obtain ⟨p,hp,hz⟩ := hw
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  change Polynomial.eval₂ (W.val.toRingHom.comp (algebraMap D W)) (W.val w) p = 0
  exact (Polynomial.hom_eval₂ p (algebraMap D W) W.val.toRingHom w).symm.trans
    ((congrArg W.val hz).trans (map_zero _))

/-- Joint transcendence basis for physical and ambient mixed point fields. -/
theorem basis_left_of_disjoint (W : IntermediateField k L) (h : W.LinearDisjoint E)
    (x : σ → W) (hx : IntermediateField.adjoin E (range (W.val ∘ x)) = ⊤)
    (z : ι → W) (hz : IsTranscendenceBasis k z) : IsTranscendenceBasis E (W.val ∘ z) := by
  apply (independent_left_of_disjoint W h z hz.1).isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  let S := IntermediateField.adjoin E (range (W.val ∘ z))
  let C := (algebraicClosure S L).restrictScalars E
  have hc : IntermediateField.adjoin E (range (W.val ∘ x)) ≤ C := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_algebraicClosure_iff.mpr (algebraic_over_adjoin_map W z (x i) (hz.isAlgebraic_field.1 _))
  rw [hx] at hc
  exact ⟨fun t => mem_algebraicClosure_iff.mp (hc (IntermediateField.mem_top (x := t)))⟩

section Coordinates
variable (k)

/-- Intrinsic point-coordinate field in the common field `L`. -/
abbrev pointField (x : σ → L) := IntermediateField.adjoin k (range x)

/-- Physical coordinate viewed in its own point field. -/
def pointCoord (x : σ → L) (i : σ) : pointField k x :=
  ⟨x i, IntermediateField.subset_adjoin k _ (mem_range_self _)⟩

@[simp] theorem coe_pointCoord (x : σ → L) (i : σ) : (pointCoord k x i : L) = x i := rfl

/-- Adjoining the subtype coordinates inside their own point field is everything. -/
theorem adjoin_pointCoord (x : σ → L) :
    IntermediateField.adjoin k (range (pointCoord k x)) = ⊤ := by
  apply IntermediateField.lift_injective (pointField k x)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

/-- The point field is algebraic over its coordinate ring. -/
theorem algebraic_pointCoord (x : σ → L) :
    Algebra.IsAlgebraic (Algebra.adjoin k (range (pointCoord k x))) (pointField k x) := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  exact ⟨fun a => isAlgebraic_algebraMap (A:=pointField k x)
    (⟨a, by rw [adjoin_pointCoord]; trivial⟩ : IntermediateField.adjoin k (range (pointCoord k x)))⟩

end Coordinates

/-- A *finite* common transcendence basis, selected from the physical coordinates; no
field-mixing or dimension hypotheses beyond the evaluation-kernel base change. -/
theorem exists_mixed_basis [Finite σ] (x : σ → L) (I : Ideal (MvPolynomial σ k))
    (hI : RingHom.ker (aeval (R:=E) x).toRingHom = I.map (BaseChange.newCoeffs E))
    (hgen : IntermediateField.adjoin E (range x) = ⊤) :
    ∃ (j : ℕ) (z : Fin j → pointField k x),
      IsTranscendenceBasis k z ∧ IsTranscendenceBasis E ((pointField k x).val ∘ z) ∧
      range z ⊆ range (pointCoord k x) := by
  classical
  let := algebraic_pointCoord k x
  obtain ⟨s,hs,hz⟩ := exists_isTranscendenceBasis_subset (R:=k) (range (pointCoord k x))
  let := ((Set.finite_range _).subset hs).fintype
  let e := (Fintype.equivFin s).symm
  let z := Subtype.val ∘ e
  have hz' : IsTranscendenceBasis k z := IsTranscendenceBasis.comp_equiv e hz
  refine ⟨_, z, hz', basis_left_of_disjoint _ (linearlyDisjoint_of_ker_eq_map x I hI)
    (pointCoord k x) hgen z hz', ?_⟩
  rintro _ ⟨i,rfl⟩
  exact hs (e i).property

end Erdos1083.MixedFrameField
