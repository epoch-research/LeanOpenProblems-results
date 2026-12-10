import Submission.FoldMatcherField
noncomputable section
open Polynomial
open scoped IntermediateField
namespace Erdos104.FoldMatcher
variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
theorem isAlgebraic_mono {D E : IntermediateField k K} (h : D ≤ E) {x : K}
    (hx : IsAlgebraic D x) : IsAlgebraic E x := by
  let := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower D E K := IsScalarTower.of_algebraMap_eq' rfl
  exact hx.tower_top E
variable (k) in
abbrev pairField (b c : K) := IntermediateField.adjoin k ({b, c} : Set K)
theorem isAlgebraic_coe_unary {V : IntermediateField k K} {x v : V} (hv : IsAlgebraic k⟮x⟯ v) :
    IsAlgebraic k⟮(x : K)⟯ (v : K) := by
  have hm : k⟮x⟯.map V.val = k⟮(x : K)⟯ := by rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e := (k⟮x⟯.equivMap V.val).trans (IntermediateField.equivOfEq hm)
  exact hv.ringHom_of_comp_eq e.toRingHom V.val.toRingHom e.injective (RingHom.ext fun _ => rfl)
theorem algebraic_union_of_unary {sB sC : Set K} (b : IntermediateField.adjoin k sB)
    (c : IntermediateField.adjoin k sC) (hV : ∀ v : IntermediateField.adjoin k sB, IsAlgebraic k⟮b⟯ v)
    (hW : ∀ w : IntermediateField.adjoin k sC, IsAlgebraic k⟮c⟯ w) :
    ∀ x ∈ sB ∪ sC, IsAlgebraic (pairField k (b : K) (c : K)) x := by
  have hB : k⟮(b : K)⟯ ≤ pairField k (b : K) (c : K) :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin k _ (by simp))
  have hC : k⟮(c : K)⟯ ≤ pairField k (b : K) (c : K) :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin k _ (by simp))
  rintro x (hx | hx)
  · exact isAlgebraic_mono hB (isAlgebraic_coe_unary (x := b) (hV ⟨x, IntermediateField.subset_adjoin k _ hx⟩))
  · exact isAlgebraic_mono hC (isAlgebraic_coe_unary (x := c) (hW ⟨x, IntermediateField.subset_adjoin k _ hx⟩))
variable (k) in
abbrev jointField (a b c : K) (s : Set K) := IntermediateField.adjoin k (({a, b, c} : Set K) ∪ s)
variable (k) in
def tripleToJoint (a b c : K) (s : Set K) : tripleField k a b c →ₐ[k] jointField k a b c s :=
  IntermediateField.inclusion (IntermediateField.adjoin.mono k _ _ Set.subset_union_left)
theorem extend_joint [IsAlgClosed L] {a b c : K} (s : Set K) (f : tripleField k a b c →ₐ[k] L)
    (hs : ∀ x ∈ s, IsAlgebraic (tripleField k a b c) x) :
    ∃ φ : jointField k a b c s →ₐ[k] L, φ.comp (tripleToJoint k a b c s) = f := by
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_adjoin_of_splits' (S := s) f
    (fun x hx => ⟨(hs x hx).isIntegral, IsAlgClosed.splits _⟩)
  let e := IntermediateField.equivOfEq (IntermediateField.adjoin_adjoin_left k ({a, b, c} : Set K) s)
  exact ⟨ψ.comp e.symm.toAlgHom, AlgHom.ext (fun x => DFunLike.congr_fun hψ x)⟩
theorem exists_match_joint [IsAlgClosed L] {H : Tri k} (hir : Irreducible H) {a b c : K} {p q r : L}
    (habc : eval3 (algebraMap k K) a b c H = 0) (hpqr : eval3 (algebraMap k L) p q r H = 0)
    (hK : HasIndependentPair k a b c) (hL : HasIndependentPair k p q r)
    (s : Set K) (hs : ∀ x ∈ s, IsAlgebraic (pairField k b c) x) :
    ∃ φ : jointField k a b c s →ₐ[k] L,
      φ (tripleToJoint k a b c s (genA k a b c)) = p ∧
      φ (tripleToJoint k a b c s (genB k a b c)) = q ∧
      φ (tripleToJoint k a b c s (genC k a b c)) = r := by
  have hle : pairField k b c ≤ tripleField k a b c :=
    IntermediateField.adjoin.mono k _ _ (Set.subset_insert _ _)
  obtain ⟨e, ha, hb, hc⟩ := exists_tripleEquiv hir habc hpqr hK hL
  obtain ⟨φ, hφ⟩ := extend_joint s ((tripleField k p q r).val.comp e.toAlgHom)
    (fun x hx => isAlgebraic_mono hle (hs x hx))
  exact ⟨φ, (DFunLike.congr_fun hφ (genA k a b c)).trans (congrArg Subtype.val ha),
    (DFunLike.congr_fun hφ (genB k a b c)).trans (congrArg Subtype.val hb),
    (DFunLike.congr_fun hφ (genC k a b c)).trans (congrArg Subtype.val hc)⟩
end Erdos104.FoldMatcher
