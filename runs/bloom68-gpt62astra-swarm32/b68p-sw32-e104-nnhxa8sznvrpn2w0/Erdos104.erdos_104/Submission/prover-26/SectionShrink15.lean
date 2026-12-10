import Submission.SectionEnd15
import Submission.DerivShrink15
/-! Shrink an arbitrary characteristic-zero ambient realization to an actual
surface field algebraic over *every* pair, before the formal Taylor test. -/
open Polynomial Polynomial.Bivariate IntermediateField
open scoped Polynomial.Bivariate
namespace Erdos104.Section
noncomputable section
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

abbrev core (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E] (U : Set E) :=
  (algebraicClosure (adjoin k U) E).restrictScalars k

lemma core_eq_closure (U : Set E) : (core k U : Set E) = (AlgebraicIndependent.matroid k E).closure U := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  ext t
  exact (mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff)

/-- Pass algebraicity over a generated subfield back through a specified
embedding. The coefficients transport to the *same* generated field. -/
lemma algebraic_image_adjoin_iff {A : Type*} [Field A] [Algebra k A]
    (φ : A →ₐ[k] E) (S : Set A) (x : A) :
    IsAlgebraic (adjoin k (φ '' S)) (φ x) ↔ IsAlgebraic (adjoin k S) x := by
  rw [←adjoin_map]
  let f := (adjoin k S).equivMap φ
  exact isAlgebraic_ringHom_iff_of_comp_eq f φ φ.injective rfl

private lemma core_extends {U S : Set E} (hs : S ⊆ core k U) : (core k S : Set E) ⊆ core k U := by
  rw [core_eq_closure] at hs
  rw [core_eq_closure,core_eq_closure]
  exact (AlgebraicIndependent.matroid k E).closure_subset_closure_of_subset_closure hs

/-- An independent pair inside a surface core spans the entire algebraic core. -/
lemma core_pair_eq {u v x y : E} (hUV : AlgebraicIndependent k ![u,v])
    (hx : x ∈ core k {u,v}) (hy : y ∈ core k {u,v}) (hxy : AlgebraicIndependent k ![x,y]) :
    core k {x,y} = core k {u,v} := by
  let M := AlgebraicIndependent.matroid k E
  have hI : M.Indep {x,y} := hxy.to_subtype_range' (Matrix.range_cons_cons_empty x y ![])
  have hJ : M.Indep {u,v} := hUV.to_subtype_range' (Matrix.range_cons_cons_empty u v ![])
  have hsub : ({x,y} : Set E) ⊆ M.closure {u,v} := by
    change ∀ t ∈ ({x,y} : Set E), t ∈ (AlgebraicIndependent.matroid k E).closure {u,v}
    rw [←core_eq_closure]; exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have hR : M.eRk (M.closure {u,v}) ≤ M.eRk {x,y} := by
    rw [M.eRk_closure_eq,hI.eRk_eq_encard,hJ.eRk_eq_encard,Set.encard_pair (injective_pair_iff_ne.mp hxy.injective),Set.encard_pair (injective_pair_iff_ne.mp hUV.injective)]
  apply SetLike.coe_injective
  rw [core_eq_closure,core_eq_closure]
  exact ((M.isRkFinite_of_finite (Set.toFinite _)).closure_eq_closure_of_subset_of_eRk_ge_eRk hsub hR).trans (M.closure_closure _)

/-- Common input to the Taylor and Hall sides after shrinking. The local section
supports are symmetric even when the source conjugation does not preserve the
chosen slope coefficients. -/
structure SmallFrame (k E : Type*) [Field k] [Field E] [Algebra k E] where
  u : E
  v : E
  z : Fin 3 → E
  w : Fin 3 → E
  a : Fin 3 → E
  Γ : Fin 3 → k[X][Y]
  gen : AlgebraicIndependent k ![u,v]
  pair : ∀ i j, i ≠ j → AlgebraicIndependent k ![z i,z j]
  algPair : ∀ i j, i ≠ j → Algebra.IsAlgebraic k⟮z i,z j⟯ E
  trans : ∀ i, Transcendental k (z i)
  inj : Function.Injective z
  unit : ∀ i, (z i - u)*(w i-v) = 1
  irred : ∀ i, Irreducible (Γ i)
  deg : ∀ i, (Γ i).natDegree ≠ 0
  root : ∀ i, curveVal (algebraMap k E) (z i) (w i) (Γ i)=0
  symm : ∀ i, (swap (Γ i)).natDegree = (Γ i).natDegree
  algW : ∀ i, IsAlgebraic k⟮z i⟯ (w i)
  algA : ∀ i, IsAlgebraic k⟮z i⟯ (a i)
  nonzero : ∀ i, a i ≠ 0
  rel : ∀ d : Derivation k E E, ∑ i, a i * d (z i) = 0

lemma SmallFrame.not_all_at {Ω : Type*} [Field Ω] [Algebra (RatFunc k) Ω] [Algebra k Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic (RatFunc k) Ω]
    [CharZero k] [CharZero E] (A : SmallFrame k E) : ¬ AllAt k Ω A.z A.w A.a :=
  not_all_at_of_symmetric A.gen A.z A.w A.a A.trans A.inj A.unit A.Γ A.irred A.deg A.root A.symm A.algA A.nonzero A.rel

/-- Actual surface and actual inverse images for *all* data. No normality,
finite transcendence degree, or reality of the slopes in the source is presumed. -/
theorem exists_smallFrame [CharZero k] {u v : E} (hu : Transcendental k u)
    (z w a : Fin 3 → E) (hpair : AlgebraicIndependent k ![z 0,z 1])
    (hz : ∀ i, Transcendental k (z i)) (hinj : Function.Injective z)
    (hunit : ∀ i, (z i-u)*(w i-v)=1) (hw : ∀ i, IsAlgebraic k⟮z i⟯ (w i))
    (c : k ≃+* k) (τ : E ≃+* E) (hC : τ.toRingHom.comp (algebraMap k E) = (algebraMap k E).comp c.toRingHom)
    (hzw : ∀ i, τ (z i) = w i) (hwz : ∀ i, τ (w i) = z i)
    (halg : ∀ i, IsAlgebraic k⟮z i⟯ (a i)) (ha : ∀ i, a i ≠ 0)
    (hrel : ∀ D : Derivation k E E, ∑ i, a i*D (z i) = 0) :
    let F := core k {u,v}
    ∃ A : SmallFrame k F, (A.u:E)=u ∧ (A.v:E)=v ∧ ∀ i, (A.z i:E)=z i ∧ (A.w i:E)=w i ∧ (A.a i:E)=a i := by
  let F := core k {u,v}
  choose Γ hir hd hroot using fun i ↦ exists_irreducible_support (hz i) (hw i)
  have hf i : (z i,w i) ∈ fiber u v (Γ i) := ⟨hunit _,hroot _⟩
  have hg := algebraicIndependent_center_of_supported_pair hu hpair (hir 0).ne_zero (hf 0) (hir 1).ne_zero (hf 1)
  have hZF i : z i ∈ F := mem_algebraicClosure_iff.mpr (fiber_fst_isAlgebraic_of_transcendental hu (hir i).ne_zero (hf i))
  have subF i := core_extends (k:=k) (S:={z i}) (U:={u,v}) (Set.singleton_subset_iff.mpr (hZF i))
  let Z (i : Fin 3) : F := ⟨_,hZF i⟩
  let W (i : Fin 3) : F := ⟨_,subF i (mem_algebraicClosure_iff.mpr (hw i))⟩
  let A (i : Fin 3) : F := ⟨_,subF i (mem_algebraicClosure_iff.mpr (halg i))⟩
  let U : F := ⟨_,(algebraicClosure k⟮u,v⟯ E).algebraMap_mem ⟨u,mem_adjoin_pair_left k u v⟩⟩
  let V : F := ⟨_,(algebraicClosure k⟮u,v⟯ E).algebraMap_mem ⟨v,mem_adjoin_pair_right k u v⟩⟩
  have algPair i j (hij : i ≠ j) : AlgebraicIndependent k ![z i,z j] := by
    apply SectionTrace19.independent_section_pair hg (hinj.ne hij) (hw i) (hw j) <;> simpa only [← neg_sub (z _), ← neg_sub (w _), neg_mul_neg] using hunit _
  have reflPair (r s : F) (h : AlgebraicIndependent k ![(r:E),(s:E)]) : AlgebraicIndependent k ![r,s] := by
    apply (F.val.algebraicIndependent_iff F.val.injective).mp
    convert h using 1; ext i; fin_cases i <;> rfl
  have algSingle (r s : F) (h : IsAlgebraic k⟮(r:E)⟯ (s:E)) : IsAlgebraic k⟮r⟯ s :=
    (algebraic_image_adjoin_iff F.val {r} s).mp (by rw [Set.image_singleton]; exact h)
  refine ⟨⟨U,V,Z,W,A,Γ,reflPair U V hg,fun i j hij ↦ reflPair _ _ (algPair i j hij),?_,
    fun i ↦ fun h ↦ hz i (IntermediateField.isAlgebraic_iff.mp h), fun _ _ h ↦ hinj (congrArg Subtype.val h),
    fun i ↦ Subtype.ext (hunit i),hir,hd,?_,fun i ↦ (real_bidegree (hir i) (hz i) (hroot i) c τ hC (hzw i) (hwz i)).symm,
    fun i ↦ algSingle _ _ (hw i), fun i ↦ algSingle _ _ (halg i), fun i h ↦ ha i (congrArg Subtype.val h),
    sum_derivation_descend Finset.univ A Z (E:=E) hrel⟩,rfl,rfl,fun _ ↦ ⟨rfl,rfl,rfl⟩⟩
  · intro i j hij
    have eqn := core_pair_eq hg (hZF i) (hZF j) (algPair i j hij)
    refine ⟨fun s ↦ (algebraic_image_adjoin_iff F.val {Z i,Z j} s).mp ?_⟩
    rw [Set.image_insert_eq,Set.image_singleton]
    have : s.val ∈ core k {z i,z j} := eqn.symm ▸ s.prop
    exact mem_algebraicClosure_iff.mp this
  · intro i
    apply F.val.injective
    change F.val.toRingHom ((Γ i).eval₂ _ _) = _
    rw [hom_eval₂, map_zero]
    have he : F.val.toRingHom.comp (eval₂RingHom (algebraMap k F) (Z i)) = eval₂RingHom (algebraMap k E) (z i) := by
      ext <;> simp [Z]
    rw [he]; exact hroot i

end
end Erdos104.Section
