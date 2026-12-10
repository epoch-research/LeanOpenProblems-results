import Submission.PencilLine
import Submission.SnapshotGerm

namespace Erdos104.Pencil
open Set IntermediateField

variable {k U : Type*} [Field k] [Field U] [Algebra k U]

/-- A concrete common line field inside `U`, with a second placement fixing the entire
constant field and moving every initially transcendental scalar of `F`. `L` contains
the actual old data, so no specialization can change their labels or incidence tests. -/
structure CommonLine (F : IntermediateField k U) where
  B : IntermediateField k U
  countableB : Countable B
  closedB : algebraicClosure B U = ⊥
  t : U
  ht : Transcendental B t
  L : IntermediateField B⟮t⟯ U
  finiteL : FiniteDimensional B⟮t⟯ L
  containsF : F.toSubfield ≤ L.toSubfield
  view : L →ₐ[B] U
  fresh : Transcendental L (view (Erdos104.Snapshot.paramIn B t L))
  mobile : ∀ x : F, Transcendental k x → view ⟨x.val, containsF x.2⟩ ≠ x.val
  preserved : ∀ x : F, Transcendental k x → Transcendental B x.val

/-- The generic pencil with mobile second snapshot, over the given ordered extension itself.
The ordered-field input beyond uncountability is precisely univariate polynomial IVT. -/
theorem commonLine_of_fg [Countable k] [Uncountable U] [LinearOrder U] [IsStrictOrderedRing U]
    [Erdos104.Snapshot.PolynomialIVT U] (F : IntermediateField k U) (hF : F.FG) :
    Nonempty (CommonLine F) := by
  classical
  obtain ⟨S,hseq⟩ := hF
  have hcntF : Countable F := hseq ▸ Erdos104.Snapshot.countable_adjoin k (Finset.countable_toSet S)
  have := IntermediateField.essFiniteType_iff.mpr (show F.FG from ⟨S,hseq⟩)
  obtain ⟨I,hI⟩ := exists_finset_isTranscendenceBasis k F
  let x : I → F := Subtype.val
  let X : I → U := F.val ∘ x
  have hx : IsTranscendenceBasis k x := hI
  obtain ⟨v,hv⟩ := exists_independent F U I
  have hxv : AlgebraicIndependent k (Sum.elim v X) := hx.1.sumElim_comp hv
  let A := adjoin k (range (Sum.elim v X))
  have hCA : Countable A := Erdos104.Snapshot.countable_adjoin k (countable_range _)
  have hex : ∃ t : U, Transcendental A t := by
    by_contra! H
    have : Algebra.IsAlgebraic A U := ⟨fun t ↦ not_not.mp (H t)⟩
    exact not_countable (α := U) (Erdos104.Snapshot.countable_algebraic_extension A)
  obtain ⟨t,ht⟩ := hex
  have hi : AlgebraicIndependent k (pack t v X) := (hxv.option_iff_transcendental t).mpr
    (IntermediateField.transcendental_adjoin_iff.mp ht)
  let b := fun i ↦ X i-v i*t
  let B₀ := adjoin k (range (Sum.elim v b))
  let B := (algebraicClosure B₀ U).restrictScalars k
  have ht₀ : Transcendental B₀ t := IntermediateField.transcendental_adjoin_iff.mpr
    (AlgebraicIndependent.option_iff.mp (intercept_independent hi)).2
  have htB : Transcendental B t := ht₀.algebraicClosure
  have hCB₀ : Countable B₀ := Erdos104.Snapshot.countable_adjoin k (countable_range _)
  have hCB : Countable B := Erdos104.Snapshot.countable_algebraic_extension B₀ (U := algebraicClosure B₀ U)
  have vbB : ∀ i, v i ∈ B ∧ b i ∈ B := by
    intro i
    have hu (j : I ⊕ I) : Sum.elim v b j ∈ B := by
      have hj := in_field (k := k) (Sum.elim v b) j
      exact (algebraicClosure B₀ U).algebraMap_mem ⟨_, hj⟩
    exact ⟨hu (.inl i),hu (.inr i)⟩
  let T := B⟮t⟯
  let : Algebra k T := ((algebraMap B T).comp (algebraMap k B)).toAlgebra
  have : IsScalarTower k T U := .of_algebraMap_eq fun _ ↦ rfl
  have hxb : ∀ i, X i ∈ T := by
    intro i
    have hab : algebraMap B U (⟨_,(vbB i).2⟩ : B) ∈ T := T.algebraMap_mem _
    have hav : algebraMap B U (⟨_,(vbB i).1⟩ : B) ∈ T := T.algebraMap_mem _
    have hb := T.add_mem hab (T.mul_mem hav (mem_adjoin_simple_self B t))
    change X i - v i*t + v i*t ∈ T at hb
    simpa only [sub_add_cancel] using hb
  have hK : (adjoin k (range X)).toSubfield ≤ T.toSubfield :=
    adjoin_le_subfield k _ (by rintro _ ⟨a,rfl⟩; exact (T.restrictScalars k).algebraMap_mem a)
      (by rintro _ ⟨i,rfl⟩; exact hxb i)
  have hSX : ∀ z ∈ S, z ∈ F := hseq ▸ fun _ hz ↦ subset_adjoin k _ hz
  let L := adjoin T (↑S : Set U)
  have hfin : FiniteDimensional T L := finiteDimensional_adjoin fun z hz ↦
    (algebraic_mono hK (algebraic_map_of_basis hx F.val ⟨z,hSX z hz⟩)).isIntegral
  have hFL : F ≤ L.restrictScalars k := by
    rw [← hseq,adjoin_le_iff]; exact subset_adjoin _ _
  obtain ⟨σ,_,hσ⟩ := Erdos104.Snapshot.exists_snapshot_over_self htB L
    (a := t-1) (b := t+1) (by constructor <;> linarith)
  let t' := σ (Erdos104.Snapshot.paramIn B t L)
  have ht' : Transcendental L t' := hσ
  let j : F →ₐ[k] U := { σ.toRingHom.comp (Subfield.inclusion (show F.toSubfield ≤ L.toSubfield from hFL)) with
    commutes' := fun a ↦ σ.commutes (algebraMap k B a) }
  let Y : I → U := j ∘ x
  have fromT (a : T) : (a : U) ∈ L := L.algebraMap_mem a
  have fromB (a : B) : (a : U) ∈ L := (L.restrictScalars B).algebraMap_mem a
  have q : ∀ i, Y i = X i + v i*(t'-t) := by
    intro i
    let bb : B := ⟨_,(vbB i).2⟩
    let vv : B := ⟨_,(vbB i).1⟩
    let xL : L := ⟨X i, hFL (x i).property⟩
    have hx' : xL = algebraMap B L bb + algebraMap B L vv*Erdos104.Snapshot.paramIn B t L := by
      apply Subtype.ext
      change X i = X i-v i*t+v i*t; ring
    change σ xL = _
    rw [hx',map_add,map_mul,σ.commutes,σ.commutes]
    change X i - v i*t + v i*t' = _; ring
  have hAL : (adjoin k (range (pack t v X))).toSubfield ≤ L.toSubfield := by
    apply adjoin_le_subfield
    · rintro _ ⟨a,rfl⟩; exact (L.restrictScalars k).algebraMap_mem a
    · rintro _ ⟨(_ | (i | i)),rfl⟩
      · exact fromT (AdjoinSimple.gen B t)
      · exact fromB ⟨_,(vbB i).1⟩
      · exact hFL (x i).property
  have hhi := (hi.option_iff_transcendental t').mpr (IntermediateField.transcendental_adjoin_iff.mp
    (show Transcendental (adjoin k (range (pack t v X))) t' from fun ha ↦ ht' (algebraic_mono hAL ha)))
  have hneq : t' ≠ t := by intro H; apply ht'; rw [H]; exact isAlgebraic_algebraMap (A := U) (Erdos104.Snapshot.paramIn B t L)
  have hend := endpoint_independent hhi hneq q
  have hmob (a : F) (ha : Transcendental k a) : j a ≠ (a:U) := by
    intro hja
    have h1 := algebraic_map_of_basis hx j a
    have h2 := algebraic_map_of_basis hx F.val a
    rw [hja] at h1
    exact ha ((isAlgebraic_algHom_iff F.val F.val.injective).mp
      (algebraic_common_of_sumElim hend h1 h2))
  refine ⟨⟨B,hCB,algebraicClosure.algebraicClosure_eq_bot B₀ U,t,htB,L,hfin,hFL,σ,ht',hmob,?_⟩⟩
  intro a ha halg
  have hgalg : IsAlgebraic (algebraicClosure B₀ U) a.val := halg
  have hc : a.val ∈ B := mem_algebraicClosure_iff.mpr (hgalg.restrictScalars B₀)
  exact hmob a ha (σ.commutes (⟨a.val,hc⟩ : B))

end Erdos104.Pencil
