import Submission.Proof.PacketPlaneFields
import Submission.Proof.RectangleIncidenceRank

/-! # Slicing with independent spare parameters as constants
The new constants are the relative algebraic closure of the unused entries of
TWO bases. The two surviving clocks are independent even over those constants.
Both original separate fields embed, by inclusion, into the new unary closures. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField ChordDivisor RectangleIncidence Set
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {P Q : IntermediateField k Ω}

/-- Choose a basis through the distinguished scalar, optionally keeping any
independent family among the spare parameters. -/
theorem spare_basis {F : Type*} [Field F] [Algebra k F] {s : F} {b : Set F}
    (ns : s∉b) (free : AlgebraicIndepOn k id (insert s b)) :
    ∃ V : Set F, b ⊆ V ∧ IsTranscendenceBasis k (fun o : Option V ↦ o.elim s Subtype.val) := by
  classical
  obtain ⟨T,hT,hb⟩ := exists_isTranscendenceBasis_superset free
  have sm := hT (mem_insert s b)
  let V := T \ {s}
  let e : Option V ≃ T := {
    toFun := fun o ↦ o.elim ⟨s,sm⟩ (fun v ↦ ⟨v,v.2.1⟩)
    invFun := fun t ↦ if h : t.val=s then none else some ⟨t.val,t.2,h⟩
    left_inv := by rintro (_|v); simp; dsimp; rw [dif_neg (show v.val ≠ s from v.2.2)]
    right_inv := by intro t; dsimp; split <;> apply Subtype.ext; exact ‹t.val=s›.symm; rfl }
  refine ⟨V,fun z hz ↦ ⟨hT (mem_insert_of_mem s hz),fun e ↦ ns (mem_singleton_iff.mp e ▸ hz)⟩,?_⟩
  exact (isTranscendenceBasis_equiv' e (f := ((↑) : T → F)) (funext fun o ↦ by cases o <;> rfl)).2 hb

theorem spare_empty {F : Type*} [Field F] [Algebra k F] {s : F} (hs : Transcendental k s) :
    ∃ V : Set F, IsTranscendenceBasis k (fun o : Option V ↦ o.elim s Subtype.val) := by
  have hi : AlgebraicIndepOn k id ({s} : Set F) := (algebraicIndependent_singleton_iff (⟨s,by simp⟩ : ({s}:Set F))).mpr hs
  obtain ⟨V,_,h⟩ := spare_basis (b := ∅) (s := s) (by simp) (by simpa using hi : AlgebraicIndepOn k id (insert s ∅))
  exact ⟨V,h⟩

theorem spare_one {F : Type*} [Field F] [Algebra k F] {s t : F} (hs : Transcendental k s)
    (ht : Transcendental k⟮s⟯ t) : ∃ V : Set F, t ∈ V ∧ IsTranscendenceBasis k
      (fun o : Option V ↦ o.elim s Subtype.val) := by
  have ne : t ≠ s := fun e ↦ ht (e ▸ isAlgebraic_algebraMap (AdjoinSimple.gen k s))
  have hi : AlgebraicIndepOn k id ({s} : Set F) := (algebraicIndependent_singleton_iff (⟨s,by simp⟩ : ({s}:Set F))).mpr hs
  have h := hi.insert (i := t) (by rw [image_id]; exact transcendental_adjoin_iff.mp ht)
  obtain ⟨V,hV,hb⟩ := spare_basis (s := s) (b := {t}) (by simpa using ne.symm) (by simpa only [Set.pair_comm t s] using h)
  exact ⟨V,hV (mem_singleton t),hb⟩

structure Slice (s : P) (t : Q) where
  F : IntermediateField k Ω
  closed : IsAlgClosed F
  hs : Transcendental F (s:Ω)
  ht : Transcendental F⟮(s:Ω)⟯ (t:Ω)
  left : P ≤ (curveField F (s:Ω)).restrictScalars k
  right : Q ≤ (curveField F (t:Ω)).restrictScalars k

private theorem side_le {s : P} {ι : Type*} {v : ι → P} (hb : IsTranscendenceBasis k (fun o : Option ι ↦ o.elim s v))
    (F : IntermediateField k Ω) (extra : ∀ i, (v i:Ω) ∈ F) : P ≤ (curveField F (s:Ω)).restrictScalars k := by
  let z (o : Option ι) := o.elim s v
  intro a ha
  have H := (map_mem_acl_iff P.val (range z) ⟨a,ha⟩).mpr (mem_acl.mpr (hb.isAlgebraic_field.isAlgebraic _))
  have le : adjoin k (P.val '' range z) ≤ (F⟮(s:Ω)⟯).restrictScalars k := by
    apply adjoin_le_iff.mpr; rintro _ ⟨_,⟨(_|i),rfl⟩,rfl⟩
    · exact mem_adjoin_simple_self F (s:Ω)
    · exact (F⟮(s:Ω)⟯).algebraMap_mem (⟨_,extra i⟩ : F)
  exact mem_algebraicClosure_iff.mpr (IsAlgebraic.tower_top_of_subalgebra_le (show _ ≤ ((F⟮(s:Ω)⟯).restrictScalars k).toSubalgebra from le) (mem_acl.mp H))

theorem slice [IsAlgClosed Ω] {s : P} {t : Q} {ι γ : Type*} {v : ι → P} {w : γ → Q}
    (p : IsTranscendenceBasis k (fun o : Option ι ↦ o.elim s v))
    (q : IsTranscendenceBasis k (fun o : Option γ ↦ o.elim t w)) (ind : PairFree P Q) :
    ∃ S : Slice s t, (∀ i, (v i:Ω) ∈ S.F) ∧ ∀ j, (w j:Ω) ∈ S.F := by
  classical
  let I := Option ι ⊕ Option γ
  let z : I → Ω := Sum.elim (P.val ∘ (fun o : Option ι ↦ o.elim s v)) (Q.val ∘ (fun o : Option γ ↦ o.elim t w))
  let l : I := .inl none; let r : I := .inr none
  let U : Set I := {l,r}ᶜ
  let F := acl k (z '' U)
  have hi : AlgebraicIndependent k z := q.1.sumElim_comp (PairFree.indep Q P (IntermediateField.LinearDisjoint.symm ind) p.1)
  have safe (i : I) (h : i ∉ U) : Transcendental F (z i) :=
    (transcendental_adjoin_iff.mpr (hi.transcendental_adjoin h)).algebraicClosure
  have hr : r ∉ insert l U := by simp [U,l,r]
  have Rfree : Transcendental (acl k (z '' insert l U)) (z r) :=
    (transcendental_adjoin_iff.mpr (hi.transcendental_adjoin hr)).algebraicClosure
  have inc : F ≤ acl k (z '' insert l U) := acl_le (fun a h ↦ subset_acl _ ((image_mono (subset_insert ..)) h))
  have le : F⟮(s:Ω)⟯.restrictScalars k ≤ acl k (z '' insert l U) := by
    rw [restrictScalars_adjoin_eq_sup]; apply sup_le inc (adjoin_simple_le_iff.mpr (subset_acl _ ⟨l,mem_insert ..,rfl⟩))
  have hT : Transcendental F⟮(s:Ω)⟯ (t:Ω) := fun h ↦ Rfree (IsAlgebraic.tower_top_of_subalgebra_le
    (A := (F⟮(s:Ω)⟯.restrictScalars k).toSubalgebra) (B := (acl k (z '' insert l U)).toSubalgebra) le h)
  have exl (i) : (v i:Ω) ∈ F := subset_acl _ ⟨.inl (some i),(by change ¬(_ ∈ insert _ {_}); simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; rintro (e|e) <;> dsimp only [l,r] at e <;> cases e),rfl⟩
  have exr (i) : (w i:Ω) ∈ F := subset_acl _ ⟨.inr (some i),(by change ¬(_ ∈ insert _ {_}); simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; rintro (e|e) <;> dsimp only [l,r] at e <;> cases e),rfl⟩
  exact ⟨⟨F,(algebraicClosure.isAlgClosure (adjoin k (z '' U)) Ω).isAlgClosed,safe l (by simp [U]),hT,
    side_le p F exl,side_le q F exr⟩,exl,exr⟩

end
end Audit104.PacketPlane
