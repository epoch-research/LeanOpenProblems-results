import Submission.SupportPairModel
namespace Erdos104.SupportMonodromy
noncomputable section
open Polynomial IntermediateField UnaryCurve
open scoped IntermediateField
variable {k T L L' : Type*} [Field k] [Field T] [Algebra k T]
structure Center (k T : Type*) [Field k] [Field T] [Algebra k T] where
  U : T
  V : T
  independent : AlgebraicIndependent k ![U,V]
  span : k⟮U,V⟯ = ⊤
theorem onCurve_map_iff [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (j : L →ₐ[k] L') (f : k[X][X]) (z w : L) : OnCurve f (j z) (j w) ↔ OnCurve f z w := by
  have H : j.toRingHom.comp (aeval z).toRingHom = (aeval (j z)).toRingHom :=
    RingHom.ext fun p ↦ (aeval_algHom_apply j z p).symm
  have he := hom_eval₂ f (aeval z).toRingHom j.toRingHom w
  rw [H] at he
  change j (f.eval₂ (aeval z).toRingHom w) = f.eval₂ (aeval (j z)).toRingHom (j w) at he
  unfold OnCurve; rw [← he]; exact ⟨fun h ↦ j.injective (h.trans (map_zero j).symm), fun h ↦ h ▸ map_zero j⟩
variable (c : Center k T)
abbrev At [Field L] [Algebra T L] [Algebra k L] (f : k[X][X]) (x : L) :=
  Contact f (algebraMap T L c.U) (algebraMap T L c.V) x
theorem Center.independent_map [Field L] [Algebra k L] [Algebra T L] [IsScalarTower k T L] :
    AlgebraicIndependent k ![algebraMap T L c.U,algebraMap T L c.V] := by
  convert c.independent.map (f := IsScalarTower.toAlgHom k T L) (RingHom.injective _).injOn using 1
  funext i; fin_cases i <;> rfl
section Actual
variable [Field L] [Algebra k L] [Algebra T L] [IsScalarTower k T L]
variable (f : k[X][X]) [IsDomain (ProductRing f)]
theorem pair_model_equiv [Fact (Irreducible (chordPoly f))] [CharZero k]
    (hf : Irreducible f) (hd : 0 < f.natDegree) {x y : L}
    (hx : At c f x) (hy : At c f y) (hxy : x ≠ y) :
    ∃ e : PairModel f ≃ₐ[k] T⟮x,y⟯, Matches f e.toAlgHom
      (algebraMap T T⟮x,y⟯ c.U) (algebraMap T T⟮x,y⟯ c.V)
      (AdjoinPair.gen₁ T x y) (AdjoinPair.gen₂ T x y) := by
  let E := T⟮x,y⟯
  let a := AdjoinPair.gen₁ T x y
  let b := AdjoinPair.gen₂ T x y
  let j : E →ₐ[k] L := E.val.restrictScalars k
  let u := algebraMap T E c.U
  let v := algebraMap T E c.V
  have hj (t : T) : j (algebraMap T E t) = algebraMap T L t := rfl
  have := Algebra.charZero_of_charZero k E
  have liftC (g : E) (hg : At c f (g : L)) : Contact f u v g := by
    refine ⟨fun h ↦ hg.ne_zero (by simp [h]), (onCurve_map_iff j f _ _).mp ?_⟩
    simpa only [u,v,map_add,map_inv₀,hj] using! hg.on_curve
  obtain ⟨φ,m⟩ := place_pair f hf hd c.independent_map (liftC a hx) (liftC b hy)
    (fun h ↦ hxy (congrArg Subtype.val h))
  let η := IsScalarTower.toAlgHom k T E
  have hT : (⊤ : IntermediateField k T) ≤ φ.fieldRange.comap η := by
    rw [← c.span, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨_,m.center_u⟩,⟨_,m.center_v⟩⟩
  have hs : Function.Surjective φ := by
    rintro ⟨z,hz⟩
    change (⟨z,hz⟩ : E) ∈ φ.fieldRange
    induction hz using IntermediateField.adjoin_induction T with
    | mem t ht =>
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact ⟨_,m.first_eq⟩
      · obtain rfl := Set.mem_singleton_iff.mp ht; exact ⟨_,m.second_eq⟩
    | algebraMap t => exact hT (mem_top (x := t))
    | add _ _ _ _ hi hj => exact add_mem hi hj
    | inv _ _ hi => exact inv_mem hi
    | mul _ _ _ _ hi hj => exact mul_mem hi hj
  exact ⟨AlgEquiv.ofBijective φ ⟨φ.injective,hs⟩,m⟩
end Actual
theorem Center.ext_hom [Field L] [Algebra k L] {g j : T →ₐ[k] L}
    (hU : g c.U = j c.U) (hV : g c.V = j c.V) : g = j := by
  apply AlgHom.ext; intro t
  have h : t ∈ k⟮c.U,c.V⟯ := c.span ▸ mem_top
  induction h using IntermediateField.adjoin_induction k with
  | mem x hx => rcases Set.mem_insert_iff.mp hx with rfl | hx; exact hU; exact Set.mem_singleton_iff.mp hx ▸ hV
  | algebraMap x => rw [g.commutes, j.commutes]
  | add _ _ _ _ h h' => rw [map_add,map_add,h,h']
  | inv _ _ h => rw [map_inv₀,map_inv₀,h]
  | mul _ _ _ _ h h' => rw [map_mul,map_mul,h,h']
variable [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra T L] [Algebra T L']
  [IsScalarTower k T L] [IsScalarTower k T L'] (f : k[X][X]) [IsDomain (ProductRing f)]
theorem pair_equiv [CharZero k] (hf : Irreducible f) (hd : 0 < f.natDegree)
    (hn : ¬ IsSquare (discriminant f)) {x y : L} {a b : L'}
    (hx : At c f x) (hy : At c f y) (hxy : x ≠ y)
    (ha : At c f a) (hb : At c f b) (hab : a ≠ b) :
    ∃ e : T⟮x,y⟯ ≃ₐ[T] T⟮a,b⟯,
      e (AdjoinPair.gen₁ T x y) = AdjoinPair.gen₁ T a b ∧
      e (AdjoinPair.gen₂ T x y) = AdjoinPair.gen₂ T a b := by
  have : Fact (Irreducible (chordPoly f)) := ⟨irreducible_chord f hn⟩
  obtain ⟨p,hp⟩ := pair_model_equiv c f hf hd hx hy hxy
  obtain ⟨q,hq⟩ := pair_model_equiv c f hf hd ha hb hab
  let e := p.symm.trans q
  have moves {m : PairModel f} {s : T⟮x,y⟯} {t : T⟮a,b⟯}
      (h : p.toAlgHom m = s) (h' : q.toAlgHom m = t) : e s = t := by
    rw [← h]; exact (congrArg q (p.symm_apply_apply m)).trans h'
  have comm : e.toAlgHom.comp (IsScalarTower.toAlgHom k T T⟮x,y⟯) = IsScalarTower.toAlgHom k T T⟮a,b⟯ :=
    c.ext_hom (moves hp.center_u hq.center_u) (moves hp.center_v hq.center_v)
  exact ⟨{ e with commutes' := fun t ↦ AlgHom.congr_fun comm t },
    moves hp.first_eq hq.first_eq, moves hp.second_eq hq.second_eq⟩
end
end Erdos104.SupportMonodromy
