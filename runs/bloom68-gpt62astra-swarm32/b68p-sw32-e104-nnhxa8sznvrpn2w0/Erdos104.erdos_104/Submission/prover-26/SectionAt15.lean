import Submission.SectionPts15
/-! Transport the generic section to actual points over an arbitrary independent center. -/
open Polynomial Polynomial.Bivariate IntermediateField
open scoped Polynomial.Bivariate
namespace Erdos104.Section
noncomputable section
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- Realize both formal parameters at a specified generic center in any overfield. -/
theorem exists_param_map {u v : E} (h : AlgebraicIndependent k ![u,v]) :
    ∃ f : Param k →+* E, embedk f = algebraMap k E ∧ f (centerU k) = u ∧ f (centerV k) = v := by
  have hu : Transcendental k u := h.transcendental 0
  have hv : Transcendental k⟮u⟯ v := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    have he : ![u,v] '' ({0} : Set (Fin 2)) = {u} := by rw [Set.image_singleton]; rfl
    have hh := h.transcendental_adjoin (s:={0}) (i:=1) (by decide)
    rwa [he] at hh
  let e := RatFunc.algEquivOfTranscendental u hu
  let g : (RatFunc k)[X] →+* E := (aeval (R:=k⟮u⟯) v).toRingHom.comp (mapRingHom e.toRingHom)
  have hgin : Function.Injective g := (transcendental_iff_injective.mp hv).comp (map_injective e.toRingHom e.injective)
  let f : Param k →+* E := IsFractionRing.lift hgin
  have hf (p : (RatFunc k)[X]) : f (algebraMap (RatFunc k)[X] (Param k) p) = g p := IsFractionRing.lift_algebraMap hgin p
  have hfu (x : RatFunc k) : (embedU f) x = e x := by
    rw [embedU,RingHom.comp_apply,RatFunc.algebraMap_eq_C,←RatFunc.algebraMap_C,hf]
    simp [g]
  refine ⟨f,RingHom.ext fun a => ?_,?_,?_⟩
  · change (embedU f) (algebraMap k (RatFunc k) a) = _
    rw [hfu,e.commutes]; rfl
  · change embedU f (RatFunc.X : RatFunc k) = _
    rw [hfu]; exact RatFunc.algEquivOfTranscendental_X ..
  · rw [centerV,←RatFunc.algebraMap_X,hf]; simp [g]

/-- For a generic center we may use its own field of values (up to the canonical
identification with k(U,V)). -/
theorem exists_param_field {u v : E} (h : AlgebraicIndependent k ![u,v]) :
    ∃ f : Param k →+* E, embedk f = algebraMap k E ∧ f (centerU k) = u ∧ f (centerV k) = v ∧
      f.range = k⟮u,v⟯.toSubfield.toSubring := by
  obtain ⟨f,hk,hu,hv⟩ := exists_param_map h
  refine ⟨f,hk,hu,hv,le_antisymm ?_ ?_⟩
  · rintro x ⟨r,rfl⟩
    let T := k⟮u,v⟯
    have hc (t : k) : embedU f (algebraMap k (RatFunc k) t) ∈ T := by
      change embedk f t ∈ T
      rw [hk]; exact T.algebraMap_mem t
    have hh (t : RatFunc k) : embedU f t ∈ T := by
      induction t using RatFunc.induction_on with
      | f P Q hQ =>
        rw [map_div₀]
        suffices H : ∀ a : k[X], embedU f (algebraMap k[X] (RatFunc k) a) ∈ T from T.div_mem (H P) (H Q)
        intro a; induction a using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add,map_add]; exact T.add_mem ha hb
        | monomial n c =>
          rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
          have hX : (embedU f) (RatFunc.X : RatFunc k) ∈ T := by
            change f (centerU k) ∈ T; rw [hu]; exact mem_adjoin_pair_left k u v
          exact T.mul_mem (hc c) (by simpa only [zpow_natCast] using T.pow_mem hX (n:ℤ))
    induction r using RatFunc.induction_on with
    | f P Q hQ =>
      rw [map_div₀]
      suffices H : ∀ a : (RatFunc k)[X], f (algebraMap (RatFunc k)[X] (Param k) a) ∈ T from T.div_mem (H P) (H Q)
      intro a; induction a using Polynomial.induction_on' with
      | add _ _ ha hb => rw [map_add,map_add]; exact T.add_mem ha hb
      | monomial n c =>
        rw [←C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
        have hX : f (RatFunc.X : Param k) ∈ T := by change f (centerV k) ∈ T; rw [hv]; exact mem_adjoin_pair_right k u v
        exact T.mul_mem (hh c) (by simpa only [zpow_natCast] using T.pow_mem hX (n:ℤ))
  · let T : IntermediateField k E := { f.fieldRange with algebraMap_mem' := fun t =>
        ⟨(algebraMap (RatFunc k) (Param k) (algebraMap k (RatFunc k) t)), by change embedk f t = _; rw [hk]⟩ }
    suffices k⟮u,v⟯ ≤ T from this
    rw [adjoin_le_iff]
    rintro x (rfl|rfl) -- split membership in the generating pair
    · exact ⟨_,hu⟩
    · exact ⟨_,hv⟩


/-- All actual affine points cut out on the split unit conic, in `(z,w)` coordinates. -/
def fiber (u v : E) (p : k[X][Y]) : Set (E×E) := {x | (x.1-u)*(x.2-v) = 1 ∧ curveVal (algebraMap k E) x.1 x.2 p = 0}

private lemma snd_unique {u v z w w' : E} (hw : (z-u)*(w-v) = 1) (hw' : (z-u)*(w'-v) = 1) : w=w' := by
  exact sub_left_inj.mp (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hw) (hw.trans hw'.symm))

/-- This formula counts points, not divisor multiplicities, over the actual generic center. -/
theorem fiber_ncard [CharZero k] [IsAlgClosed E] {u v : E} (h : AlgebraicIndependent k ![u,v])
    {p : k[X][Y]} (hir : Irreducible p) (hdeg : p.natDegree ≠ 0) :
    (fiber u v p).ncard = p.natDegree + (swap p).natDegree := by
  obtain ⟨f,hk,hu,hv⟩ := exists_param_map h
  let : Algebra (Param k) E := f.toAlgebra
  let P := genericSection p
  have hroot (z : E) : z ∈ P.rootSet E ↔ ∃ w : E, (z,w) ∈ fiber u v p := by
    rw [mem_rootSet, and_iff_right (section_irreducible hir hdeg).ne_zero]
    change (genericSection p).eval₂ f z = 0 ↔ _
    simpa only [hk,hu,hv,fiber,Set.mem_ofPred_eq] using section_root_iff f hir.ne_zero z
  have bij : (fiber u v p).ncard = (P.rootSet E).ncard := by
    apply Set.ncard_congr (fun x _ => x.1)
    · intro z hz; exact (hroot _).mpr ⟨z.2,hz⟩
    · rintro ⟨z,w⟩ ⟨z',w'⟩ h1 h2 (h3 : z=z'); subst z'
      exact Prod.ext rfl (snd_unique h1.1 h2.1)
    · intro z hz; obtain ⟨w,hw⟩ := (hroot _).mp hz; exact ⟨(z,w),hw,rfl⟩
  rw [bij]; change Nat.card _ = _
  rw [Nat.card_eq_fintype_card]; exact card_section_roots E hir hdeg

/-- A single irreducible polynomial over the actual field `k(u,v)` defines exactly
the first coordinates in this section when evaluated in `E`. -/
theorem exists_section_poly {u v : E} (h : AlgebraicIndependent k ![u,v])
    {p : k[X][Y]} (hir : Irreducible p) (hdeg : p.natDegree ≠ 0) :
    ∃ P : k⟮u,v⟯[X], Irreducible P ∧ P.natDegree = p.natDegree + (swap p).natDegree ∧
      ∀ z : E, aeval z P = 0 ↔ ∃ w : E, (z,w) ∈ fiber u v p := by
  obtain ⟨f,hk,hu,hv,hr⟩ := exists_param_field h
  let S := k⟮u,v⟯
  let e : Param k →+* S := f.codRestrict S fun x => by
    change f x ∈ k⟮u,v⟯.toSubfield.toSubring; rw [←hr]; exact ⟨x,rfl⟩
  have hsur : Function.Surjective e := by
    rintro ⟨x,hx⟩; have hx' : x ∈ f.range := by rw [hr]; exact hx
    obtain ⟨r,rfl⟩ := hx'; exact ⟨r,rfl⟩
  let φ := RingEquiv.ofBijective e ⟨e.injective,hsur⟩
  refine ⟨(genericSection p).map e, (MulEquiv.irreducible_iff (mapEquiv φ)).mpr (section_irreducible hir hdeg),?_,?_⟩
  · rw [natDegree_map_eq_of_injective e.injective,section_degree hir.ne_zero]
  · intro z; rw [aeval_def,eval₂_map]
    change eval₂ f z (genericSection p) = 0 ↔ _
    simpa only [hk,hu,hv,fiber,Set.mem_ofPred_eq] using section_root_iff f hir.ne_zero z

/-- Galois transitivity on the actual pairs over `k(u,v)`. -/
theorem fiber_transitive {u v : E} [Normal k⟮u,v⟯ E] (h : AlgebraicIndependent k ![u,v])
    {p : k[X][Y]} (hir : Irreducible p) (hdeg : p.natDegree ≠ 0) {x y : E×E}
    (hx : x ∈ fiber u v p) (hy : y ∈ fiber u v p) :
    ∃ σ : E ≃ₐ[k⟮u,v⟯] E, σ x.1 = y.1 ∧ σ x.2 = y.2 := by
  obtain ⟨P,hP,_,hxy⟩ := exists_section_poly h hir hdeg
  have h₁ := (hxy x.1).mpr ⟨_,hx⟩; have h₂ := (hxy y.1).mpr ⟨_,hy⟩
  have hc : IsConjRoot k⟮u,v⟯ y.1 x.1 := (minpoly.eq_of_irreducible hP h₂).symm.trans (minpoly.eq_of_irreducible hP h₁)
  obtain ⟨σ,hσ⟩ := hc.exists_algEquiv
  have hsu : σ u = u := σ.commutes (⟨u,mem_adjoin_pair_left k u v⟩ : k⟮u,v⟯)
  have hsv : σ v = v := σ.commutes (⟨v,mem_adjoin_pair_right k u v⟩ : k⟮u,v⟯)
  refine ⟨σ,hσ,snd_unique (z:=y.1) (u:=u) (v:=v) ?_ hy.1⟩
  simpa only [map_mul,map_sub,map_one,hsu,hsv,hσ] using congrArg σ hx.1

end
end Erdos104.Section
