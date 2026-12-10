import Submission.Proof.JetRank17

/-! .                                                          

                                                                                   
                                                                                    
                                                             -/

noncomputable section
namespace Erdos1083.QuadCorePackages21
open Module MvPolynomial
open scoped Classical

variable {σ E : Type*} [Fintype σ] [AddCommGroup E] [Module ℝ E]

/-- .                                                                      -/
abbrev cut (P : LinearMap.BilinForm ℝ E) (A : (σ → ℝ) →ₗ[ℝ] E) (U : Submodule ℝ E) :=
  (P.orthogonal U).comap A

abbrev sectionForm (P : LinearMap.BilinForm ℝ E) (A : (σ → ℝ) →ₗ[ℝ] E) :
    LinearMap.BilinForm ℝ (σ → ℝ) := P.compl₁₂ A A

/-- .                                                                                     -/
def residual (P : LinearMap.BilinForm ℝ E) (X : Submodule ℝ E)
    (T Ks : Finset (Submodule ℝ E)) : Finset (Submodule ℝ E) :=
  T.filter fun U ↦ X ≤ P.orthogonal U ∧ ¬ ∃ K ∈ Ks, K ≤ U

@[simp] theorem mem_residual {P : LinearMap.BilinForm ℝ E} {X U : Submodule ℝ E}
    {T Ks : Finset (Submodule ℝ E)} :
    U ∈ residual P X T Ks ↔ U ∈ T ∧ X ≤ P.orthogonal U ∧ ¬ ∃ K ∈ Ks, K ≤ U := Finset.mem_filter

omit [Fintype σ] in
/-- .                                                                                          -/
theorem hit_of_mem {P : LinearMap.BilinForm ℝ E} {A : (σ → ℝ) →ₗ[ℝ] E}
    {X : Submodule ℝ E} {x : σ → ℝ} (hx : A x ∈ X) (T : Finset (Submodule ℝ E)) :
    ∀ U ∈ T, X ≤ P.orthogonal U → x ∈ cut P A U := fun _ _ h ↦ h hx

/-- .                                                                             -/
def PairRank (P : LinearMap.BilinForm ℝ E) (A : (σ → ℝ) →ₗ[ℝ] E)
    (Y : Finset (Submodule ℝ E)) : Prop :=
  ∀ U ∈ Y, ∀ V ∈ Y, finrank ℝ ((U ⊔ V).map (A.dualMap.comp P)) =
    min (finrank ℝ ↥(U ⊔ V)) (finrank ℝ (σ → ℝ))

/-- .                                                                    -/
def RegularPair (P : LinearMap.BilinForm ℝ E) (A : (σ → ℝ) →ₗ[ℝ] E) (e : ℕ)
    (U V : Submodule ℝ E) : Prop :=
  let J := P.orthogonal (U ⊔ V)
  finrank ℝ (A.range ⊓ J : Submodule ℝ E) = finrank ℝ J - e ∧
    finrank ℝ (P.restrict (A.range ⊓ J)).range =
      min (finrank ℝ (P.restrict J).range) (finrank ℝ (A.range ⊓ J : Submodule ℝ E))

/-- .                                                                         -/
def RankSigns (B : LinearMap.BilinForm ℝ (σ → ℝ)) (m r : ℕ) (L : Submodule ℝ (σ → ℝ)) : Prop :=
  finrank ℝ L = m ∧ r ≤ finrank ℝ (B.restrict L).range ∧
    (∃ z ∈ L, 0 < B z z) ∧ (∃ z ∈ L, B z z < 0)

/-- .                                                                              -/
def Full (B : LinearMap.BilinForm ℝ (σ → ℝ)) (S : Set (MvPolynomial σ ℝ))
    (L : Submodule ℝ (σ → ℝ)) : Prop := ∀ y ∈ L, B y y = 0 → ∀ p ∈ S, eval y p = 0

variable [FiniteDimensional ℝ E]

omit [Fintype σ] in
/-- .                                                      -/
theorem cut_injOn (P : LinearMap.BilinForm ℝ E) (A : (σ → ℝ) →ₗ[ℝ] E)
    (Y : Finset (Submodule ℝ E)) {f : ℕ} (hu : ∀ U ∈ Y, finrank ℝ U = f+1)
    (hn : f+1 < finrank ℝ (σ → ℝ)) (pair : PairRank P A Y) : Set.InjOn (cut P A) Y := by
  intro U hU V hV h
  have he : U.map (A.dualMap.comp P) = V.map (A.dualMap.comp P) := by
    simpa only [cut, QuadJet17.cutPolar_eq, Subspace.dualCoannihilator_dualAnnihilator_eq] using
      congrArg Submodule.dualAnnihilator h
  have hp := pair U hU V hV
  rw [Submodule.map_sup, he, sup_idem] at hp
  have hv := (Submodule.finrank_map_le (A.dualMap.comp P) V).trans (hu V hV).le
  have hd : finrank ℝ ↥(U ⊔ V) ≤ f+1 := by omega
  exact (Submodule.eq_of_le_of_finrank_le le_sup_left (hd.trans (hu U hU).ge)).trans
    (Submodule.eq_of_le_of_finrank_le le_sup_right (hd.trans (hu V hV).ge)).symm

/-- .                                                                               
                                                                                  
                                                                                      -/
theorem pairRank_of_section_dims (P : LinearMap.BilinForm ℝ E) (hn : P.Nondegenerate)
    (A : (σ → ℝ) →ₗ[ℝ] E) (ha : Function.Injective A) (Y : Finset (Submodule ℝ E)) {e : ℕ}
    (hH : finrank ℝ (σ → ℝ) + e = finrank ℝ E)
    (dim : ∀ U ∈ Y, ∀ V ∈ Y, let J := P.orthogonal (U ⊔ V)
      finrank ℝ (A.range ⊓ J : Submodule ℝ E) = finrank ℝ J - e) : PairRank P A Y := by
  intro U hU V hV
  let J := P.orthogonal (U ⊔ V)
  have hc : finrank ℝ (J.comap A) = finrank ℝ (A.range ⊓ J : Submodule ℝ E) :=
    (Submodule.equivMapOfInjective A ha (J.comap A)).finrank_eq.trans
      (congrArg (fun L : Submodule ℝ E ↦ finrank ℝ L) (Submodule.map_comap_eq A J))
  change finrank ℝ (cut P A (U ⊔ V)) = _ at hc
  rw [cut, QuadJet17.cutPolar_eq] at hc
  have hdual := Subspace.finrank_add_finrank_dualCoannihilator_eq ((U ⊔ V).map (A.dualMap.comp P))
  have ho : finrank ℝ J = finrank ℝ E - finrank ℝ ↥(U ⊔ V) := LinearMap.BilinForm.finrank_orthogonal hn _
  have hd : finrank ℝ (A.range ⊓ J : Submodule ℝ E) = finrank ℝ J - e := dim U hU V hV
  have hs := Submodule.finrank_le (U ⊔ V)
  omega

/-- .                                                                                    
                                                           -/
theorem pairRank_of_equiv (P : LinearMap.BilinForm ℝ E) (hn : P.Nondegenerate)
    (A : (σ → ℝ) ≃ₗ[ℝ] E) (Y : Finset (Submodule ℝ E)) : PairRank P A.toLinearMap Y := by
  refine pairRank_of_section_dims (σ := σ) P hn A.toLinearMap A.injective Y (e := 0) (by simpa using A.finrank_eq) ?_
  intro U _ V _
  have ht : A.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr A.surjective
  dsimp only
  rw [ht, top_inf_eq, Nat.sub_zero]

/-- .                                                                                
                                                                                      
                                                                                   -/
theorem lift_packages (P : LinearMap.BilinForm ℝ E) (A : (σ → ℝ) →ₗ[ℝ] E)
    (Y : Finset (Submodule ℝ E)) {m f : ℕ} (hm : 2 ≤ m) (hH : finrank ℝ (σ → ℝ) = m+1+f)
    (hu : ∀ U ∈ Y, finrank ℝ U = f+1) (pair : PairRank P A Y)
    (Z : Finset (Submodule ℝ (σ → ℝ))) (hr : ∀ W ∈ Z, finrank ℝ W = m+1) :
    ∃ Ks : Finset (Submodule ℝ E), Ks.card ≤ Z.card ∧
      (∀ K ∈ Ks, finrank ℝ K = f ∧ (∃ U ∈ Y, K ≤ U) ∧
        ∃ W ∈ Z, K.map (A.dualMap.comp P) = W.dualAnnihilator) ∧
      ∀ U ∈ Y, (∃ W ∈ Z, cut P A U ≤ W) ↔ ∃ K ∈ Ks, K ≤ U := by
  classical
  let fiber (W : Submodule ℝ (σ → ℝ)) := Y.filter fun U ↦ cut P A U ≤ W
  let active := Z.filter fun W ↦ (fiber W).Nonempty
  have one (w : active) : ∃ K : Submodule ℝ E, finrank ℝ K = f ∧
      (∀ U ∈ fiber w.val, K ≤ U) ∧ K.map (A.dualMap.comp P) = w.val.dualAnnihilator := by
    obtain ⟨hw, hn⟩ := Finset.mem_filter.mp w.prop
    let _ : Nonempty ↥(fiber w.val) := hn.to_subtype
    obtain ⟨K, hK, hall, he⟩ := QuadJet17.package_core P A (Subtype.val : fiber w.val → _) w.val
      hm hH (hr _ hw) (fun i ↦ hu _ (Finset.mem_filter.mp i.prop).1)
      (fun i ↦ (Finset.mem_filter.mp i.prop).2)
      (fun i j ↦ pair _ (Finset.mem_filter.mp i.prop).1 _ (Finset.mem_filter.mp j.prop).1)
    exact ⟨K, hK, fun U hU ↦ hall ⟨U,hU⟩, he⟩
  choose k hdim hle hmap using one
  let Ks := active.attach.image k
  refine ⟨Ks, ?_, ?_, ?_⟩
  · calc Ks.card ≤ active.attach.card := Finset.card_image_le
         _ = active.card := Finset.card_attach
         _ ≤ Z.card := Finset.card_filter_le ..
  · intro K hK
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨hw, U, hU⟩ := Finset.mem_filter.mp w.prop
    exact ⟨hdim w, ⟨U, (Finset.mem_filter.mp hU).1, hle w U hU⟩, w, hw, hmap w⟩
  · intro U hU
    constructor
    · rintro ⟨W, hW, hs⟩
      have inF : U ∈ fiber W := Finset.mem_filter.mpr ⟨hU, hs⟩
      let w : active := ⟨W, Finset.mem_filter.mpr ⟨hW,U,inF⟩⟩
      exact ⟨k w, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hle w _ inF⟩
    · rintro ⟨K, hK, hKU⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hK
      refine ⟨w, (Finset.mem_filter.mp w.prop).1, ?_⟩
      rw [cut, QuadJet17.cutPolar_eq]
      have hb := Submodule.dualCoannihilator_anti (Submodule.map_mono (f := A.dualMap.comp P) hKU)
      simpa only [hmap, Subspace.dualAnnihilator_dualCoannihilator_eq] using hb

/-- .                                                                                  
                                                                                          
                                                                                      -/
theorem split_core_packages (P : LinearMap.BilinForm ℝ E) (hs : P.IsSymm) (hn : P.Nondegenerate)
    (A : (σ → ℝ) →ₗ[ℝ] E) (ha : Function.Injective A) (S : Set (MvPolynomial σ ℝ))
    {d e f D F m : ℕ} (deg : ∀ p ∈ S, p.totalDegree ≤ D)
    (cert : TopQuad17.ProjectionCertificate (m+1) F {z | ∀ p ∈ S, eval z p = 0})
    (hN : finrank ℝ E = 2*d+2) (hm : d+1 ≤ m-2+e) (hmpos : 2 < m)
    (hH : finrank ℝ (σ → ℝ) = m+1+f) (Y : Finset (Submodule ℝ E))
    (hu : ∀ U ∈ Y, finrank ℝ U = f+1) (pair : PairRank P A Y)
    (good : ∀ U ∈ Y, RankSigns (sectionForm P A) m 3 (cut P A U))
    (full : ∀ U ∈ Y, Full (sectionForm P A) S (cut P A U))
    (reg : ∀ U ∈ Y, ∀ V ∈ Y, U ≠ V → RegularPair P A e U V) :
    ∃ Ks : Finset (Submodule ℝ E), Ks.card ≤ TopQuad17.bound (Fintype.card σ) F ∧
      (∀ K ∈ Ks, finrank ℝ K = f ∧ ∃ U ∈ Y, K ≤ U) ∧
      ∀ (X : Submodule ℝ E) (x : σ → ℝ) (T : Finset (Submodule ℝ E)), T ⊆ Y →
        sectionForm P A x x = 0 → finrank ℝ (FlatDivisor.tangent S x) ≤ m →
        (∀ U ∈ T, X ≤ P.orthogonal U → x ∈ cut P A U) →
        (residual P X T Ks).card ≤ 2*max D 1 ∨ ∃ M : Submodule ℝ E,
          finrank ℝ M = d+1 ∧ P.orthogonal M = M ∧ X ≤ M ∧ ∀ U ∈ residual P X T Ks, U ≤ M := by
  obtain ⟨Z, hZ, hinfo, row⟩ := QuadJet17.split_packages P hs hn A ha S deg cert hN hm hmpos
  obtain ⟨Ks, hcount, cores, cover⟩ := lift_packages P A Y hmpos.le hH hu pair Z
    (fun W hW ↦ (hinfo W hW).1)
  refine ⟨Ks, hcount.trans hZ, fun K hK ↦ ⟨(cores K hK).1, (cores K hK).2.1⟩, ?_⟩
  intro X x T hTY hx ht hit
  have sub : residual P X T Ks ⊆ Y := fun _ h ↦ hTY (mem_residual.mp h).1
  exact row x X _ ((cut_injOn P A Y hu (by omega) pair).mono sub) hx ht
    (fun _ h ↦ ⟨(mem_residual.mp h).2.1, hit _ (mem_residual.mp h).1 (mem_residual.mp h).2.1⟩)
    (fun U h ↦ good U (sub h)) (fun U h ↦ full U (sub h))
    (fun U h W hW hle ↦ (mem_residual.mp h).2.2 ((cover U (sub h)).mp ⟨W,hW,hle⟩))
    (fun U hU V hV ↦ reg U (sub hU) V (sub hV))

/-- .                                                                             -/
theorem nonnull_hyperplane (P : LinearMap.BilinForm ℝ E) (hs : P.IsSymm)
    {K U : Submodule ℝ E} (hKU : K ≤ U) (hd : finrank ℝ K + 1 = finrank ℝ U)
    (hr : 3 ≤ finrank ℝ (P.restrict U).range) : ∃ z ∈ K, P z z ≠ 0 := by
  by_contra! h
  have hb := QuadJet17.rank_le_twice_codim (P.restrict U) ⟨fun x y ↦ hs.eq x.val y.val⟩
    (K.submoduleOf U) (fun z hz ↦ h z.val hz)
  have hJ : finrank ℝ (K.submoduleOf U) = finrank ℝ K := (Submodule.submoduleOfEquivOfLe hKU).finrank_eq
  omega

/-- .                                                                            
                                                                                    
                                                                                    
                                                                                   -/
theorem rank_five_core_packages (P : LinearMap.BilinForm ℝ E) (hs : P.IsSymm)
    (A : (σ → ℝ) →ₗ[ℝ] E) (S : Set (MvPolynomial σ ℝ))
    {e D F m : ℕ} (deg : ∀ p ∈ S, p.totalDegree ≤ D)
    (cert : TopQuad17.ProjectionCertificate (m+1) F {z | ∀ p ∈ S, eval z p = 0})
    (hm : 2 ≤ m) (hH : finrank ℝ (σ → ℝ) = m+1+(e+1)) (Y : Finset (Submodule ℝ E))
    (hu : ∀ U ∈ Y, finrank ℝ U = e+2) (nonflat : ∀ U ∈ Y, 3 ≤ finrank ℝ (P.restrict U).range)
    (pair : PairRank P A Y) (good : ∀ U ∈ Y, RankSigns (sectionForm P A) m 5 (cut P A U))
    (full : ∀ U ∈ Y, Full (sectionForm P A) S (cut P A U)) :
    ∃ Ks : Finset (Submodule ℝ E), Ks.card ≤ TopQuad17.bound (Fintype.card σ) F ∧
      (∀ K ∈ Ks, finrank ℝ K = e+1 ∧ (∃ U ∈ Y, K ≤ U) ∧ ∃ z ∈ K, P z z ≠ 0) ∧
      ∀ (X : Submodule ℝ E) (x : σ → ℝ) (T : Finset (Submodule ℝ E)), T ⊆ Y →
        sectionForm P A x x = 0 → finrank ℝ (FlatDivisor.tangent S x) ≤ m →
        (∀ U ∈ T, X ≤ P.orthogonal U → x ∈ cut P A U) → (residual P X T Ks).card ≤ max D 1 := by
  classical
  obtain ⟨Z,hZ,hinfo,row⟩ := QuadJet17.packages_of_rank_five (sectionForm P A)
    ⟨fun x y ↦ hs.eq (A x) (A y)⟩ S deg cert
  obtain ⟨Ks, hcount, cores, cover⟩ := lift_packages P A Y hm hH hu pair Z (fun W hW ↦ (hinfo W hW).1)
  refine ⟨Ks, hcount.trans hZ, ?_, ?_⟩
  · intro K hK
    obtain ⟨hdim, ⟨U,hU,hKU⟩, -⟩ := cores K hK
    exact ⟨hdim, ⟨U,hU,hKU⟩, nonnull_hyperplane P hs hKU (by rw [hdim,hu _ hU]) (nonflat U hU)⟩
  · intro X x T hTY hx ht hit
    let N := residual P X T Ks
    have sub : N ⊆ Y := fun _ h ↦ hTY (mem_residual.mp h).1
    have hi : Set.InjOn (cut P A) N := (cut_injOn P A Y hu (by omega) pair).mono sub
    change N.card ≤ _
    rw [← Finset.card_image_of_injOn hi]
    apply row x (N.image (cut P A)) hx ht
    · intro L hL
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hL
      exact ⟨hit U (mem_residual.mp hU).1 (mem_residual.mp hU).2.1, good U (sub hU)⟩
    · intro L hL
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hL
      exact full U (sub hU)
    · intro L hL W hW hle
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hL
      exact (mem_residual.mp hU).2.2 ((cover U (sub hU)).mp ⟨W, hW, hle⟩)

end Erdos1083.QuadCorePackages21
