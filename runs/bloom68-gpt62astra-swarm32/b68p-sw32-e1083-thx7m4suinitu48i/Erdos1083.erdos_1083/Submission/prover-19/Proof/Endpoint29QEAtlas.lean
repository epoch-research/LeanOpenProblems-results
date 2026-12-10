import Submission.Proof.Endpoint29
import Submission.Proof.Work.RealCoordRank
import Submission.Proof.Work.RQEDependence

/-! .                                                            

                                                                                       
                                                                                        
                                                                                       
-/

open Set MvPolynomial
open scoped Classical Topology
noncomputable section
namespace Erdos1083
namespace RQE

/-- .                                                                             -/
theorem IsBoundedDictionary.signControls {σ K : Type*} [CommRing K] {ν : K →+* ℝ}
    {S : Set (σ → ℝ)} {D : ℕ} {T : Finset (MvPolynomial σ K)}
    (h : IsBoundedDictionary ν S D T) : Strat.Block.SignControls ν T S :=
  fun x hx y hm => (h.controls x y hm).mp hx

end RQE
namespace Strat.Block

open RealRank

variable {σ : Type*} {S : Set (σ → ℝ)} {k d : ℕ}

/-- .                                                                              
                                                         -/
private theorem open_restrict {I J : Type*} (e : J ↪ I) :
    IsOpenMap (fun z : I → ℝ => z ∘ e) := by
  let split := Homeomorph.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ => ℝ)
  let a := Equiv.ofInjective e e.injective
  exact (Homeomorph.piCongrLeft (Y := fun _ => ℝ) a).symm.isOpenMap.comp
    (isOpenMap_fst.comp split.isOpenMap)

private theorem project_restrict {I J : Type*} {f : I → σ} (e : J ↪ I)
    (h : (interior (project f S)).Nonempty) : (interior (project (f ∘ e) S)).Nonempty := by
  have hi := (h.image (fun z : I → ℝ => z ∘ e)).mono ((open_restrict e).image_interior_subset _)
  simpa only [project, Set.image_image, Function.comp_def] using hi

/-- .                                                                              
                                                               -/
theorem openProjection_map_univ (j : Fin k ↪ σ) (hj : (interior (project j S)).Nonempty) :
    OpenProjection S (Finset.univ.map j) := by
  let J := Finset.univ.map j
  let f (i : Fin k) : J := ⟨j i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let e : Fin k ≃ J := Equiv.ofBijective f ⟨fun _ _ h => j.injective (congrArg Subtype.val h), by
    rintro ⟨v, hv⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨i, rfl⟩⟩
  have he : (j : Fin k → σ) ∘ e.symm = (Subtype.val : J → σ) :=
    funext fun i => congrArg Subtype.val (e.apply_symm_apply i)
  change (interior (project (Subtype.val : J → σ) S)).Nonempty
  rw [← he]
  exact project_restrict e.symm.toEmbedding hj

/-- .                                                                                 -/
theorem ProjGE.dim_le [Fintype σ] (h : ProjGE S k) : k ≤ dim S := by
  obtain ⟨j, hj⟩ := h
  have hJ := mem_active.mpr (openProjection_map_univ j hj)
  simpa only [dim, Finset.card_map, Finset.card_univ, Fintype.card_fin] using
    Finset.le_sup (f := Finset.card) hJ

theorem projLE_of_dim_le [Fintype σ] (hd : dim S ≤ d) : ProjLE S d :=
  fun _ hk => hk.dim_le.trans hd

theorem ProjGE.nonempty (h : ProjGE S k) : S.Nonempty := by
  obtain ⟨_, hj⟩ := h
  exact (hj.mono interior_subset).of_image

@[simp] theorem projGE_zero_iff : ProjGE S 0 ↔ S.Nonempty := by
  refine ⟨ProjGE.nonempty, fun h => ?_⟩
  let j : Fin 0 ↪ σ := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  refine ⟨j, ?_⟩
  rw [(h.image (fun x : σ → ℝ => x ∘ j)).eq_univ, interior_univ]
  exact Set.univ_nonempty

/-- .                                                                                    -/
theorem projGE_iff [Fintype σ] : ProjGE S k ↔ S.Nonempty ∧ k ≤ dim S := by
  refine ⟨fun h => ⟨h.nonempty, h.dim_le⟩, ?_⟩
  rintro ⟨hS, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact projGE_zero_iff.mpr hS
  obtain ⟨I, hI, hle⟩ := (Finset.le_sup_iff (s := active S) (f := Finset.card) hpos).mp hk
  let e := (Fin.castLEEmb hle).trans I.equivFin.symm.toEmbedding
  exact ⟨e.trans (Function.Embedding.subtype _), project_restrict e (mem_active.mp hI)⟩

theorem projLE_iff_dim_le [Fintype σ] : ProjLE S d ↔ dim S ≤ d := by
  refine ⟨fun h => Finset.sup_le fun I hI => ?_, projLE_of_dim_le⟩
  exact h I.card ⟨I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _),
    project_restrict I.equivFin.symm.toEmbedding (mem_active.mp hI)⟩

variable {n D : ℕ} {K : Type*} [CommRing K]

/-- .                                                                              
                                                                           -/
structure SupportAtlas (b : Block (Fin n) K) (ν : K →+* ℝ) (S : Set (Fin n → ℝ))
    (B : ℕ) (L : Finset (Block (Fin n) K)) : Prop where
  card_le : L.card ≤ B
  rank : ∀ c ∈ L, b.k ≤ c.k ∧ c.k ≤ n
  inherits : ∀ c ∈ L, Set.range b.eqn ⊆ Set.range c.eqn
  complexity_le : ∀ c ∈ L, c.guardedComplexity ≤ B
  freeDim_le : ∀ c ∈ L, n - c.k ≤ dim S
  witness : ∀ c ∈ L, ∃ x, c.PatchAt ν S x ∧ (b.mapCoeff ν).ValidAt (eval x)
  cover : ∀ x ∈ S, (b.mapCoeff ν).ValidAt (eval x) → ∃ c ∈ L, c.PatchAt ν S x

theorem exists_supportAtlas (b : Block (Fin n) K) (ν : K →+* ℝ) {S : Set (Fin n → ℝ)}
    {T : Finset (MvPolynomial (Fin n) K)} (hS : RQE.IsBoundedDictionary ν S D T)
    (hb : b.guardedComplexity ≤ D) :
    ∃ L, SupportAtlas b ν S (supportBound (Fin n) D) L := by
  obtain ⟨L, hcard, hL, hcover⟩ := b.exists_sign_patches ν S T hS.signControls hb hS.card_le hS.degree_le
  let used (c : Block (Fin n) K) := ∃ x, c.PatchAt ν S x ∧ (b.mapCoeff ν).ValidAt (eval x)
  refine ⟨L.filter used, ⟨(Finset.card_filter_le ..).trans hcard, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    obtain ⟨hc, x, hx, _⟩ := Finset.mem_filter.mp hc
    exact ⟨(hL c hc).1, by simpa only [mapCoeff, Fintype.card_fin] using hx.1.size_le⟩
  · exact fun c hc => (hL c (Finset.mem_filter.mp hc).1).2.1
  · exact fun c hc => (hL c (Finset.mem_filter.mp hc).1).2.2
  · intro c hc
    obtain ⟨_, x, hx, _⟩ := Finset.mem_filter.mp hc
    exact hx.projGE.dim_le
  · exact fun _ hc => (Finset.mem_filter.mp hc).2
  · intro x hx hv
    obtain ⟨c, hc, hp⟩ := hcover x hx hv
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, x, hp, hv⟩, hp⟩

private theorem start_minor (σ K : Type*) [CommRing K] : (start σ K).minor = 1 :=
  Matrix.det_isEmpty (n := Fin 0)

theorem start_valid (ν : K →+* ℝ) (x : σ → ℝ) : ((start σ K).mapCoeff ν).ValidAt (eval x) := by
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  rw [mapCoeff_minor, start_minor, map_one, map_one]
  exact one_ne_zero

/-- .                                                                             
                                                        -/
theorem exists_start_supportAtlas (ν : K →+* ℝ) {S : Set (Fin n → ℝ)}
    {T : Finset (MvPolynomial (Fin n) K)} (hS : RQE.IsBoundedDictionary ν S D T) :
    ∃ L, SupportAtlas (start (Fin n) K) ν S (supportBound (Fin n) D) L ∧
      ∀ x ∈ S, ∃ c ∈ L, c.PatchAt ν S x := by
  have hb : (start (Fin n) K).guardedComplexity ≤ D := by
    rw [guardedComplexity, start_minor]
    simp [complexity, start]
  obtain ⟨L, ha⟩ := (start (Fin n) K).exists_supportAtlas ν hS hb
  exact ⟨L, ha, fun x hx => ha.cover x hx (start_valid ν x)⟩

end Strat.Block
end Erdos1083
end
