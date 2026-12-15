import Submission.HN.WindingCharge
import Submission.HN.WindingFill
import Mathlib.Topology.Separation.DisjointCover

/-!
# Compact rectangular patches for the surviving label graphs

A patch at a tree root avoids the simultaneous zero-dimensional cuts on its
frontier. At a nontree root one can also avoid the missing pair connector:
compact component separation is applied to the pair set enlarged by the
triple locus and the root cuts. The patch is then filled by the collar rule.
-/

open Set Metric Topology TopologicalSpace HN.PairCut HN.Rim

namespace HN.Winding

noncomputable section

theorem td_mono {X : Type*} [TopologicalSpace X] {A B : Set X} (h : IsTotallyDisconnected B)
    (hAB : A ⊆ B) : IsTotallyDisconnected A := fun K hK hc ↦ h K (hK.trans hAB) hc

/-- The coordinate identification used for rectangular patches. It is a
homeomorphism, not an isometry for the two choices of metric. -/
def planeChart : ℂ ≃ₜ Plane := Complex.equivRealProdCLM.toHomeomorph

theorem exists_complex_patch_between {C₀ O : Set ℂ} (hc : IsCompact C₀) (ho : IsOpen O) (hco : C₀ ⊆ O) :
    ∃ D : Set ℂ, IsCompact D ∧ C₀ ⊆ interior D ∧ D ⊆ O := by
  obtain ⟨n,A,hA,hB⟩ := exists_patch_between (hc.image planeChart.continuous) (planeChart.isOpenMap O ho)
    (Set.image_mono hco)
  let D := planeChart ⁻¹' patch n A
  refine ⟨D, planeChart.isCompact_preimage.2 (isCompact_patch n A), ?_, ?_⟩
  · intro x hx
    change x ∈ interior (planeChart ⁻¹' patch n A)
    rw [← planeChart.preimage_interior]
    exact hA (mem_image_of_mem planeChart hx)
  · intro x hx
    obtain ⟨y,hy,he⟩ := hB hx
    exact (planeChart.injective he) ▸ hy

/-- Enlarging a compact core by a clopen part of a relatively zero-dimensional
obstacle gives a patch whose frontier misses the entire obstacle. -/
theorem exists_patch_avoiding_totallyDisconnected {C₀ O Z : Set ℂ}
    (hc : IsCompact C₀) (ho : IsOpen O) (hco : C₀ ⊆ O) (hZ : IsClosed Z)
    (htd : IsTotallyDisconnected (O ∩ Z)) :
    ∃ D : Set ℂ, IsCompact D ∧ C₀ ⊆ interior D ∧ D ⊆ O ∧ Disjoint (frontier D) Z := by
  obtain ⟨D₀,hD₀,hCD,hDO⟩ := exists_complex_patch_between hc ho hco
  let K := D₀ ∩ Z
  have hK := hD₀.inter_right hZ
  have htdK : IsTotallyDisconnected K := td_mono htd (inter_subset_inter_left _ hDO)
  obtain ⟨L,R,hL,hR,hLR,hd,hLB,hRC⟩ := HN.Planar.exists_compact_partition hK hc.isClosed
    (B := (interior D₀)ᶜ) isOpen_interior.isClosed_compl (by
      intro x hx
      apply Set.disjoint_left.2
      intro y hy hyB
      have he := htdK _ (connectedComponentIn_subset K x) isPreconnected_connectedComponentIn
        hy (mem_connectedComponentIn hx.1)
      exact hyB (he ▸ hCD hx.2))
  have hsub : C₀ ∪ L ⊆ interior D₀ \ R := by
    rintro x (hx | hx)
    · exact ⟨hCD hx, fun h ↦ Set.disjoint_left.mp hRC h hx⟩
    · exact ⟨of_not_not (fun h ↦ Set.disjoint_left.mp hLB hx h), Set.disjoint_left.mp hd hx⟩
  obtain ⟨D,hD,hint,hsubD⟩ := exists_complex_patch_between (hc.union hL)
    (isOpen_interior.sdiff hR.isClosed) hsub
  refine ⟨D,hD,subset_union_left.trans hint,
    hsubD.trans (sdiff_subset.trans (interior_subset.trans hDO)), Set.disjoint_left.mpr ?_⟩
  intro x hx hxZ
  have hxD : x ∈ D := hD.isClosed.frontier_subset hx
  have hxK : x ∈ K := ⟨interior_subset (hsubD hxD).1,hxZ⟩
  have hxL := (show x ∈ L ∪ R from hLR.symm ▸ hxK).resolve_right (hsubD hxD).2
  exact hx.2 (hint (Or.inr hxL))

/-- Local pair cuts together with the entire triple locus. -/
def rootObstacle (P : Paint) (p : ℂ) : Set ℂ := tripleSet P ∪ rootPairObstacles P p

theorem isClosed_rootObstacle (P : Paint) (p : ℂ) : IsClosed (rootObstacle P p) :=
  (isClosed_tripleSet P).union (isClosed_rootPairObstacles P p)

private theorem td_on_closed_of_root_window (P : Paint) (p : ℂ) {C B : Set ℂ} (hc : IsClosed C)
    (hCB : C ⊆ B) (hTD : IsTotallyDisconnected (B ∩ rootPairObstacles P p)) :
    IsTotallyDisconnected (C ∩ rootObstacle P p) := by
  let F : Bool → Set ℂ := fun b ↦ if b then C ∩ tripleSet P else C ∩ rootPairObstacles P p
  have hF₁ : ∀ b, IsClosed (F b) := by
    intro b; cases b
    · exact hc.inter (isClosed_rootPairObstacles P p)
    · exact hc.inter (isClosed_tripleSet P)
  have hF₂ : ∀ b, IsTotallyDisconnected (F b) := by
    intro b; cases b
    · exact td_mono hTD (inter_subset_inter_left _ hCB)
    · exact td_mono (isTotallyDisconnected_tripleSet P) inter_subset_right
  have he : C ∩ rootObstacle P p = ⋃ b, F b := by
    ext x
    simp only [F, rootObstacle, mem_inter_iff, mem_union, mem_iUnion, Bool.exists_bool, Bool.false_eq_true,
      if_false, if_true]
    constructor
    · rintro ⟨hc, ht | hp⟩
      · exact Or.inr ⟨hc,ht⟩
      · exact Or.inl ⟨hc,hp⟩
    · rintro (⟨hc,hp⟩ | ⟨hc,ht⟩)
      · exact ⟨hc,Or.inr hp⟩
      · exact ⟨hc,Or.inl ht⟩
  rw [he]
  exact HN.Planar.isTotallyDisconnected_iUnion_finite hF₁ hF₂

theorem exists_root_window (P : Paint) (p : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ (∀ x ∈ ball p r, P.labels x ⊆ P.labels p) ∧
      IsTotallyDisconnected (ball p r ∩ rootObstacle P p) := by
  obtain ⟨r,hr,hceil,hTD⟩ := rootPairObstacles_window P p
  let s := min (r/2) ε
  have hs : 0 < s := lt_min (half_pos hr) hε
  have hsub : closedBall p s ⊆ ball p r := closedBall_subset_ball ((min_le_left ..).trans_lt (half_lt_self hr))
  have ht := td_on_closed_of_root_window P p isClosed_closedBall hsub hTD
  exact ⟨s,hs,min_le_right .., fun x hx ↦ hceil x (hsub (ball_subset_closedBall hx)),
    td_mono ht (inter_subset_inter_left _ ball_subset_closedBall)⟩

/-- At a non-tree root a missing pair continuum can be avoided on a small
patch frontier, at the same time as all the zero-dimensional cuts. -/
theorem exists_missing_pair_patch (P : Paint) {p : ℂ} {O : Set ℂ} (ho : IsOpen O) (hp : p ∈ O)
    (htd : IsTotallyDisconnected (O ∩ rootObstacle P p)) {i j : Label}
    (hi : p ∈ P.F i) (hj : p ∈ P.F j) (hn : ¬ HasPairConnector P p i j) :
    ∃ D : Set ℂ, IsCompact D ∧ p ∈ interior D ∧ D ⊆ O ∧
      Disjoint (frontier D) (rootObstacle P p ∪ (P.F i ∩ P.F j)) := by
  obtain ⟨D₀,hD₀,hpD,hDO⟩ := exists_complex_patch_between (C₀ := {p}) isCompact_singleton ho
    (singleton_subset_iff.2 hp)
  let Z := D₀ ∩ rootObstacle P p
  have hdZ : IsCompact Z := hD₀.inter_right (isClosed_rootObstacle P p)
  have hcZ : IsTotallyDisconnected Z := td_mono htd (inter_subset_inter_left _ hDO)
  have hpint := hpD (mem_singleton p)
  obtain ⟨L,R,hL,hR,hcov,hd,hpL,hLB⟩ := compact_partition_of_no_pairConnector P hD₀ hdZ hcZ
    (B := (interior D₀)ᶜ) isOpen_interior.isClosed_compl (not_not_intro hpint)
    ⟨interior_subset hpint, hi,hj⟩ hn
  have hsub : L ⊆ interior D₀ \ R := fun x hx ↦
    ⟨of_not_not (fun h ↦ Set.disjoint_left.mp hLB hx h), Set.disjoint_left.mp hd hx⟩
  obtain ⟨D,hD,hint,hsubD⟩ := exists_complex_patch_between hL (isOpen_interior.sdiff hR.isClosed) hsub
  refine ⟨D,hD,hint hpL,hsubD.trans (sdiff_subset.trans (interior_subset.trans hDO)),Set.disjoint_left.mpr ?_⟩
  intro x hx hz
  have hD' := hsubD (hD.isClosed.frontier_subset hx)
  have hxD₀ := interior_subset hD'.1
  have hxK : x ∈ (D₀ ∩ (P.F i ∩ P.F j)) ∪ Z := hz.elim
    (fun h ↦ Or.inr ⟨hxD₀,h⟩) (fun h ↦ Or.inl ⟨hxD₀,h⟩)
  exact hx.2 (hint ((show x ∈ L ∪ R from hcov.symm ▸ hxK).resolve_right hD'.2))

/-- A compact cleared frontier has a single open collar on which all sufficiently
small thresholds pass the ceiling and simultaneous omission tests. -/
theorem exists_open_clearance (P : Paint) {K : Set ℂ} (hK : IsCompact K) (hKT : K ⊆ (tripleSet P)ᶜ)
    (J : Set Label) (B : Set (Label × Label))
    (hJ : ∀ i ∉ J, ∀ x ∈ K, x ∉ P.F i)
    (hB : ∀ ij ∈ B, ∀ x ∈ K, x ∉ P.F ij.1 ∩ P.F ij.2) :
    ∃ δ > 0, ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ ∃ hV : V ⊆ (tripleSet P)ᶜ,
      ∀ (η : ℝ) (hη : 0 < η), η ≤ δ → ∀ x : V,
        (∀ i, 0 < (supportMap P η hη (incl hV x)).val i → i ∈ J) ∧
        (∀ i j, (i,j) ∈ B → ¬ (0 < (supportMap P η hη (incl hV x)).val i ∧
          0 < (supportMap P η hη (incl hV x)).val j)) := by
  let d := clearanceTest P (J := J) (B := B)
  obtain ⟨ε,hε,_,he⟩ := exists_small_threshold hK d (continuous_clearanceTest P)
    (fun i x hx ↦ clearanceTest_pos P (fun j hj ↦ hJ j hj x hx) (fun ij hij ↦ hB ij hij x hx) i)
  let V : Set ℂ := (tripleSet P)ᶜ ∩ ⋂ i, {x | ε/2 < d i x}
  have hV : V ⊆ (tripleSet P)ᶜ := inter_subset_left
  refine ⟨ε/2,half_pos hε,V,(isClosed_tripleSet P).isOpen_compl.inter
    (isOpen_iInter_of_finite (fun i ↦ isOpen_lt continuous_const (continuous_clearanceTest P i))),
    fun x hx ↦ ⟨hKT hx,mem_iInter.2 fun i ↦ (half_lt_self hε).trans_le (he i x hx)⟩,
    hV, fun η hη hle x ↦ ⟨?_,?_⟩⟩
  · intro i hi
    by_contra h
    have hdist := mem_iInter.1 x.2.2 (Sum.inl ⟨i,h⟩)
    exact not_lt_of_ge (hle.trans hdist.le) (supportMap_dist_lt hη hi)
  · rintro i j hij ⟨hi,hj⟩
    have hdist := mem_iInter.1 x.2.2 (Sum.inr ⟨(i,j),hij⟩)
    exact not_lt_of_ge (hle.trans hdist.le) (max_lt (supportMap_dist_lt hη hi) (supportMap_dist_lt hη hj))

/-- Replace labels outside the ceiling by one allowed label. It fixes the
frontier pointwise, so an extension in the global skeleton can always be made
ceiling-constrained throughout the patch. -/
def paletteMap (P : Paint) (p : ℂ) : C(globalSkeleton,globalSkeleton) := by
  classical
  let ρ : Label → Label := fun i ↦ if i ∈ P.labels p then i else (P.labels_nonempty p).choose
  exact skeletonMap ρ (respects_top _ _)

theorem paletteMap_pos (P : Paint) (p : ℂ) (w : globalSkeleton) {i : Label}
    (h : 0 < (paletteMap P p w).val i) : i ∈ P.labels p := by
  obtain ⟨j,hj,_⟩ := exists_of_push_pos h
  rw [← hj]
  split_ifs with h'
  · exact h'
  · exact (P.labels_nonempty p).choose_spec

theorem paletteMap_fixes (P : Paint) (p : ℂ) (w : globalSkeleton)
    (h : ∀ i, 0 < w.val i → i ∈ P.labels p) : paletteMap P p w = w := by
  classical
  let ρ : Label → Label := fun i ↦ if i ∈ P.labels p then i else (P.labels_nonempty p).choose
  apply Subtype.ext
  funext i
  change push ρ w.val i = w.val i
  rw [push, FunOnFinite.linearMap_apply_apply]
  by_cases hi : i ∈ P.labels p
  · have his : i ∈ Finset.univ.filter (fun j ↦ ρ j = i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, if_pos hi⟩
    apply Finset.sum_eq_single_of_mem i his
    intro j hj hji
    have hh : j ∉ P.labels p := by
      intro hj'
      exact hji ((if_pos hj').symm.trans (Finset.mem_filter.mp hj).2)
    exact (le_of_not_gt (fun hp ↦ hh (h j hp))).antisymm (coord_nonneg w j)
  · have hwi := (le_of_not_gt (fun hp ↦ hi (h i hp))).antisymm (coord_nonneg w i)
    rw [hwi]
    apply Finset.sum_eq_zero
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    by_contra hz
    have hp := h j (lt_of_le_of_ne (coord_nonneg w j) (Ne.symm hz))
    have e : j = i := (if_pos hp).symm.trans he
    exact hi (e ▸ hp)

/-- The finite geometric data needed for one exact support-preserving fill. -/
structure PatchFill (P : Paint) (ε : ℝ) where
  root : ℂ
  body : Set ℂ
  compact_body : IsCompact body
  near_root : body ⊆ ball root ε
  frontier_off_triple : frontier body ⊆ (tripleSet P)ᶜ
  exists_fill : ∃ δ > 0, ∀ (η : ℝ) (hη : 0 < η), η ≤ δ → ∃ g : C(ℂ,globalSkeleton),
    (∀ x : frontier body, g x = supportMap P η hη (incl frontier_off_triple x)) ∧
    (∀ x i, 0 < (g x).val i → i ∈ P.labels root)

private theorem exists_patchFill_of_collar (P : Paint) {p : ℂ} {D : Set ℂ} {ε : ℝ}
    (hD : IsCompact D) (hnear : D ⊆ ball p ε) (hceil : ∀ x ∈ D, P.labels x ⊆ P.labels p)
    (hcut : Disjoint (frontier D) (rootObstacle P p)) (B : Set (Label × Label))
    (hpair : ∀ ij ∈ B, ∀ x ∈ frontier D, x ∉ P.F ij.1 ∩ P.F ij.2)
    (hnull : ∀ {X : Type} [TopologicalSpace X] (f : C(X,globalSkeleton)),
      (∀ x i, 0 < (f x).val i → i ∈ P.labels p) →
      (∀ x i j, ({i,j} : Finset Label) ∈ rootMenu P p →
        ¬ (0 < (f x).val i ∧ 0 < (f x).val j)) →
      (∀ x i j, (i,j) ∈ B → ¬ (0 < (f x).val i ∧ 0 < (f x).val j)) → f.Nullhomotopic) :
    ∃ P₀ : PatchFill P ε, P₀.body = D := by
  let A := frontier D
  have hK : IsCompact A := hD.of_isClosed_subset isClosed_frontier hD.isClosed.frontier_subset
  have hAT : A ⊆ (tripleSet P)ᶜ := fun x hx hxt ↦ Set.disjoint_left.mp hcut hx (Or.inl hxt)
  let B' : Set (Label × Label) := B ∪ {ij | ({ij.1,ij.2} : Finset Label) ∈ rootMenu P p}
  have hB' : ∀ ij ∈ B', ∀ x ∈ A, x ∉ P.F ij.1 ∩ P.F ij.2 := by
    intro ij hij x hx hxe
    rcases hij with h | h
    · exact hpair ij h x hx hxe
    · apply Set.disjoint_left.mp hcut hx
      exact Or.inr ((mem_rootPairObstacles P).2 ⟨_,h,by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact (Paint.mem_labels P ..).2 hxe.1
        · exact (Paint.mem_labels P ..).2 hxe.2⟩)
  obtain ⟨δ,hδ,V,hVo,hAV,hVT,hV⟩ := exists_open_clearance P hK hAT (P.labels p : Set Label) B'
    (fun i hi x hx hpF ↦ hi (hceil x (hD.isClosed.frontier_subset hx) ((Paint.mem_labels P ..).2 hpF))) hB'
  refine ⟨⟨p,D,hD,hnear,hAT,δ,hδ,?_⟩,rfl⟩
  intro η hη hηδ
  let f := (supportMap P η hη).comp (incl hVT)
  have hc (x : V) (i : Label) (hi : 0 < (f x).val i) : i ∈ P.labels p := (hV η hη hηδ x).1 i hi
  have ht (x : V) (i j : Label) (h : (i,j) ∈ B') :
      ¬ (0 < (f x).val i ∧ 0 < (f x).val j) := (hV η hη hηδ x).2 i j h
  have hn := hnull f hc (fun x i j h ↦ ht x i j (Or.inr h)) (fun x i j h ↦ ht x i j (Or.inl h))
  obtain ⟨g,hg⟩ := exists_extension_of_nullhomotopic_collar isClosed_frontier hVo hAV f hn
  refine ⟨(paletteMap P p).comp g, ?_, fun x _ hx ↦ paletteMap_pos P p (g x) hx⟩
  intro x
  have he : g x = f (incl hAV x) := congrArg (fun e : C(A,globalSkeleton) ↦ e x) hg
  change paletteMap P p (g x) = f (incl hAV x)
  rw [he, paletteMap_fixes P p _ (hc (incl hAV x))]

theorem exists_tree_patchFill (P : Paint) {p : ℂ} {D : Set ℂ} {ε : ℝ}
    (ht : (survivingGraph P p).IsTree) (hD : IsCompact D) (hnear : D ⊆ ball p ε)
    (hceil : ∀ x ∈ D, P.labels x ⊆ P.labels p) (hcut : Disjoint (frontier D) (rootObstacle P p)) :
    ∃ P₀ : PatchFill P ε, P₀.body = D := by
  apply exists_patchFill_of_collar P hD hnear hceil hcut ∅
  · simp
  · intro X _ f hc ht' _
    exact nullhomotopic_of_survivingTree P p ht f hc ht'

theorem exists_nontree_patchFill (P : Paint) {p : ℂ} {O : Set ℂ} {ε : ℝ}
    (hNt : ¬ (survivingGraph P p).IsTree) (ho : IsOpen O) (hp : p ∈ O) (hnear : O ⊆ ball p ε)
    (hceil : ∀ x ∈ O, P.labels x ⊆ P.labels p) (htd : IsTotallyDisconnected (O ∩ rootObstacle P p)) :
    ∃ P₀ : PatchFill P ε, p ∈ interior P₀.body ∧ P₀.body ⊆ O := by
  obtain ⟨T⟩ := exists_triangleReduction P hNt
  obtain ⟨a,b,hab,hn⟩ := T.missing_connector
  obtain ⟨D,hD,hpD,hDO,hcut⟩ := exists_missing_pair_patch P ho hp htd
    ((Paint.mem_labels P ..).1 (T.root a)) ((Paint.mem_labels P ..).1 (T.root b)) hn
  let B : Set (Label × Label) := {(T.embed a,T.embed b)}
  obtain ⟨P₀,hP₀⟩ := exists_patchFill_of_collar P hD (hDO.trans hnear) (fun x hx ↦ hceil x (hDO hx))
    (hcut.mono_right subset_union_left) B (by
      rintro ij hij x hx hpF
      have h : ij = (T.embed a,T.embed b) := hij
      subst ij
      exact Set.disjoint_left.mp hcut hx (Or.inr hpF)) (by
        intro X _ f hc ht hB
        exact T.nullhomotopic_global_omits_edge f hc ht hab (fun x ↦ hB x _ _ rfl))
  exact ⟨P₀,hP₀.symm ▸ hpD,hP₀.symm ▸ hDO⟩

end
end HN.Winding
