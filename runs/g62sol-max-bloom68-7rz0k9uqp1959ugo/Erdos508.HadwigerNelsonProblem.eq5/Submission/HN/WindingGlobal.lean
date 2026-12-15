import Submission.HN.WindingPatch
import Submission.HN.PlanarSupportCover

/-!
# A global near-support graph map from compact patches

There are only finitely many nontree roots in a compact set. Fill a disjoint
patch around each first, using its missing pair connector. The remaining
compact triple group has a finite disjoint clopen refinement subordinate to
tree windows. This proves the global obstruction directly, without having
to pass from clopen charges back to arbitrary meridian curves.
-/

open Set Metric Topology TopologicalSpace Function HN.PairCut HN.Rim

namespace HN.Winding

noncomputable section

/-- Disjoint buffered neighborhoods of a finite family of disjoint compact sets,
subordinate to specified open neighborhoods. -/
theorem exists_disjoint_open_buffers {ι : Type*} [Finite ι] {K U : ι → Set ℂ}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Disjoint on K))
    (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, K i ⊆ U i) :
    ∃ V : ι → Set ℂ, (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ V i ⊆ U i) ∧ Pairwise (Disjoint on V) := by
  classical
  let d (i : ι) (x : ℂ) : ℝ := if (K i).Nonempty then infDist x (K i) else 1
  have hc (i : ι) : Continuous (d i) := by
    change Continuous (fun x ↦ if (K i).Nonempty then infDist x (K i) else 1)
    by_cases h : (K i).Nonempty
    · simp only [if_pos h]; exact continuous_infDist_pt _
    · simp only [if_neg h]; exact continuous_const
  have hzero (i : ι) {x : ℂ} (hx : x ∈ K i) : d i x = 0 := by
    simp [d, if_pos (show (K i).Nonempty from ⟨x,hx⟩), infDist_zero_of_mem hx]
  have hp (i : ι) {x : ℂ} (hx : x ∉ K i) : 0 < d i x := by
    change 0 < (if (K i).Nonempty then infDist x (K i) else 1)
    split_ifs with h
    · exact ((hK i).isClosed.notMem_iff_infDist_pos h).1 hx
    · exact zero_lt_one
  let V (i : ι) : Set ℂ := U i ∩ ⋂ j : {j : ι // j ≠ i}, {x | d i x < d j.val x}
  refine ⟨V,fun i ↦ ⟨(hU i).inter (isOpen_iInter_of_finite (fun j ↦ isOpen_lt (hc i) (hc j.val))),
    fun x hx ↦ ⟨hKU i hx,mem_iInter.2 (fun j ↦ ?_)⟩,inter_subset_left⟩,?_⟩
  · change d i x < d j.val x
    rw [hzero i hx]
    exact hp j.val (fun h ↦ Set.disjoint_left.mp (hd j.2.symm) hx h)
  · intro i j hij
    apply Set.disjoint_left.2
    intro x hi hj
    have h₁ : d i x < d j x := mem_iInter.1 hi.2 ⟨j,hij.symm⟩
    have h₂ : d j x < d i x := mem_iInter.1 hj.2 ⟨i,hij⟩
    exact (lt_asymm h₁ h₂)

/-- The compact zero-dimensional part of a window can be placed in pairwise
disjoint open buffers within a given open cover. -/
theorem exists_disjoint_clopen_buffers {ι : Type*} {K : Set ℂ} (hK : IsCompact K)
    (htd : IsTotallyDisconnected K) (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hcov : K ⊆ ⋃ i, U i) :
    ∃ (n : ℕ) (C V : Fin n → Set ℂ) (r : Fin n → ι),
      (∀ j, IsCompact (C j) ∧ IsOpen (V j) ∧ C j ⊆ V j ∧ V j ⊆ U (r j)) ∧
      K ⊆ ⋃ j, C j ∧ Pairwise (Disjoint on V) := by
  classical
  let : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 htd
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let U' : ι → Opens K := fun i ↦ ⟨Subtype.val ⁻¹' U i, (hU i).preimage continuous_subtype_val⟩
  have hc' : IsOpenCover U' := IsOpenCover.of_sets (fun i ↦ (U' i).isOpen)
    (eq_univ_of_forall fun x : K ↦ by
      obtain ⟨i,hi⟩ := mem_iUnion.1 (hcov x.2)
      exact mem_iUnion.2 ⟨i,hi⟩)
  obtain ⟨n,W,hW,hWu,hWd⟩ := hc'.exists_finite_nonempty_disjoint_clopen_cover
  choose r hr using fun j ↦ (hW j).2
  let C : Fin n → Set ℂ := fun j ↦ Subtype.val '' (W j : Set K)
  have hC (j : Fin n) : IsCompact (C j) := (W j).isClosed.isCompact.image continuous_subtype_val
  have hCd : Pairwise (Disjoint on C) := fun i j hij ↦
    disjoint_image_of_injective Subtype.val_injective (by exact_mod_cast hWd hij)
  obtain ⟨V,hV,hVd⟩ := exists_disjoint_open_buffers hC hCd (fun j ↦ hU (r j))
    (fun j ↦ by rintro _ ⟨x,hx,rfl⟩; exact hr j hx)
  refine ⟨n,C,V,r,fun j ↦ ⟨hC j,hV j⟩,?_ ,hVd⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.1 (hWu (mem_univ (⟨x,hx⟩ : K)))
  exact mem_iUnion.2 ⟨j,⟨⟨x,hx⟩,hj,rfl⟩⟩

/-- Disjoint patches around the locally finite nontree roots in the compact set. -/
private theorem exists_nontree_disjoint_patches (P : Paint) {Q : Set ℂ} (hQ : IsCompact Q) {ε : ℝ}
    (hε : 0 < ε) :
    let N := {p | p ∈ Q ∧ ¬ (survivingGraph P p).IsTree}
    ∃ D : N → PatchFill P ε, (∀ p : N, p.val ∈ interior (D p).body) ∧
      Pairwise (Disjoint on fun p ↦ (D p).body) := by
  classical
  intro N
  let : Finite N := finite_nontree_survivingGraph_inter P hQ
  choose r hr hle hceil htd using fun p : N ↦ exists_root_window P p.val ε hε
  let K (p : N) : Set ℂ := {p.val}
  let U (p : N) : Set ℂ := ball p.val (r p)
  have hd : Pairwise (Disjoint on K) := fun p q hpq ↦ disjoint_singleton.2 (Subtype.val_injective.ne hpq)
  obtain ⟨V,hV,hVd⟩ := exists_disjoint_open_buffers (fun _ ↦ isCompact_singleton) hd
    (fun p ↦ isOpen_ball (x := p.val) (ε := r p)) (fun p ↦ singleton_subset_iff.2 (mem_ball_self (hr p)))
  choose D hD₁ hD₂ using fun p : N ↦ exists_nontree_patchFill P p.2.2 (hV p).1
    ((hV p).2.1 (mem_singleton p.val)) ((hV p).2.2.trans (ball_subset_ball (hle p)))
    (fun x hx ↦ hceil p x ((hV p).2.2 hx)) (td_mono (htd p) (inter_subset_inter_left _ (hV p).2.2))
  exact ⟨D,hD₁,fun p q hpq ↦ (hVd hpq).mono (hD₂ p) (hD₂ q)⟩

/-- Compactness reduces the global task to finitely many pairwise disjoint
fillable patches. Their interiors cover the triple locus in the region of interest. -/
theorem exists_patch_cover (P : Paint) {Q : Set ℂ} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ ι : Type, Finite ι ∧ ∃ D : ι → PatchFill P ε,
      (Q ∩ tripleSet P) ⊆ ⋃ i, interior (D i).body ∧ Pairwise (Disjoint on fun i ↦ (D i).body) := by
  classical
  let N := {p | p ∈ Q ∧ ¬ (survivingGraph P p).IsTree}
  let : Finite N := finite_nontree_survivingGraph_inter P hQ
  obtain ⟨D,hD,hd⟩ := exists_nontree_disjoint_patches P hQ hε
  let E : Set ℂ := ⋃ p, (D p).body
  let U₀ : Set ℂ := ⋃ p, interior (D p).body
  let K := (Q ∩ tripleSet P) \ U₀
  have hE : IsClosed E := isClosed_iUnion_of_finite (fun p ↦ (D p).compact_body.isClosed)
  have hK : IsCompact K := (hQ.inter_right (isClosed_tripleSet P)).diff (isOpen_iUnion (fun _ ↦ isOpen_interior))
  have hKE : K ⊆ Eᶜ := by
    intro x hx hxe
    obtain ⟨p,hxp⟩ := mem_iUnion.1 hxe
    exact (D p).frontier_off_triple ⟨subset_closure hxp,fun h ↦ hx.2 (mem_iUnion.2 ⟨p,h⟩)⟩ hx.1.2
  have htree (p : K) : (survivingGraph P p.val).IsTree := by
    by_contra hn
    let q : N := ⟨p.val,p.2.1.1,hn⟩
    exact p.2.2 (mem_iUnion.2 ⟨q,hD q⟩)
  choose r hr hle hceil htd using fun p : K ↦ exists_root_window P p.val ε hε
  let V (p : K) : Set ℂ := ball p.val (r p) \ E
  have hV (p : K) : IsOpen (V p) := isOpen_ball.sdiff hE
  have hcov : K ⊆ ⋃ p, V p := fun x hx ↦ mem_iUnion.2 ⟨⟨x,hx⟩,mem_ball_self (hr _),hKE hx⟩
  obtain ⟨n,C,O,p,hO,hC,hOd⟩ := exists_disjoint_clopen_buffers hK
    (td_mono (isTotallyDisconnected_tripleSet P) (sdiff_subset.trans inter_subset_right)) V hV hcov
  have hd' (j : Fin n) : IsTotallyDisconnected (O j ∩ rootObstacle P (p j).val) :=
    td_mono (htd (p j)) (inter_subset_inter_left _ ((hO j).2.2.2.trans sdiff_subset))
  choose L hL hCL hLO hLF using fun j ↦ exists_patch_avoiding_totallyDisconnected (hO j).1 (hO j).2.1
    (hO j).2.2.1 (isClosed_rootObstacle P (p j).val) (hd' j)
  have hlv (j : Fin n) : L j ⊆ V (p j) := (hLO j).trans (hO j).2.2.2
  choose D' hD' using fun j ↦ exists_tree_patchFill P (htree (p j)) (hL j)
    ((hlv j).trans (sdiff_subset.trans (ball_subset_ball (hle (p j)))))
    (fun x hx ↦ hceil (p j) x (hlv j hx).1) (hLF j)
  let F : N ⊕ Fin n → PatchFill P ε := Sum.elim D D'
  refine ⟨N ⊕ Fin n,inferInstance,F,?_,?_⟩
  · intro x hx
    by_cases h : x ∈ U₀
    · obtain ⟨p,hp⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨Sum.inl p,hp⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.1 (hC ⟨hx,h⟩)
      exact mem_iUnion.2 ⟨Sum.inr j,(hD' j).symm ▸ hCL j hj⟩
  · rintro (a | a) (b | b) hab
    · exact hd (fun he ↦ hab (congrArg Sum.inl he))
    · apply Set.disjoint_left.2
      intro x hx hy
      have hy' : x ∈ L b := hD' b ▸ hy
      exact (hlv b hy').2 (mem_iUnion.2 ⟨a,hx⟩)
    · apply Set.disjoint_left.2
      intro x hx hy
      have hx' : x ∈ L a := hD' a ▸ hx
      exact (hlv a hx').2 (mem_iUnion.2 ⟨b,hy⟩)
    · have ha : (D' a).body ⊆ O a := (hD' a).symm ▸ hLO a
      have hb : (D' b).body ⊆ O b := (hD' b).symm ▸ hLO b
      exact (hOd (fun he ↦ hab (congrArg Sum.inr he))).mono ha hb

set_option maxHeartbeats 1000000 in
/-- Fill all the patches, agreeing with the unmodified support map outside their
interiors. A finite closed cover, rather than polygon topology, gives continuity. -/
theorem exists_near_support_map (P : Paint) {Q : Set ℂ} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(Q,globalSkeleton), ∀ x i, 0 < (f x).val i → x.val ∈ thickening ε (P.F i) := by
  classical
  obtain ⟨ι,hι,D,hcov,hd⟩ := exists_patch_cover P hQ hε
  choose δ hδ hfill using fun i ↦ (D i).exists_fill
  let d : Option ι → ℂ → ℝ := fun i _ ↦ i.elim ε δ
  obtain ⟨η,hη,hη₁,hηd⟩ := exists_small_threshold (K := {(0 : ℂ)}) isCompact_singleton d
    (fun _ ↦ continuous_const) (fun i _ _ ↦ by cases i with | none => exact hε | some i => exact hδ i)
  have hηε : η ≤ ε := hηd none 0 (mem_singleton _)
  choose g hg hgal using fun i ↦ hfill i η hη (hηd (some i) 0 (mem_singleton _))
  let S := (tripleSet P)ᶜ
  let U : Set ℂ := ⋃ i, interior (D i).body
  let A : Set Q := Subtype.val ⁻¹' Uᶜ
  have hA : IsClosed A := (isOpen_iUnion (fun _ ↦ isOpen_interior)).isClosed_compl.preimage continuous_subtype_val
  have hAT (x : A) : x.val.val ∈ S := fun h ↦ x.2 (hcov ⟨x.val.2,h⟩)
  let emb : C(A,S) := ⟨fun x ↦ ⟨x.val.val,hAT x⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let f₀ := supportMap P η hη
  have hout (x : Q) (hx : ¬ ∃ i, x.val ∈ (D i).body) : x ∈ A := by
    intro he
    obtain ⟨i,hi⟩ := mem_iUnion.1 he
    exact hx ⟨i,interior_subset hi⟩
  let f (x : Q) : globalSkeleton := if hx : ∃ i, x.val ∈ (D i).body then g hx.choose x.val
    else f₀ (emb ⟨x,hout x hx⟩)
  have hin (x : Q) (i : ι) (hx : x.val ∈ (D i).body) : f x = g i x.val := by
    have he : ∃ j, x.val ∈ (D j).body := ⟨i,hx⟩
    dsimp only [f]
    rw [dif_pos he]
    by_contra hn
    have hi : he.choose ≠ i := fun h ↦ hn (h ▸ rfl)
    exact Set.disjoint_left.mp (hd hi) he.choose_spec hx
  have hfa (x : A) : f x.val = f₀ (emb x) := by
    by_cases hx : ∃ i, x.val.val ∈ (D i).body
    · obtain ⟨i,hi⟩ := hx
      have hfr : x.val.val ∈ frontier (D i).body :=
        ⟨subset_closure hi,fun ht ↦ x.2 (mem_iUnion.2 ⟨i,ht⟩)⟩
      exact (hin x.val i hi).trans (hg i ⟨x.val.val,hfr⟩)
    · exact dif_neg hx
  have hcontA : ContinuousOn f A := continuousOn_iff_continuous_domRestrict.2
    ((f₀.comp emb).continuous.congr (fun x ↦ (hfa x).symm))
  let B (i : ι) : Set Q := Subtype.val ⁻¹' (D i).body
  have hB (i : ι) : IsClosed (B i) := (D i).compact_body.isClosed.preimage continuous_subtype_val
  have hcB (i : ι) : ContinuousOn f (B i) :=
    (g i).continuous.comp continuous_subtype_val |>.continuousOn.congr (fun x hx ↦ hin x i hx)
  have hcontB : ContinuousOn f (⋃ i, B i) :=
    (locallyFinite_of_finite B).continuousOn_iUnion hB hcB
  have hAB : A ∪ (⋃ i, B i) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ U
    · obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      have hi' : x.val ∈ (D i).body := interior_subset hi
      exact Or.inr (mem_iUnion.2 ⟨i,show x ∈ B i from hi'⟩)
    · exact Or.inl hx
  have hcont : Continuous f := continuousOn_univ.1 (hAB ▸ hcontA.union_of_isClosed hcontB hA
    (isClosed_iUnion_of_finite hB))
  refine ⟨⟨f,hcont⟩,?_⟩
  intro x i hi
  by_cases hx : ∃ j, x.val ∈ (D j).body
  · obtain ⟨j,hj⟩ := hx
    have hfi : 0 < (g j x.val).val i := (hin x j hj) ▸ hi
    exact mem_thickening_iff.2 ⟨(D j).root, (Paint.mem_labels P ..).1 (hgal j x.val i hfi),
      (D j).near_root hj⟩
  · have hfi : 0 < (f₀ (emb ⟨x,hout x hx⟩)).val i := (hfa ⟨x,hout x hx⟩) ▸ hi
    have hnear : x.val ∈ thickening η (P.F i) :=
      supportMap_near (P := P) (x := emb ⟨x,hout x hx⟩) (i := i) hη hη₁ hfi
    exact thickening_mono hηε _ hnear

/-- Checked global contradiction for the five-label dense-open paint. The theorem
is about `Paint`; it does not assert an ordinary-coloring reduction. -/
theorem no_dense_open_paint (P : Paint) : False := by
  have hside : 1 < ‖(2 : ℂ)‖ := by norm_num
  obtain ⟨ε,hε,he⟩ := P.exists_thickening_tolerance_triple_positive (o := 0) hside
  obtain ⟨f,hf⟩ := exists_near_support_map P (HN.Planar.isCompact_complexSquare 0 2) hε
  let g : HN.Planar.complexSquare 0 2 → Label → ℝ := fun x ↦ (f x).val
  obtain ⟨x,i,j,k,hij,hik,hjk,hi,hj,hk⟩ := he g (continuous_subtype_val.comp f.continuous)
    (fun x ↦ by
      obtain ⟨i,hi⟩ := positiveSupport_nonempty (f x).2.1
      exact ⟨i, (mem_positiveSupport _ _).1 hi⟩) hf
  have hsub : ({i,j,k} : Finset Label) ⊆ positiveSupport (g x) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_positiveSupport]
    exact ⟨hi,hj,hk⟩
  have hc := (Finset.card_le_card hsub).trans ((mem_skeleton_iff (⊤ : SimpleGraph Label) _).1 (f x).2).2.1
  simp [hij,hik,hjk] at hc

end
end HN.Winding
