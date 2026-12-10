import Submission.HN.ResearchDense4.NeighborhoodPartition
import Submission.HN.ResearchDense4.NeighborhoodBuffers

/-! A locally finite separated open refinement around a closed totally disconnected
stratum. Boundaries may avoid different compact tests at different anchors. -/

open Set
namespace HN4

theorem buffered_neighborhood {C M W : Set ℂ} (hC : IsCompact C) (hM : IsCompact M)
    (hTD : IsTotallyDisconnected M) (hCM : C⊆M) (hW : IsOpen W) (hCW : C⊆W) :
    ∃ G, IsOpen G ∧ C ⊆ G ∧ closure G ⊆ W ∧ Disjoint (frontier G) M := by
  classical
  let : CompactSpace M := isCompact_iff_compactSpace.1 hM
  let : TotallyDisconnectedSpace M := totallyDisconnectedSpace_subtype_iff.2 hTD
  obtain ⟨D,hD,hCD,hDW⟩ := exists_clopen_of_closed_subset_open
    (hC.isClosed.preimage (continuous_subtype_val (p := (·∈M))))
    (hW.preimage (continuous_subtype_val (p := (·∈M)))) (preimage_mono hCW)
  let A := Subtype.val '' D
  let B := (Subtype.val : M → ℂ) '' Dᶜ
  have hcA : IsCompact A := hD.isClosed.isCompact.image continuous_subtype_val
  have hclB : IsClosed B := (hD.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have hCA : C ⊆ A := fun x hx => ⟨⟨x, hCM hx⟩, hCD hx, rfl⟩
  have hAB : Disjoint A B := disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  have ha : A ⊆ W \ B := by
    intro z hz
    apply And.intro _ (Set.disjoint_left.1 hAB hz)
    obtain ⟨w, hw, rfl⟩ := hz
    exact hDW hw
  obtain ⟨G,hGo,hAG,hsub,_⟩ := exists_open_between_and_isCompact_closure hcA (hW.sdiff hclB) ha
  refine ⟨G,hGo,hCA.trans hAG,hsub.trans sdiff_subset,Set.disjoint_left.2 ?_⟩
  intro x hxG hxM
  by_cases hDmem : (⟨x,hxM⟩:M)∈D
  · exact (hGo.frontier_eq ▸ hxG).2 (hAG ⟨_,hDmem,rfl⟩)
  · exact (hsub (frontier_subset_closure hxG)).2 ⟨⟨x,hxM⟩,hDmem,rfl⟩

/-- A closed totally disconnected stratum is covered by locally finite,
pairwise closure-disjoint open neighborhoods, respecting each compact frontier test. -/
theorem disjoint_neighborhoods {K : Set ℂ} (hK : IsClosed K) (hTD : IsTotallyDisconnected K)
    (R : (x : K) → ℝ) (pos : ∀ x, 0 < R x) (M : (x : K) → Set ℂ)
    (hMcompact : ∀ x, IsCompact (M x)) (hMtd : ∀ x, IsTotallyDisconnected (M x))
    (hKM : ∀ x : K, K ∩ Metric.closedBall x.val (R x) ⊆ M x) :
    ∃ (ι : Type) (_ : Countable ι) (p : ι → K) (G : ι → Set ℂ),
      (∀ i, IsOpen (G i)) ∧ LocallyFinite (fun i => closure (G i)) ∧
      Pairwise (fun i j => Disjoint (closure (G i)) (closure (G j))) ∧
      (∀ i, closure (G i) ⊆ Metric.ball (p i).val (R (p i))) ∧ K ⊆ (⋃ i, G i) ∧
      (∀ i, Disjoint (frontier (G i)) (M (p i))) := by
  classical
  obtain ⟨ι,hcount,p,C,hc,hl,hd,hball,hcov⟩ := neighborhood_partition hK hTD R pos
  let V (i : ι) := Metric.ball (p i).val (R (p i))
  obtain ⟨W, hWo,hCW,hWV,hWl,hWd⟩ := neighborhood_buffers C V hc hl hd (fun _ => Metric.isOpen_ball) hball
  have hCM (i : ι) : C i ⊆ M (p i) := fun x hx =>
    hKM (p i) ⟨hcov ▸ mem_iUnion.2 ⟨i,hx⟩, Metric.ball_subset_closedBall (hball i hx)⟩
  choose G hGopen hCG hGW hGM using fun i =>
    buffered_neighborhood (hc i) (hMcompact _) (hMtd _) (hCM i) (hWo i) (hCW i)
  have hle (i) : closure (G i) ⊆ closure (W i) := (hGW i).trans subset_closure
  exact ⟨ι,hcount,p,G,hGopen,hWl.subset hle,fun i j e => (hWd e).mono (hle i) (hle j),
    fun i => (hGW i).trans (hWV i), hcov ▸ iUnion_mono hCG, hGM⟩

end HN4

