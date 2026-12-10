import Submission.Geometry.NormalizeMax

/-! # Distance-score pins

Positive near-maximizers (within a factor of two) are open and cover the
whole union of the original opens, with no tie-breaking needed. At a triple
of new *closure* pins, all old scores are zero provided the old cover is small.
-/

namespace Erdos508.Geometry
open Set Filter Topology

/-- Depth inside an open name. -/
noncomputable def Cover.clearance (M : Cover) (i : Fin 5) (x : ℂ) : ℝ :=
  Metric.infDist x (M.U i)ᶜ

theorem Cover.continuous_clearance (M : Cover) (i : Fin 5) : Continuous (M.clearance i) :=
  Metric.continuous_infDist_pt _

theorem Cover.clearance_pos_iff (M : Cover) {i : Fin 5} {x : ℂ} :
    0 < M.clearance i x ↔ x ∈ M.U i := by
  have hne : (M.U i)ᶜ.Nonempty := by
    by_cases h : 0 ∈ M.U i
    · exact ⟨1, fun h' => M.indep i _ h _ h' (by simp [dist_eq_norm])⟩
    · exact ⟨0, h⟩
  simpa [clearance] using ((M.opened i).isClosed_compl.notMem_iff_infDist_pos (x := x) hne).symm

/-- Testing against the name itself also requires positive clearance. -/
def Cover.scoreOpen (M : Cover) (i : Fin 5) : Set ℂ :=
  {x | ∀ j, M.clearance j x < 2 * M.clearance i x}

theorem Cover.isOpen_scoreOpen (M : Cover) (i : Fin 5) : IsOpen (M.scoreOpen i) := by
  rw [scoreOpen, ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (M.continuous_clearance j) (continuous_const.mul (M.continuous_clearance i))

theorem Cover.scoreOpen_subset (M : Cover) (i : Fin 5) : M.scoreOpen i ⊆ M.U i := by
  intro x hx
  apply M.clearance_pos_iff.mp
  linarith [hx i]

theorem Cover.iUnion_scoreOpen (M : Cover) : (⋃ i, M.scoreOpen i) = ⋃ i, M.U i := by
  apply Subset.antisymm (iUnion_mono M.scoreOpen_subset)
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  obtain ⟨i, _, hbest⟩ := Finset.univ.exists_max_image (M.clearance · x) Finset.univ_nonempty
  have hpos := (M.clearance_pos_iff.mpr hk).trans_le (hbest k (Finset.mem_univ _))
  exact mem_iUnion.mpr ⟨i, fun j => (hbest j (Finset.mem_univ _)).trans_lt (by linarith)⟩

/-- Overlaps are harmless: use all the positive factor-two winners. -/
noncomputable def Cover.scoreCover (M : Cover) : Cover where
  U := M.scoreOpen
  opened := M.isOpen_scoreOpen
  indep := fun i x hx y hy => M.indep i x (M.scoreOpen_subset i hx) y (M.scoreOpen_subset i hy)
  covers := by
    intro x
    rw [← mem_iUnion, ← closure_iUnion_of_finite, M.iUnion_scoreOpen, closure_iUnion_of_finite,
      mem_iUnion]
    exact M.covers x

theorem Cover.scoreCover_F_subset (M : Cover) (i : Fin 5) : M.scoreCover.F i ⊆ M.F i :=
  closure_mono (M.scoreOpen_subset i)

/-- The weak score comparison persists on the closed pin. -/
theorem Cover.clearance_le_of_scoreClosure (M : Cover) {i : Fin 5} {x : ℂ}
    (hx : x ∈ M.scoreCover.F i) (j : Fin 5) : M.clearance j x ≤ 2 * M.clearance i x :=
  (isClosed_le (M.continuous_clearance j) (continuous_const.mul (M.continuous_clearance i)))
    |>.closure_subset_iff.mpr (fun _ hy => (hy j).le) hx

/-- Overlapping opens persist to a regular pose of a circle through the point. -/
theorem Cover.Small.card_le_two_of_mem_opens {M : Cover} (hs : M.Small) {x : ℂ} {T : Mask}
    (hx : ∀ i ∈ T, x ∈ M.U i) : T.card ≤ 2 := by
  let z := x-1
  have hn (i : Fin 5) : ∀ᶠ t : Circle in 𝓝 1, i ∈ T → z+(t:ℂ)*1 ∈ M.U i := by
    by_cases hi : i ∈ T
    · have hlim : Tendsto (fun t : Circle => z+(t:ℂ)*1) (𝓝 1) (𝓝 x) := by
        simpa [z] using
          ((show Continuous (fun t : Circle => z+(t:ℂ)*1) by fun_prop).continuousAt (x := 1)).tendsto
      exact (hlim.eventually ((M.opened i).mem_nhds (hx i hi))).mono fun _ ht _ => ht
    · exact .of_forall fun _ h => (hi h).elim
  obtain ⟨t, ht, hopen⟩ := ((frequently_of_residual 1 (M.eventually_regular z 1)).and_eventually
    (Filter.eventually_all.mpr hn)).exists
  apply le_trans (Finset.card_le_card (t := M.L (z+(t:ℂ)*1)) _) (hs _ _ (by simp) ht)
  exact fun i hi => M.mem_L.mpr (subset_closure (hopen i hi))

/-- A triple of scored closure pins lies outside *every* unscored open. -/
theorem Cover.notMem_of_scoreTriple (M : Cover) (hs : M.Small) {x : ℂ}
    (hx : 3 ≤ (M.scoreCover.L x).card) (j : Fin 5) : x ∉ M.U j := by
  intro hj
  have hpos := M.clearance_pos_iff.mpr hj
  have hi (i : Fin 5) (h : i ∈ M.scoreCover.L x) : x ∈ M.U i := by
    apply M.clearance_pos_iff.mp
    linarith [M.clearance_le_of_scoreClosure (M.scoreCover.mem_L.mp h) j]
  have := hs.card_le_two_of_mem_opens hi
  omega

/-- The unit rim of a scored triple sees every maximal closure. -/
theorem Cover.MaximalOpens.scoreTriple_rim {M : Cover} (hm : M.MaximalOpens) (hs : M.Small)
    {x : ℂ} (hx : 3 ≤ (M.scoreCover.L x).card) (i : Fin 5) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ x+v ∈ M.F i :=
  hm.rim_neighbor (M.notMem_of_scoreTriple hs hx i)

end Erdos508.Geometry
