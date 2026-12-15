import Submission.U.Motion
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

lemma typical (hh : EquippedLab h C) (Q : N.Film z Node) {α : ℝ} (ha : 0 < α) :
    ∃ E, smallRows z E α ∧ ∀ l : Line z, central l → (∀ᶠ i in z.U, l.seq i ∉ E i) →
      N.Spot h Q (N.data h Q l) := by
  obtain ⟨f,hf⟩ := N.data_seen hh Q
  let S := {u | N.Spot h Q u}
  have hd (l : Line z) : Tendsto (fun i => Metric.infDist (f i (l.seq i)) S) z.U
      (𝓝 (Metric.infDist (N.data h Q l) S)) :=
    ((Metric.continuous_infDist_pt S).tendsto _).comp (hf l)
  let bad (i n : ℕ) := (center z i).filter fun v => N.small n ≤ Metric.infDist (f i v) S
  let good (i n : ℕ) := ((bad i n).card : ℝ) ≤ α * (k i : ℝ)
  -- A thick family staying a fixed distance away would accumulate at a spot.
  have few (n : ℕ) : ∀ᶠ i in z.U, good i n := by
    by_contra hn
    have ht : Thick fun l : Line z => central l ∧ N.small n ≤ Metric.infDist (N.data h Q l) S := by
      refine ⟨fun i => bad i n, ⟨⟨α,ha,?_⟩,a.K+1,?_⟩,?_⟩
      · exact (Ultrafilter.eventually_not.mpr hn).mono fun _ hi => (lt_of_not_ge hi).le
      · exact Eventually.of_forall fun i => (Finset.filter_subset _ _).trans (centers z i)
      · intro l hl
        have hm := hl.mono fun _ hi => Finset.mem_filter.mp hi
        exact ⟨hm.mono fun _ hi => hi.1, ge_of_tendsto (hd l) (hm.mono fun _ hi => hi.2)⟩
    obtain ⟨A,_,hA⟩ := h.region (z := z) hh
    obtain ⟨B,_,hB⟩ := Q.bd
    have hk := (isCompact_closedBall (0 : Vec ι) A).prod
      ((isCompact_Icc (a := -(a.K+1)) (b := a.K+1)).prod (isCompact_closedBall (0 : Code) B))
    obtain ⟨u,_,hu⟩ := H.locate (N.data_seen hh Q) ht hk (fun l hl =>
      ⟨Metric.mem_closedBall.mpr (by simpa using hA l), abs_le.mp (bd_disk hl.1.disk l.mag),
       Metric.mem_closedBall.mpr (by simpa using hB l)⟩)
    have hs : u ∈ S := fun ε he => (hu ε he).mono fun _ hl => ⟨hl.1.1.active,hl.2⟩
    obtain ⟨l,⟨_,hl⟩,hlt⟩ := (hu _ (N.small_pos n)).witness
    exact hlt.not_ge (hl.trans (Metric.infDist_le_dist_of_mem hs))
  -- Take the tightest affordable threshold among the first i + 1 choices.
  let m (i : ℕ) := Nat.findGreatest (good i) i
  have grow (n : ℕ) : ∀ᶠ i in z.U, n ≤ m i ∧ good i (m i) := by
    filter_upwards [few n, (eventually_ge_atTop n).filter_mono z.time.top] with i hi hni
    exact ⟨Nat.le_findGreatest hni hi, Nat.findGreatest_spec hni hi⟩
  have hm : Tendsto m z.U atTop := tendsto_atTop.mpr fun n => (grow n).mono fun _ hi => hi.1
  have hlim : Tendsto (fun i => N.small (m i)) z.U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => bad i (m i), (grow 0).mono fun _ hi => hi.2, ?_⟩
  intro l hc he
  have hne : S.Nonempty := by
    obtain ⟨x,hx⟩ := Lab.inhabited hh z 0
    obtain ⟨y,hy⟩ := N.spot_cover hh Q hx 0
    exact ⟨(x,0,y),hy⟩
  apply ((N.spot_closed hh Q).mem_iff_infDist_zero (x := N.data h Q l) hne).mpr
  refine le_antisymm (le_of_tendsto_of_tendsto (hd l) hlim ?_) Metric.infDist_nonneg
  filter_upwards [hc,he] with i hi hv
  exact le_of_not_ge fun h => hv (Finset.mem_filter.mpr ⟨hi,h⟩)

end Erdos104.U
