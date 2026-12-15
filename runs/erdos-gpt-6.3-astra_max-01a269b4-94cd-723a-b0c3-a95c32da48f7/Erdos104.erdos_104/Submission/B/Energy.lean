import Submission.B.Rank

noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

theorem moments (hh : EquippedLab h C) (f : Vec ι → ℝ) (hc : Continuous f) :
    ∃ r, integral h z f r ∧ Tendsto (fun i => (∑ l ∈ center z i, f (rep h z i l)) / (k i:ℝ)) z.U (𝓝 r) := by
  classical
  let g : Cost := fun i l => if l ∈ center z i then f (rep h z i l) else 0
  obtain ⟨B, _, hB⟩ := h.bound
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Vec ι) B).exists_bound_of_continuousOn hc.continuousOn
  have hpos : 0 < max (a.K+1) D := lt_max_of_lt_left (by linarith [a.hk])
  have hg : Localized z g := by
    refine ⟨_, hpos, ?_⟩
    filter_upwards [Y.t.inherit.eventually hB, z.good] with i hi he l hl
    by_cases hm : l ∈ center z i
    · have hv : rep h z i l ∈ Metric.closedBall (0 : Vec ι) B := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hhmem := View.home_mem he hl
        exact hi _ hhmem
      simp only [g, if_pos hm]
      exact ⟨by rw [← Real.norm_eq_abs]; exact (hD _ hv).trans (le_max_right _ _),
        fun _ => (View.mem_zone.mp (centers z i hm)).2.trans (le_max_left _ _)⟩
    · simp [g, hm, hpos.le]
  refine ⟨massL z g, ⟨g, hg, fun l => ?_, rfl⟩, ?_⟩
  · by_cases hl : central l
    · simp only [if_pos hl]
      refine tendsto_nhds_unique (hg.val l) (((hc.tendsto _).comp (observe hh l.home_probe)).congr' ?_)
      filter_upwards [hl] with i hi
      exact (if_pos hi).symm
    · simp only [if_neg hl]
      refine tendsto_nhds_unique (hg.val l) (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ultrafilter.eventually_not.mpr hl] with i hi
      exact (if_neg hi).symm
  · refine hg.tend.congr' (Eventually.of_forall fun i => ?_)
    have hs : center z i ⊆ (z.atI i).L := Finset.filter_subset _ _
    rw [tot, ← Finset.sum_subset (f := g i) hs (fun l _ hl => if_neg hl)]
    exact congrArg (· / (k i : ℝ)) (Finset.sum_congr rfl fun l hl => if_pos hl)

lemma mass_pos (hh : EquippedLab h C) {p : ℝ} (hp : integral h z (fun _ => 1) p) : 0 < p := by
  classical
  refine Z.Sum.strict Z.Sum.zero hp (fun l => ?_) (ε := 1) one_pos ?_
  · by_cases hl : central l <;> simp [hl]
  · obtain ⟨x, hx⟩ := Lab.inhabited hh z 0
    apply (L.cover hh hx 0 one_pos).mono
    rintro l ⟨ha, _, hb, _⟩
    have hb' : l.b^2 < 1 := by simpa using hb
    have hl := central_of ha (hb'.trans_le (le_add_of_nonneg_right (sq_nonneg l.m)))
    simp [hl]

end Erdos104.B
