import Submission.L.Base

noncomputable section
namespace Erdos104.L
open Erdos104 D A M W T Z H P Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

theorem observe {p : ℕ → Pair} {l : Line z} (hh : EquippedLab h C) (hp : Probe l p) :
    Tendsto (fun i => h.vec (parent i) (p i)) z.U (𝓝 (h.val l)) := by
  exact tendsto_pi_nhds.mpr fun j => hp.near (h.ok j).bound (hh.paid j).calm

theorem normed {l : Line z} (hh : EquippedLab h C) (hl : l.Active) :
    h.val l h.o = 1 ∧ h.val l h.m = l.m := by
  have hv := tendsto_pi_nhds.mp (observe hh l.home_probe)
  have hn := (Y.t.inherit.eventually h.normed).and hl
  constructor
  · refine tendsto_nhds_unique_of_eventuallyEq (hv h.o) tendsto_const_nhds ?_
    exact hn.mono fun _ hi => (hi.1 _ hi.2).1
  · refine tendsto_nhds_unique_of_eventuallyEq (hv h.m) l.slope ?_
    exact hn.mono fun _ hi => (hi.1 _ hi.2).2

theorem read_ask {g : Pay} {j : R} {φ : Vec ι → ℝ} (hh : EquippedLab h C)
    (hc : Continuous φ) (hp : Predict Y.s C (h.ask j φ) g) (l : Line z) :
    Rate l (h.test j φ) (mean l g) := by
  refine H.link hp _ fun t ht => ?_
  have hpair (i : ℕ) : (l.pair t i).swap = t.pair l i := rfl
  have probe := Line.probe ht.symm
  by_cases hr : t.role = j
  · by_cases ha : t.Active
    · rw [Lab.test, if_pos ⟨ha, hr⟩]
      refine ((hc.tendsto _).comp (observe hh probe)).congr' ?_
      filter_upwards [t.fixed, probe.active.mpr ha] with i hf hi
      simp only [Lab.ask, hf, hr, if_true, hpair, Pulse.z, flag, if_pos hi, one_mul,
        Function.comp_apply]
    · rw [Lab.test, if_neg (fun h => ha h.1)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ultrafilter.eventually_not.mpr (probe.active.not.mpr ha)] with i hi
      simp [Lab.ask, hpair, Pulse.z, flag, hi]
  · rw [Lab.test, if_neg (fun h => hr h.2)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [t.fixed] with i hf
    simp only [Lab.ask, hf, if_neg hr]

theorem bin {x : Vec ι} {ε : ℝ} (he : 0 < ε) : ∃ b : Bin ι,
    0 < bump b x ∧ ∀ y, bump b y ≠ 0 → dist y x < ε := by
  obtain ⟨r, hr, hε⟩ := exists_rat_btwn (half_pos he)
  choose q hq hq' using fun j => exists_rat_btwn (lt_add_of_pos_right (x j) hr)
  let c : Vec ι := fun j => (q j : ℝ)
  have hx : dist x c < (r : ℝ) := by
    refine (dist_pi_lt_iff hr).mpr fun j => ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hq j))]
    linarith only [hq' j]
  refine ⟨(q,r), lt_max_of_lt_right (sub_pos.mpr hx), fun y hy => ?_⟩
  have hd : dist y c < (r : ℝ) := by
    by_contra! hn
    exact hy (max_eq_left (sub_nonpos.mpr hn))
  rw [dist_comm x c] at hx
  exact (dist_triangle y c x).trans_lt ((add_lt_add hd hx).trans (by linarith only [hε]))

theorem bump_cont (b : Bin ι) : Continuous (bump b) := by
  exact continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

end Erdos104.L
