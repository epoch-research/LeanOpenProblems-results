import Submission.N.Fields

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : Crop z} {h : Lab Y ι} {D f : Pay}
variable {Q : Film z κ}

theorem waste_free (hh : EquippedLab h C) (ho : Shows Q w f) : Null w.pulse.s (waste h Q w hh f) := by
  unfold waste masked
  apply G.rare
  · refine ⟨1, one_pos, Eventually.of_forall fun i p _ => ?_⟩
    rw [abs_of_nonneg (le_min zero_le_one Metric.infDist_nonneg)]
    exact min_le_left _ _
  intro ε he hm
  let S := {q | ε ≤ |min 1 (Metric.infDist q (Track h Q))|}
  have hc : IsClosed S := isClosed_le continuous_const
    (continuous_const.min (Metric.continuous_infDist_pt (Track h Q))).abs
  suffices ht : (S ∩ Track h Q).Nonempty by
    obtain ⟨q,hq,hmem⟩ := ht
    change ε ≤ |min 1 (Metric.infDist q (Track h Q))| at hq
    rw [Metric.infDist_zero_of_mem hmem, min_eq_right zero_le_one, abs_zero] at hq
    exact he.not_ge hq
  apply track_hit hh hc
  refine (G.dense_pair hm).mono ?_
  rintro l ⟨ha,_,p,hp,hs⟩
  have hy : ∀ᶠ i in z.U, p i ∈ w.pulse.A i := hs.mono fun _ hi => (Finset.mem_filter.mp hi).1
  obtain ⟨q,hq⟩ : ∃ q : Pt, Tendsto (fun i => (z.atI i).x (p i)) z.U (𝓝 q) := ⟨_,hp.loc.tend⟩
  refine ⟨ha,q.1,le_of_tendsto hq.fst_nhds.abs ?_,?_⟩
  · filter_upwards [hy] with i hi
    have hx := (mem_core.mp (Finset.mem_inter.mp hi).2).2.1
    exact abs_le.mpr ⟨hx.1.le,hx.2⟩
  · have eq : l.point q.1 = q := Prod.ext rfl (hp.inc hq).symm
    rw [Film.out,eq]
    exact hc.mem_of_tendsto ((pass_val hh w hp hy).prodMk_nhds
      (hq.prodMk_nhds (ho.eval hp hy hq))) (hs.mono fun _ hi => (Finset.mem_filter.mp hi).2)

theorem home_track (hh : EquippedLab h C) (ho : Shows Q w f)
    (hp : Tiny w.pulse.s D (waste h Q w hh f))
    {F' : ℕ → System} (u : Lens w.pulse D F') {p : Pt} {ε : ℝ}
    (hc : ∀ l : Line u, |l.b| ≤ 1 → ∀ᶠ i in u.U, dist ((z.atI (parent i)).x (l.home i)) p ≤ ε)
    (l : Line u) (ha : l.Active) (hb : |l.b| ≤ 1) (h' : Lab w.pulse (Option ι))
    (ha' : EquippedLab h' D) (hn : h'.h none = f)
    (hr : ∀ j, h'.h (some j) = (h.pass hh w).h j) :
    ∃ q, dist q p ≤ ε ∧ Visit h Q (liftVec (h'.val l)) q (h'.val l none) := by
  clear ho -- The tiny waste assumption already controls distance to the track.
  have hbd : Bd u.time (fun i => (z.atI (parent i)).x (l.home i)) := by
    refine ⟨ε + dist p 0, (hc l hb).mono fun i hi => ?_⟩
    rw [← dist_zero_right]
    exact (dist_triangle _ p 0).trans (add_le_add hi le_rfl)
  obtain ⟨q,hq⟩ : ∃ q : Pt, Tendsto (fun i => (z.atI (parent i)).x (l.home i)) u.U (𝓝 q) :=
    ⟨_,hbd.tend⟩
  refine ⟨q,le_of_tendsto (hq.dist tendsto_const_nhds) (hc l hb),?_⟩
  have hobs := tendsto_pi_nhds.mp (observe ha' l.home_probe)
  have hv : Tendsto (fun i => (h.pass hh w).vec (parent i) (l.home i)) u.U
      (𝓝 (liftVec (h'.val l))) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    simpa only [Lab.vec,hr] using hobs (some j)
  have hf : Tendsto (fun i => f (parent i) (l.home i)) u.U (𝓝 (h'.val l none)) := by
    simpa only [Lab.vec,hn] using hobs none
  have hz := G.tiny_at (z := u) (p := l.home) hp
    (l.home_probe.mem.mono fun _ hi => (mem_row.mp hi).1) l.home_probe.loc
  let t := (liftVec (h'.val l),q,h'.val l none)
  have hmin : min 1 (Metric.infDist t (Track h Q)) = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.min
      (((Metric.continuous_infDist_pt (Track h Q)).tendsto t).comp
        (hv.prodMk_nhds (hq.prodMk_nhds hf)))) (hz.congr' ?_)
    filter_upwards [ha] with i hi
    simp only [waste,masked,Pulse.z,flag,if_pos hi,one_mul,Function.comp_apply,shoot]
  have hne : (Track h Q).Nonempty := by
    obtain ⟨x,hx⟩ := Lab.inhabited hh z 0
    obtain ⟨y,hy⟩ := spot_cover hh Q hx (q.2-x h.m*q.1)
    exact ⟨(x,q,Q.ev y q),y,hy,rfl⟩
  apply ((track_closed hh Q).mem_iff_infDist_zero (x := t) hne).mpr
  rcases min_choice 1 (Metric.infDist t (Track h Q)) with h1 | h2
  · exact (one_ne_zero (h1.symm.trans hmin)).elim
  · exact h2.symm.trans hmin

end Erdos104.N
