import Submission.U.Base
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}

lemma Touch.inc (t : Touch l) : t.pt.2 = l.m*t.X+l.b := by
  have eq : ∀ᶠ i in z.U, (z.atI i).x (slot (t.e i) l.role) = (z.atI i).pt (t.e i) :=
    t.mem.mono fun _ hi => H.TwoAux.vertex_pt hi (L.diff l.role)
  have hp : Probe l (fun i => slot (t.e i) l.role) := by
    obtain ⟨B,hB⟩ := t.loc
    refine ⟨?_,B,?_⟩
    · filter_upwards [t.mem,t.along] with i he ha
      exact mem_row.mpr ⟨(z.atI i).page.marks.pair he (L.diff l.role),ha⟩
    · filter_upwards [eq,hB] with i hi hb
      rwa [hi]
  exact hp.inc (t.loc.tend.congr' (eq.mono fun _ hi => hi.symm))

lemma Touch.position (t : Touch l) (hp : Correct z p) :
    Tendsto (fun i => p i (t.e i)) z.U (𝓝 (l.point t.X)) := by
  have h : t.pt = l.point t.X := Prod.ext rfl t.inc
  rw [← h]
  exact hp _ t.mem _ t.loc.tend

private lemma nearest_edge (w : View a) (u : V) (x : ℝ) :
    ∃ e, ∀ r, (B.star w u x r).Nonempty → e ∈ B.star w u x r := by
  let S := w.E.filter fun e => v e u.1 = u
  by_cases hs : S.Nonempty
  · obtain ⟨e,he,hmin⟩ := S.exists_min_image (fun f => |(w.pt f).1 - x|) hs
    obtain ⟨he,hu⟩ := Finset.mem_filter.mp he
    refine ⟨e,fun r ⟨f,hf⟩ => ?_⟩
    obtain ⟨hf,hv,hx⟩ := mem_star.mp hf
    exact mem_star.mpr ⟨he,hu,(hmin f (Finset.mem_filter.mpr ⟨hf,hv⟩)).trans_lt hx⟩
  · refine ⟨w.e,fun r ⟨f,hf⟩ => ?_⟩
    obtain ⟨hf,hv,_⟩ := mem_star.mp hf
    exact (hs ⟨f,Finset.mem_filter.mpr ⟨hf,hv⟩⟩).elim

private lemma sample_loc {x : ℝ} {f : ℕ → Edge}
    (h : ∀ᶠ i in z.U, f i ∈ B.star (z.atI i) (l.seq i) x 1) :
    Bd z.time (fun i => (z.atI i).pt (f i)) := by
  obtain ⟨B,_,hb⟩ := l.b_abs
  refine ⟨giant a * max B (1 + |x|),?_⟩
  filter_upwards [z.good,h,hb] with i hw hi hb
  obtain ⟨he,ha,hx⟩ := mem_star.mp hi
  obtain ⟨j,hj⟩ := exists_ne (l.seq i).1
  rw [← H.TwoAux.vertex_pt he hj.symm]
  apply View.x_bnd hw ((z.atI i).page.marks.pair he hj.symm)
  · rw [ha]
    exact hb.trans (le_max_left _ _)
  · unfold View.X
    rw [H.TwoAux.vertex_pt he hj.symm]
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hx.le)).trans (le_max_right _ _)

theorem sample (ht : 0 < τ) (he : Equipped Y C) (x : ℝ) :
    ∃ e : ℕ → V → Edge, ∀ l : Line z, l.Active →
      ∃ t : Touch l, t.X = x ∧ t.e = fun i => e i (l.seq i) := by
  choose e hmin using fun i u => nearest_edge (z.atI i) u x
  refine ⟨e,fun l hl => ?_⟩
  let f := fun i => e i (l.seq i)
  have near (r : ℝ) (hr : 0 < r) : ∀ᶠ i in z.U, f i ∈ B.star (z.atI i) (l.seq i) x r := by
    obtain ⟨hθ,_⟩ := H.flat he z l hl
    filter_upwards [B.reach ht he hl x hr] with i hi
    have hk : 0 < (k i : ℝ) := by unfold k; positivity
    have hpos := lt_of_lt_of_le (by positivity : 0 < τ * l.θ 0 1 * r * (k i : ℝ)) hi
    apply hmin i (l.seq i) r
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hpos
    simp at hpos
  have h := near 1 one_pos
  have loc := sample_loc h
  have ha : ∀ᶠ i in z.U, v (f i) l.role = l.seq i := by
    filter_upwards [l.fixed,h] with i hr hi
    rw [← hr]
    exact (mem_star.mp hi).2.1
  refine ⟨⟨f,h.mono fun _ hi => (mem_star.mp hi).1,loc,ha⟩,?_,rfl⟩
  refine tendsto_nhds_unique loc.tend.fst_nhds (Metric.tendsto_nhds.mpr fun r hr => ?_)
  filter_upwards [near r hr] with i hi
  rw [Real.dist_eq]
  exact (mem_star.mp hi).2.2

end Erdos104.U
