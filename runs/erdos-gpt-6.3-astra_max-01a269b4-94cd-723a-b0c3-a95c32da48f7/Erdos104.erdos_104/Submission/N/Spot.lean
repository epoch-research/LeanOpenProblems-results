import Submission.N.Base

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {h : Lab Y ι}

theorem data_seen (hh : EquippedLab h C) (Q : Film z κ) : Observed (data h Q) := by
  obtain ⟨f,hf⟩ := Lab.sees hh z
  obtain ⟨g,hg⟩ := Q.seen
  exact ⟨fun i v => (f i v, (z.atI i).b v, g i v), fun l =>
    (hf l).prodMk_nhds (l.intercept.prodMk_nhds (hg l))⟩

theorem spot_closed (hh : EquippedLab h C) (Q : Film z κ) : IsClosed {x | Spot h Q x} := by
  clear hh -- Closedness only uses the defining neighborhoods.
  apply isClosed_of_closure_subset
  intro x hx δ hd
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (δ/2) (half_pos hd)
  apply (hy _ (half_pos hd)).mono
  rintro l ⟨ha,hl⟩
  exact ⟨ha, by linarith only [hl, hxy, dist_triangle_right (data h Q l) x y]⟩

theorem spot_bound (hh : EquippedLab h C) (Q : Film z κ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : Sample ι κ, Spot h Q u → ‖u.2.2‖ ≤ M ∧
    (∃ r, h.Supp z r u.1) := by
  obtain ⟨M,hM,hb⟩ := Q.bd
  refine ⟨M,hM,fun u hu => ⟨?_,?_⟩⟩
  · have hc : IsClosed {v : Sample ι κ | ‖v.2.2‖ ≤ M} :=
      isClosed_le continuous_snd.snd.norm continuous_const
    apply hc.closure_subset (a := u)
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨l,_,hl⟩ := (hu ε he).witness
    exact ⟨data h Q l,hb l,by rwa [dist_comm]⟩
  · have hc := isClosed_iUnion_of_finite fun r => (L.compact hh z r).isClosed
    suffices u.1 ∈ ⋃ r, {x | h.Supp z r x} from Set.mem_iUnion.mp this
    apply hc.closure_subset
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨r,x,hx,hd⟩ := G.supported hh (S := Metric.closedBall u.1 (ε/2))
      Metric.isClosed_closedBall ((hu _ (half_pos he)).mono fun l hl =>
        ⟨hl.1, Metric.mem_closedBall.mpr (by
          have ht := hl.2
          rw [Prod.dist_eq] at ht
          exact (le_max_left _ _).trans ht.le)⟩)
    exact ⟨x,Set.mem_iUnion.mpr ⟨r,hx⟩,by rw [dist_comm]; exact
      (Metric.mem_closedBall.mp hd).trans_lt (half_lt_self he)⟩

private lemma isClosed_projection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (P : X → Y → Prop) {K : Set Y} (hk : IsCompact K)
    (hb : ∀ x y, P x y → y ∈ K) (hc : IsClosed {p : X × Y | P p.1 p.2}) :
    IsClosed {x | ∃ y, P x y} := by
  let := isCompact_iff_compactSpace.mp hk
  let S := {p : X × K | P p.1 p.2.val}
  have hs : IsClosed S := hc.preimage (continuous_fst.prodMk continuous_snd.subtype_val)
  have he : {x | ∃ y, P x y} = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨(x,⟨y,hb x y hy⟩),hy,rfl⟩
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      exact ⟨y.val,hy⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

-- A thick family has bounded intercepts after restriction to its witnessing population.
private lemma spot_hit (hh : EquippedLab h C) (Q : Film z κ) {S : Set (Sample ι κ)}
    (hc : IsClosed S) (hp : Thick fun l => l.Active ∧ data h Q l ∈ S) :
    ∃ u ∈ S, Spot h Q u := by
  obtain ⟨s,⟨hm,H,hH⟩,hp⟩ := hp
  have ht : Thick fun l : Line z => l.Active ∧ |l.b| ≤ H ∧ data h Q l ∈ S := by
    refine ⟨s,⟨hm,H,hH⟩,fun l hl => ⟨(hp l hl).1, le_of_tendsto l.intercept.abs ?_, (hp l hl).2⟩⟩
    filter_upwards [hH,hl] with i hi hj using (View.mem_zone.mp (hi hj)).2
  obtain ⟨A,_,ha⟩ := h.region (z := z) hh
  obtain ⟨B,_,hb⟩ := Q.bd
  have hk := (isCompact_closedBall (0 : Vec ι) A).prod
    ((isCompact_Icc (a := -H) (b := H)).prod (isCompact_closedBall (0 : Vec κ) B))
  obtain ⟨u,⟨_,hu⟩,hd⟩ := Erdos104.H.locate (data_seen hh Q) ht (hk.inter_right hc)
    (fun l hl => ⟨⟨Metric.mem_closedBall.mpr (by simpa using ha l), abs_le.mp hl.2.1,
      Metric.mem_closedBall.mpr (by simpa using hb l)⟩,hl.2.2⟩)
  exact ⟨u,hu,fun ε he => (hd ε he).mono fun _ hl => ⟨hl.1.1,hl.2⟩⟩

theorem spot_cover (hh : EquippedLab h C) (Q : Film z κ) {r : R} {x : Vec ι} (hx : h.Supp z r x) (b : ℝ) :
    ∃ y, Spot h Q (x,b,y) := by
  obtain ⟨M,_,hb⟩ := spot_bound hh Q
  have hc := isClosed_projection (fun p : Vec ι × ℝ => fun y => Spot h Q (p.1,p.2,y))
    (isCompact_closedBall (0 : Vec κ) M)
    (fun p y hp => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hb _ hp).1))
    ((spot_closed hh Q).preimage (continuous_fst.fst.prodMk
      (continuous_fst.snd.prodMk continuous_snd)))
  apply hc.closure_subset (a := (x,b))
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  let f : Sample ι κ → Vec ι × ℝ := fun u => (u.1,u.2.1)
  have hf : IsClosed (f ⁻¹' Metric.closedBall (x,b) (ε/2)) :=
    Metric.isClosed_closedBall.preimage (continuous_fst.prodMk continuous_snd.fst)
  have ht := L.cover hh hx b (half_pos he)
  obtain ⟨u,hu,hs⟩ := spot_hit hh Q hf (ht.mono (by
    rintro l ⟨ha,_,hl,hx'⟩
    refine ⟨ha,Metric.mem_closedBall.mpr ?_⟩
    rw [Prod.dist_eq,Real.dist_eq]
    exact max_le hx'.le hl.le))
  exact ⟨f u,⟨u.2.2,hs⟩,by rw [dist_comm]; exact
    (Metric.mem_closedBall.mp hu).trans_lt (half_lt_self he)⟩

theorem track_closed (hh : EquippedLab h C) (Q : Film z κ) : IsClosed (Track h Q) := by
  obtain ⟨M,_,hb⟩ := spot_bound hh Q
  refine isClosed_projection (fun q : Vec ι × Pt × ℝ => fun y =>
    Spot h Q (q.1,q.2.1.2-q.1 h.m*q.2.1.1,y) ∧ q.2.2 = Q.ev y q.2.1)
    (isCompact_closedBall (0 : Vec κ) M) (fun q y hy => ?_) ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hb _ hy.1).1
  · refine ((spot_closed hh Q).preimage (continuous_fst.fst.prodMk
      ((continuous_fst.snd.fst.snd.sub (((continuous_apply h.m).comp continuous_fst.fst).mul
        continuous_fst.snd.fst.fst)).prodMk continuous_snd))).inter ?_
    exact isClosed_eq continuous_fst.snd.snd
      (Q.ct.comp (continuous_snd.prodMk continuous_fst.snd.fst))

theorem track_hit (hh : EquippedLab h C) {Q : Film z κ} {S : Set (Vec ι × Pt × ℝ)} (hc : IsClosed S)
    (hp : Thick fun l : Line z => l.Active ∧ ∃ x : ℝ, |x| ≤ 1 ∧
        (h.val l, l.point x, Q.out l x) ∈ S) : (S ∩ Track h Q).Nonempty := by
  let p : Sample ι κ → ℝ → Pt := fun u x => (x,u.1 h.m*x+u.2.1)
  have hct : Continuous (Function.uncurry p) := by unfold p Function.uncurry; fun_prop
  have hs := isClosed_projection (fun u : Sample ι κ => fun x : ℝ =>
      |x| ≤ 1 ∧ (u.1,p u x,Q.ev u.2.2 (p u x)) ∈ S)
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)) (fun _ _ hx => abs_le.mp hx.1)
    ((isClosed_le continuous_snd.abs continuous_const).inter
      (hc.preimage (continuous_fst.fst.prodMk (hct.prodMk
        (Q.ct.comp (continuous_fst.snd.snd.prodMk hct))))))
  obtain ⟨u,⟨x,_,hx⟩,hu⟩ := spot_hit hh Q hs (hp.mono (by
    rintro l ⟨ha,x,hx,hl⟩
    refine ⟨ha,x,hx,?_⟩
    have he : p (data h Q l) x = l.point x := by
      simp only [p, data, (L.normed hh ha).2, Line.point]
    rw [he]
    exact hl))
  refine ⟨_,hx,u.2.2,?_,rfl⟩
  simpa only [p,add_sub_cancel_left] using hu

end Erdos104.N
