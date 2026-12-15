import Submission.I.Base

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

omit [Fintype ι] in
private lemma heavy_slots {K : Set (TrioV ι)} {δ : ℝ} (hd : 0 < δ) (hm : mass h K δ) (j : R) :
    Heavy Y (fun i => (labelsAt h K i).image (fun e => slot e j)) := by
  refine ⟨δ,hd,?_⟩
  filter_upwards [hm,Y.live.sub] with i hi hs
  constructor
  · intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact hs.1 (Finset.mem_biUnion.mpr ⟨e,(Finset.mem_filter.mp he).1,in_dots e j⟩)
  · rw [Finset.card_image_of_injOn]
    · exact hi
    intro e he f hf hef
    change slot e j = slot f j at hef
    exact (T.dotted (Y.p i).marks).2.2 e (Finset.mem_filter.mp he).1 f
      (Finset.mem_filter.mp hf).1 _ (in_dots e j) (hef.symm ▸ in_dots f j)

theorem slots (hh : EquippedLab h C) (w : Crop z) {x : TrioV ι}
    (hx : x ∈ loci (h.pass hh w)) (j : R) : h.Supp z j (x j) := by
  refine ⟨giant a * (a.K+3),fun ε he => ?_⟩
  obtain ⟨δ,hd,hm⟩ := hx (ε/2) (half_pos he)
  have hs := heavy_slots hd hm j
  refine (G.dense_pair hs).mono ?_
  rintro l ⟨ha,hb,p,hp,hs'⟩
  refine ⟨ha,?_,hb,?_⟩
  · obtain ⟨i,hi,hrow,hfix⟩ := (hs'.and (hp.mem.and l.fixed)).exists
    obtain ⟨e,_,heq⟩ := Finset.mem_image.mp hi
    rw [← hfix,← (mem_row.mp hrow).2,← heq]
  · obtain ⟨_,_,hsub⟩ := hs
    rw [w.Ueq] at hsub
    have hy := (hs'.and hsub).mono fun _ hi => hi.2.1 hi.1
    refine lt_of_le_of_lt (le_of_tendsto ((G.pass_val hh w hp hy).dist tendsto_const_nhds) ?_)
      (half_lt_self he)
    filter_upwards [hs'] with i hi
    obtain ⟨e,he',heq⟩ := Finset.mem_image.mp hi
    rw [← heq]
    exact (dist_le_pi_dist ((h.pass hh w).tag i e) x j).trans
      (Metric.mem_ball.mp (Finset.mem_filter.mp he').2).le

end Erdos104.I
