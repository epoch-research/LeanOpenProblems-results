import Submission.V.Points
noncomputable section
namespace Erdos104.Ve
open Erdos104 D A M W T Z H P L B G I J U Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

lemma flat_correct (h : straight z) : Correct z (Ve.flat z) := by
  intro e he u hu
  have hx := raw_limit (z := z) he hu
  have havg := ((h e he).add (h z.e z.good)).div_const 2
  have hd : Tendsto (fun i => 1 - ((pt z i (e i)).2 + (root z i).2)/2) z.U (𝓝 1) := by
    simpa only [Prod.snd_zero,zero_add,zero_div,sub_zero] using
      ((((pt_zero (z := z) he).snd_nhds.add (root_zero z).snd_nhds).div_const 2).const_sub 1)
  -- Factor both differences of squares in the old chart to recover the flat ordinate.
  have hy : Tendsto (fun i => ((pt z i (e i)).2 - (root z i).2)/(q z i * z.r i)) z.U (𝓝 u.2) := by
    have ht := ((y_limit (z := z) he hu).add (hx.mul havg)).div hd one_ne_zero
    rw [zero_add,zero_div,mul_zero,add_zero,div_one] at ht
    refine ht.congr' ?_
    filter_upwards [hd.eventually_ne one_ne_zero] with i hi
    apply (div_eq_iff hi).mpr
    simp only [M.z]
    have hq := qpos z i
    have hr := z.pos i
    field_simp
    ring
  simpa only [Ve.flat,shear,raw,sub_add_cancel] using (hx.add (hy.const_mul a.s)).prodMk_nhds hy

lemma round_zero (ht : 0 < τ) (hs : Sane h z) (h' : straight z) :
    Tendsto (roundScale z) z.U (𝓝 0) := by
  -- Two distinct slopes cannot both be killed by the raw projection.
  obtain ⟨l,hl,hd⟩ : ∃ l : Line z, l.Active ∧ den a.s l.m ≠ 0 := by
    obtain ⟨_,_,hdiv⟩ := H.diverse z
    obtain ⟨l,hl,hr,_⟩ := (hdiv 0 1 one_pos).1.witness
    obtain ⟨k,hk,hs',_⟩ := (hdiv 1 1 one_pos).1.witness
    by_contra! hn
    apply Line.ne (show l.role ≠ k.role by rw [hr,hs']; decide)
    have h₁ := hn l hl
    have h₂ := hn k hk
    unfold den at h₁ h₂
    linear_combination l.m * h₂ - k.m * h₁
  obtain ⟨f,hf⟩ := touch_at ht hs hl 1
  obtain ⟨g,hg⟩ := touch_at ht hs hl 0
  have hd' : raw a.s f.pt - raw a.s g.pt ≠ 0 := by
    change f.X - a.s*f.pt.2 - (g.X - a.s*g.pt.2) ≠ 0
    rw [f.inc,g.inc,hf,hg]
    convert hd using 1
    unfold den
    ring
  have hΔ := (raw_limit (z := z) f.mem f.loc.tend).sub (raw_limit (z := z) g.mem g.loc.tend)
  have hr := ((h' f.e f.mem).sub (h' g.e g.mem)).div hΔ hd'
  rw [sub_self,zero_div] at hr
  refine hr.congr' ?_
  filter_upwards [hΔ.eventually_ne hd'] with i hi
  apply (div_eq_iff hi).mpr
  have hq := qpos z i
  have hp := z.pos i
  unfold roundScale
  field_simp
  ring

end Erdos104.Ve
