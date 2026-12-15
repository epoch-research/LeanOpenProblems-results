import Submission.X.Position
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
open scoped BigOperators

abbrev ax (l : Line z) (i : ℕ) := (centerAt l i).1
abbrev shift (l : Line z) (i : ℕ) := (centerAt l i).2 - 1

lemma exact_tangent (f : Touch l) (i : ℕ) : tangent (bent z) f i =
    (rot z i (f.e i)).1 / wall (rot z i (f.e i)).1 := by
  simp only [tangent,rawAt,raw,bent,shear,add_sub_cancel_right,mul_div_cancel₀ _ (z.pos i).ne']

lemma exact_elev (f : Touch l) (i : ℕ) : elev (bent z) f i = sag (rot z i (f.e i)) := by
  simp only [elev,offset,yAt,bent,shear,mul_div_cancel₀ _ (gapPos z i).ne',warp_undo]

lemma graph (f : Touch l) : ∀ᶠ i in z.U,
    arcEq (ax l i) (elev (bent z) f i - shift l i) (tangent (bent z) f i) ∧
    area f i = -gap (bent z) (ax l) (shift l) f i +
      (ax l i - (rot z i (f.e i)).1) * (sag (rot z i (f.e i)) + 1 - distN z i) := by
  filter_upwards [turn_area f,turn_inc f,(rot_zero (z:=z) f.mem).fst_nhds.abs.eventually_lt_const
    (by simp : |(0:Pt).1| < 1)] with i hi hn hx
  rw [hi,gap,exact_elev,exact_tangent]
  exact coords hn hx _

private lemma rel_angle (hq : Tendsto (q z) z.U (𝓝 0)) (f : Touch l) :
    Tendsto (fun i => gap (bent z) (ax l) (shift l) f i / divr f i) z.U (𝓝 (-l.m)) := by
  obtain ⟨c,hc,_⟩ := ctr_limit f
  have hx := (turn_lim (z:=z) hc).fst_nhds.sub (rot_zero (z:=z) f.mem).fst_nhds
  have hs := (sag_quot hq (e:=f.e) f.mem f.loc.tend).mul z.tiny
  have hg : Bd z.time (gam f) := by
    refine ⟨a.K,?_⟩
    filter_upwards [coord f,divr_ne f] with i hi hne
    rw [Real.norm_eq_abs,gam,abs_div,abs_of_pos (qpos z i),div_le_iff₀ (abs_pos.mpr hne)]
    exact (le_max_left _ _).trans hi.2
  have ht := (hx.mul ((hs.sub (distN_rate z)).mul hg.tend)).sub (rate f)
  rw [mul_zero,sub_zero,zero_mul,mul_zero,zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [graph f] with i hi
  rw [hi.2]
  have hiq := qpos z i
  have hir := z.pos i
  simp only [gam,gapScale,ax]; field_simp; ring

lemma signed (hq : Tendsto (q z) z.U (𝓝 0)) (hd : den a.s l.m = 0) (f g : Touch l) :
    ∀ᶠ i in z.U, 0 < gap (bent z) (ax l) (shift l) f i * gap (bent z) (ax l) (shift l) g i := by
  have hm : l.m ≠ 0 := by intro hm;simp [den,hm] at hd
  have hp : 0 < -l.m * -l.m := by rw [neg_mul_neg,← pow_two];exact sq_pos_of_ne_zero hm
  filter_upwards [((rel_angle hq f).mul (rel_angle hq g)).eventually_const_lt hp,
    f.mem,g.mem,f.along,g.along] with i hi hf hg ha hb
  have h := (scene z i).sign _ ((z.atI i).page.sub hf) _ ((z.atI i).page.sub hg) l.role
  unfold M.u at h;rw [ha,hb] at h
  rw [div_mul_div_comm] at hi
  exact (div_pos_iff_of_pos_right h).mp hi

theorem row (ht : a.T = some t) (hm : ¬Mixed t) (f : Touch l) : Nonempty (Row l (bent z)) := by
  obtain ⟨c,hc,_⟩ := ctr_limit f
  have h := turn_lim (z:=z) hc
  refine ⟨⟨ax l,shift l,c.1,c.2-1,h.fst_nhds,h.snd_nhds.sub_const 1,fun g =>
    (graph g).mono fun _ hi => hi.1,?_,signed (small_q z ht)⟩⟩
  intro hd
  obtain ⟨hN,hd⟩ := top_den ht hm f hd
  have he := tendsto_nhds_unique hc hN
  exact ⟨congrArg Prod.fst he,sub_eq_zero.mpr (congrArg Prod.snd he),hd⟩
end Erdos104.Flex
