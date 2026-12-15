import Submission.X.Spin
import Submission.X.Coords
import Submission.X.Face
import Submission.X.Warp
import Submission.X.Blend
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
variable {e : ℕ → Edge} {u : Pt}

lemma rot_zero (he : onPage z e) : Tendsto (fun i => rot z i (e i)) z.U (𝓝 (0:Pt)) :=
  turn_lim (z:=z) (pt_zero he)

private lemma diff_y (hq : Tendsto (q z) z.U (𝓝 0)) (he : onPage z e) (hu : closeTo z e u) :
    Tendsto (fun i => ((pt z i (e i)).2 - (root z i).2)/z.r i) z.U (𝓝 0) := by
  have hx := raw_limit he hu
  have hy := y_limit he hu
  have hr := root_zero z
  have hp := pt_zero he
  have hd : Tendsto (fun i => 2 - ((pt z i (e i)).2+(root z i).2)) z.U (𝓝 (2:ℝ)) := by
    simpa using (hp.snd_nhds.add hr.snd_nhds).const_sub 2
  have h := (((hq.const_mul 2).mul hy).add (hx.mul (hp.fst_nhds.add hr.fst_nhds))).div hd (by norm_num)
  simp only [mul_zero,zero_mul,Prod.fst_zero, add_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [hd.eventually_ne (by norm_num : (2:ℝ) ≠ 0)] with i hi
  apply (div_eq_iff hi).mpr
  have hqi := qpos z i;have hri := z.pos i
  simp only [M.z];field_simp;ring

lemma rot_quot (hq : Tendsto (q z) z.U (𝓝 0)) (he : onPage z e) (hu : closeTo z e u) :
    Tendsto (fun i => (rot z i (e i)).1/z.r i) z.U (𝓝 (raw a.s u)) ∧
    Tendsto (fun i => (rot z i (e i)).2/z.r i) z.U (𝓝 0) := by
  have hx := raw_limit he hu
  have hy := diff_y hq he hu
  have ha := axis_lim z
  constructor
  · have h := (hx.mul ha.snd_nhds).sub (hy.mul ha.fst_nhds)
    rw [zero_mul,sub_zero,show north.2 = 1 from rfl,mul_one] at h
    refine h.congr fun i => ?_
    simp only [rot,turn,RoughAux.place,RoughAux.spin,det,Prod.fst_sub,Prod.snd_sub];ring
  · have h := (hx.mul ha.fst_nhds).add (hy.mul ha.snd_nhds)
    rw [zero_mul,add_zero,show north.1 = 0 from rfl,mul_zero] at h
    refine h.congr fun i => ?_
    simp only [rot,turn,RoughAux.place,RoughAux.spin,dot,Prod.fst_sub,Prod.snd_sub];ring

private lemma level (a b : Pt) (r : ℝ) (hr : r ≠ 0) (hu : M.z r a = b) :
    2*r*b.2 = 2*a.2 - A.sq a := by
  subst b; unfold A.sq; simp only [M.z]; field_simp;ring

private lemma level_diff (z : Lens Y C F) (e : ℕ → Edge) :
    ∀ᶠ i in z.U, 2*q z i * ((M.z (q z i) (pt z i (e i))).2 - (M.z (q z i) (root z i)).2) =
      2*distN z i * (rot z i (e i)).2 - A.sq (rot z i (e i)) := by
  filter_upwards [axis_unit z,(distN_lim z).eventually_ne one_ne_zero] with i hi hn
  have he : A.sq (rot z i (e i)) = A.sq (pt z i (e i) - root z i) := RoughAux.spin_sq hi _
  rw [mul_sub,level _ _ _ (qpos _ _).ne' rfl,level _ _ _ (qpos _ _).ne' rfl,he]
  simp only [rot,turn,RoughAux.place,RoughAux.spin,dot,axis,north,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Prod.fst_sub,Prod.snd_sub,A.sq]
  field_simp;ring

lemma sag_lim (he : onPage z e) : Tendsto (fun i => sag (rot z i (e i))) z.U (𝓝 0) := by
  have h := rot_zero he
  simpa only [Prod.snd_zero, sub_self] using h.snd_nhds.sub ((wall_zero h.fst_nhds).const_sub 1)

lemma sag_quot (hq : Tendsto (q z) z.U (𝓝 0)) (he : onPage z e) (hu : closeTo z e u) :
    Tendsto (fun i => sag (rot z i (e i))/gapScale z i) z.U (𝓝 u.2) := by
  have hy := y_limit he hu
  have H := (rot_quot hq he hu).2
  have hw := wall_zero (rot_zero he).fst_nhds
  have hd := (hw.const_mul 2).sub (sag_lim he)
  rw [mul_one,sub_zero] at hd
  have h := ((hy.sub ((distN_rate z).mul H)).const_mul 2).div hd (by norm_num)
  rw [zero_mul,sub_zero,mul_div_cancel_left₀ _ (by norm_num)] at h
  refine h.congr' ?_
  filter_upwards [level_diff z e,(rot_zero he).fst_nhds.abs.eventually_lt_const
    (by simp : |(0:Pt).1| < 1), hd.eventually_ne (by norm_num : (2:ℝ) ≠ 0)] with i hi hx hd'
  apply (div_eq_iff hd').mpr
  rw [div_mul_eq_mul_div,← sag_square _ hx]
  have hqi := qpos z i;have hri := z.pos i
  rw [gapScale];field_simp
  linear_combination hi

theorem bent_correct (hq : Tendsto (q z) z.U (𝓝 0)) : Correct z (bent z) := by
  intro e he u hu
  have h := ((rot_quot hq (e:=e) he hu).1).div (wall_zero (rot_zero (z:=z) he).fst_nhds) one_ne_zero
  rw [div_one] at h
  have v := undo_limit (sag_lim (z:=z) he) (sag_quot hq he hu)
  simpa only [bent,shear,Pi.div_apply,div_right_comm _ (wall _) (z.r _),raw,sub_add_cancel] using
    (h.add (v.const_mul a.s)).prodMk_nhds v

end Erdos104.Flex
