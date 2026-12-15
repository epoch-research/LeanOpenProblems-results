import Submission.X.Relation
import Submission.X.Lead
import Submission.X.Expand
import Submission.X.Shift
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

lemma lift_shear {U M : ℕ → ℝ} {g : ℝ → ℝ} (hd : den a.s l.m ≠ 0)
    (hm : Tendsto M z.U (𝓝 (slopeR a.s l.m)))
    (he : ∀ f : Touch l, Tendsto (fun i => (offset p f i -
      (U i + M i * (gapScale z i * rawAt p f i))) / distance z i) z.U (𝓝 (g f.X))) :
    Lift l p (scale z) (fun X => den a.s l.m * g X) := by
  let D (i : ℕ) := 1 + a.s * M i
  have hD : Tendsto D z.U (𝓝 (den a.s l.m)⁻¹) := by
    have h := (hm.const_mul a.s).const_add 1
    rw [slopeR,show 1 + a.s * (l.m / den a.s l.m) = (den a.s l.m)⁻¹ by
      field_simp;ring] at h
    exact h
  refine ⟨fun i => U i / (D i * gapScale z i), fun i => M i / D i, fun f => ?_⟩
  have H := (he f).div hD (inv_ne_zero hd)
  rw [div_inv_eq_mul,mul_comm] at H
  refine H.congr' ?_
  filter_upwards [hD.eventually_ne (inv_ne_zero hd)] with i hi
  have hp := gapPos z i;have hq := depthPos z i
  have hqi := qpos z i; have hri := z.pos i
  simp only [Pi.div_apply,offset,distance,scale,rawAt,raw,yAt,xAt]
  field_simp
  dsimp only [D];ring

abbrev principal (p : Dots) (d : Row l p) (f : Touch l) (i : ℕ) :=
  slopeSeq z d.A i * (gapScale z i * rawAt p f i)

lemma top_polynomial (hp : Correct z p) (b : Blend z) (d : Row l p) (hd : den a.s l.m ≠ 0)
    (f : Touch l) :
    let M := slopeR a.s l.m
    let X := raw a.s (l.point f.X)
    let W := centerHt d.A d.V
    Tendsto (fun i => (offset p f i - (undo (W i) + speed (undo (W i)) * principal p d f i)) /
      distance z i) z.U (𝓝 (mainTerm b.Q b.J b.R M X)) := by
  intro M X W
  obtain ⟨ha,hv,hs⟩ := d.face hd
  have hA : Tendsto d.A z.U (𝓝 0) := ha ▸ d.hor
  have hV : Tendsto d.V z.U (𝓝 0) := hv ▸ d.vert
  have ht := tangent_zero hp f
  have hw := wall_zero hA
  have hr := cosh_one hp f
  have hw' : Tendsto W z.U (𝓝 0) := by
    simpa only [sub_self,add_zero] using hV.add (hw.const_sub 1)
  have hg : Tendsto (fun i => warp (offset p f i) - W i) z.U (𝓝 0) := by
    simpa only [sub_self] using (elev_zero hp f).sub hw'
  have hz : Tendsto (fun i => principal p d f i / gapScale z i) z.U (𝓝 (M * X)) := by
    have h := (hs.div hw one_ne_zero).mul (raw_pos f hp)
    rw [div_one] at h
    refine h.congr fun i => ?_
    rw [principal,mul_div_assoc,mul_div_cancel_left₀ _ (gapPos z i).ne']; rfl
  have hc := coeff_limit b hA hs ht (X:=X) (by
    simpa only [tangent,mul_div_cancel_left₀ _ (z.pos _).ne'] using
      (show Tendsto (fun i => rawAt p f i) z.U (𝓝 X) from raw_pos f hp))
  have h₁ : Tendsto (fun i => coeffA (wall (d.A i)) (cosh (tangent p f i))) z.U (𝓝 (1/4)) := by
    have h := hw.div ((hr.add_const 1).mul (hw.const_add 1)) (by norm_num)
    norm_num at h;exact h
  have h₂ : Tendsto (fun i => coeffB (wall (d.A i)) (cosh (tangent p f i))) z.U (𝓝 (1/2)) := by
    have h := hr.div (hw.const_mul 2) (by norm_num)
    rw [mul_one] at h;exact h
  have he := jet_limit b hg hz h₁ h₂ hc (by
    filter_upwards [d.eq f,hA.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)] with i hi hx
    have h := implicit_jet hx hi
    have h' : principal p d f i = -d.A i * tangent p f i / wall (d.A i) := by
      have hq := qpos z i
      simp only [principal,slopeSeq,gapScale,tangent];field_simp
    rw [h']
    simpa only [sub_add_eq_sub_sub,W,centerHt,elev] using h)
  have ho : Tendsto (fun i => offset p f i/gapScale z i) z.U (𝓝 (l.point f.X).2) := by
    simp only [offset,mul_div_cancel_left₀ _ (gapPos z _).ne']
    exact (f.position hp).snd_nhds
  have hW : Tendsto (fun i => W i / gapScale z i) z.U (𝓝 ((l.point f.X).2-M*X)) := by
    simpa only [sub_div,sub_sub_cancel] using (warp_limit (offset_zero hp f) ho).sub he.1
  apply warp_shift b (offset_zero hp f) hW hz
  convert he.2 using 2
  unfold mainTerm M; ring

theorem top_develop (hp : Correct z p) (b : Blend z) (d : Row l p) (hd : den a.s l.m ≠ 0) :
    Develop l p (scale z) (tune a.s b.Q b.J b.R) := by
  let W := centerHt d.A d.V
  let m := fun i => speed (undo (W i)) * slopeSeq z d.A i
  have hm : Tendsto m z.U (𝓝 (slopeR a.s l.m)) := by
    obtain ⟨ha,hv,hs⟩ := d.face hd
    have hw := wall_zero (show Tendsto d.A z.U (𝓝 0) from ha ▸ d.hor)
    have hW : Tendsto W z.U (𝓝 0) := by
      simpa only [hv,sub_self,add_zero] using d.vert.add (hw.const_sub 1)
    have h := (((undo_zero hW).const_mul (3/2)).const_sub 1).mul (hs.div hw one_ne_zero)
    rw [mul_zero,sub_zero,div_one,one_mul] at h;exact h
  let g := fun x => mainTerm b.Q b.J b.R (slopeR a.s l.m) (raw a.s (l.point x))
  have hl := lift_shear (U:=fun i => undo (W i)) (p:=p) (g:=g) hd hm (by
    intro f
    simpa only [m, mul_assoc,principal,W,g] using top_polynomial hp b d hd f)
  have hsym := symbolic b l hd
  exact develop hp (scalePos _) hl hsym.1 fun _ => hsym.2
end Erdos104.Flex
