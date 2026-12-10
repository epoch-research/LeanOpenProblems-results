import Submission.Geo29.Select22
/-! Direct elementary realization of the transverse tip criterion for any closed hue
obtained as the closure of an independent open set. -/
namespace Select22
open Set Filter Topology
noncomputable section

private def hpart (r : ℝ) := Real.sqrt ((1/r)^2-(1/2:ℝ)^2)
private def part (s r : ℝ) : ℂ := ⟨1/2,s*hpart r⟩
private def root (s : ℝ) (z : ℂ) := z*part s ‖z‖

private theorem hpart_sq {r : ℝ} (hr : 0<r) (hr' : r<2) :
    (hpart r)^2 = (1/r)^2-(1/2:ℝ)^2 := by
  have hmid : (1/2:ℝ) ≤ 1/r := by rw [le_div_iff₀ hr]; linarith
  exact Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (by linarith) hmid))

private theorem parts {s : ℝ} (hs : s^2=1) {r : ℝ} (hr : 0<r) (hr' : r<2) :
    ‖part s r‖=1/r ∧ ‖1-part s r‖=1/r := by
  have ht := hpart_sq hr hr'
  have hsq : (s*hpart r)^2=(1/r)^2-(1/2:ℝ)^2 := by rw [mul_pow,hs,one_mul,ht]
  have hp := Complex.sq_norm_sub_sq_re (part s r)
  have hm := Complex.sq_norm_sub_sq_re (1-part s r)
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at hm
  change ‖part s r‖^2-(1/2)^2=(s*hpart r)^2 at hp
  change ‖1-part s r‖^2-(1-1/2)^2=(-(s*hpart r))^2 at hm
  have hq : 0 ≤ 1/r := by positivity
  constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) hq).mp <;> nlinarith

private theorem root_unit (s : ℝ) (hs : s^2=1) {z : ℂ} (hz : 0<‖z‖) (hz' : ‖z‖<2) :
    ‖root s z‖=1 ∧ ‖z-root s z‖=1 := by
  obtain ⟨hp,hm⟩ := parts hs hz hz'
  unfold root; constructor
  · rw [norm_mul,hp]; field_simp
  · rw [←mul_one_sub, norm_mul,hm]; field_simp

private theorem root_hits {z : ℂ} (hz : 0<‖z‖) (hz' : ‖z‖<2) (u : Circle)
    (h : ‖z-(u:ℂ)‖=1) : ∃ s : ℝ, s^2=1 ∧ root s z = u := by
  let v := (u:ℂ)/z
  have hz0 := norm_pos_iff.mp hz
  have hv : ‖v‖=1/‖z‖ := by dsimp [v]; rw [norm_div,Circle.norm_coe]
  have hvo : ‖1-v‖=1/‖z‖ := by
    change ‖1-(u:ℂ)/z‖=_; rw [←div_self hz0, ←sub_div, norm_div, h]
  have h1 := Complex.sq_norm_sub_sq_re v
  have h2 := Complex.sq_norm_sub_sq_re (1-v)
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub,hvo,hv] at h1 h2
  have hre : v.re=1/2 := by linarith [show v.re^2 = (1-v.re)^2 by nlinarith [h1,h2]]
  have him : v.im=hpart ‖z‖ ∨ v.im= -(hpart ‖z‖) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [hpart_sq hz hz']; nlinarith [hre,h1]
  have make (s : ℝ) (hs : s^2=1) (hi : v.im=s*hpart ‖z‖) : ∃ s : ℝ, s^2=1 ∧ root s z=u := by
    have hvp : v=part s ‖z‖ := Complex.ext hre hi
    exact ⟨s,hs,by rw [root,←hvp]; dsimp [v]; field_simp⟩
  rcases him with hi|hi
  · exact make 1 (by norm_num) (by simpa using hi)
  · exact make (-1) (by norm_num) (by simpa using hi)

private theorem continuousAt_root (s : ℝ) {z : ℂ} (hz : z≠0) : ContinuousAt (root s) z := by
  unfold root part hpart
  simp_rw [Complex.mk_eq_add_mul_I]; fun_prop (disch := simp [hz])

private theorem closed_open_no_edge {O : Set ℂ} (hO : IsOpen O)
    (hn : ∀ x∈O,∀ y∈O,dist x y ≠ 1) {x y : ℂ} (hx : x∈closure O) (hy : y∈O) : dist x y≠1 := by
  intro he
  have ev : ∀ᶠ x' in 𝓝 x, y+(x'-x)∈O := (show ContinuousAt (fun x' : ℂ => y+(x'-x)) x by fun_prop).preimage_mem_nhds
    (hO.mem_nhds (by simpa using hy))
  obtain ⟨t,ht,ht'⟩ := (mem_closure_iff_frequently.mp hx |>.and_eventually ev).exists
  exact hn t ht _ ht' (by rw [dist_eq_norm,show t-(y+(t-x))=x-y by ring,←dist_eq_norm,he])

/-- Every independent open set has the `Tip` property on its closure. -/
theorem tip_closure {O : Set ℂ} (hO : IsOpen O) (hn : ∀ x∈O,∀ y∈O,dist x y ≠ 1) :
    Tip (closure O) := by
  intro p u hu y hd hd' he hy
  obtain ⟨s,hs,hu'⟩ := root_hits hd hd' u (by rwa [show y-p-(u:ℂ)=y-(p+u) by ring])
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have h0 : ContinuousAt (fun y' : ℂ => root s (y'-p)) y :=
    (continuousAt_root s (norm_pos_iff.mp hd)).comp_of_eq (by fun_prop : ContinuousAt (fun y':ℂ=>y'-p) y) rfl
  have h1 : ∀ᶠ y' in 𝓝 y, dist (root s (y'-p)) (u:ℂ) < r :=
    (h0.preimage_mem_nhds (t := Metric.ball (u:ℂ) r) (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,hu'] using hr)))
  have h2 : ∀ᶠ y' in 𝓝 y, ‖y'-p‖ ∈ Ioo 0 2 :=
    (show ContinuousAt (fun y' : ℂ=>‖y'-p‖) y by fun_prop).preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hd,hd'⟩)
  obtain ⟨y',hy'O,hnear,hbd⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually (h1.and h2)).exists
  obtain ⟨hcir,hunit⟩ := root_unit s hs hbd.1 hbd.2
  let u' : Circle := ⟨root s (y'-p),by change _ ∈ Metric.sphere (0:ℂ) 1; simpa using hcir⟩
  have hK : p+(u':ℂ)∈closure O := hrU (a :=u') hnear
  apply closed_open_no_edge hO hn hK hy'O
  rw [dist_comm,dist_eq_norm,show y'-(p+(u':ℂ))=y'-p-(u':ℂ) by ring]; exact hunit
end
end Select22
#print axioms Select22.tip_closure
