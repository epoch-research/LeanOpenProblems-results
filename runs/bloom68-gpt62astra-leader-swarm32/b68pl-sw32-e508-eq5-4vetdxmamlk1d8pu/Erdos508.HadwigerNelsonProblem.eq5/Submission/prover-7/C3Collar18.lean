import Submission.C3Angle18
import Submission.C3Hit18

/-! # A binary one-sided collar off three angles cannot avoid unit edges -/

open Set Function Filter Metric Topology
open scoped Topology

namespace HN.DenseC3
noncomputable section

/-- The inside or outside of the unit circle. -/
def side (b : Bool) (r : ℝ) : Prop := if b then r < 1 else 1 < r

lemma side_open (b : Bool) : IsOpen {y : ℂ | side b ‖y‖} := by
  cases b <;> first | exact isOpen_lt continuous_const continuous_norm | exact isOpen_lt continuous_norm continuous_const

lemma nearSide (s : Bool) : ∃ᶠ r : ℝ in 𝓝 1, side s r := by
  cases s <;> first | exact frequently_gt_nhds _ | exact frequently_lt_nhds _

/-- A one-sided neighborhood of a circle point consisting of points of `P`. -/
def Collar (u : Circle) (s : Bool) (P : ℂ → Prop) : Prop :=
  ∀ᶠ y in 𝓝 (u : ℂ), side s ‖y‖ → P y

lemma isOpen_Collar (s : Bool) (P : ℂ → Prop) : IsOpen {u : Circle | Collar u s P} := by
  suffices he : {u : Circle | Collar u s P} = (((↑) : Circle → ℂ) ⁻¹' interior {y : ℂ | side s ‖y‖ → P y}) by
    rw [he]; exact isOpen_interior.preimage continuous_subtype_val
  ext v; exact mem_interior_iff_mem_nhds.symm

lemma hit_one_at_rot (u : Circle) : hit 1 (u : ℂ) 1 = ((rot * u : Circle) : ℂ) := by
  rw [Circle.coe_mul, mul_comm (rot : ℂ)]
  apply congrArg (fun w : ℂ => (u : ℂ) * w)
  rw [show (rot : ℂ) = (⟨1/2, Real.sqrt 3/2⟩ : ℂ) by
    simp only [rot, Circle.coe_exp, Complex.exp_mul_I, ←Complex.ofReal_cos, ←Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; simp [Complex.mk_eq_add_mul_I]]
  apply Complex.ext <;> simp [hSq,hRe] <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (2:ℝ)⁻¹^2 by norm_num),
    Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3, Real.sqrt_nonneg (1- (2:ℝ)⁻¹^2)]

/-- Move from one transverse circle intersection into a specified side, keeping unit distance. -/
lemma hit_Collar {y : ℂ} (hy : y ≠ 0) (hy' : ‖y‖ < 2) {v : Circle} {k : ℝ} (hk : k^2 = 1)
    (hv : hit k y 1 = (v : ℂ)) {s : Bool} {P : ℂ → Prop} (hp : Collar v s P) :
    ∃ z : ℂ, dist z y = 1 ∧ P z := by
  have hq : ∀ᶠ r : ℝ in 𝓝 1, 0 ≤ hSq y r :=
    (hSq_continuousAt hy 1).tendsto.eventually (le_mem_nhds (hSq_one_pos y hy hy'))
  have hne : ∀ᶠ r : ℝ in 𝓝 1, side s ‖hit k y r‖ → P (hit k y r) := by
    apply (hit_continuousAt hy k 1).tendsto.eventually (p := fun z => side s ‖z‖ → P z)
    simpa only [hv,Collar] using hp
  obtain ⟨r,hrside,hrpos,hrq,hrne⟩ := ((nearSide s).and_eventually
    ((lt_mem_nhds (show (0:ℝ)<1 by norm_num)).and (hq.and hne))).exists
  obtain ⟨hn,hd⟩ := hit_prop hk y hy r hrpos.le hrq
  exact ⟨_, hd, hrne (by rw [hn]; exact hrside)⟩

/-- Given a patch around the rotated unit point, the `+` circle root of every nearby unit circle
still lies in that patch, and is a transverse root there. -/
lemma near_rot_hit (u : Circle) {P : Circle → Prop} (hp : ∀ᶠ w in 𝓝 (rot*u), P w) :
    ∀ᶠ y in 𝓝 (u : ℂ), y ≠ 0 ∧ ‖y‖ < 2 ∧ ∃ v : Circle, hit 1 y 1 = (v : ℂ) ∧ P v := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hp
  have h1 := (hit_one_continuousAt u.coe_ne_zero 1).eventually_mem
    (ball_mem_nhds (hit 1 (u:ℂ) 1) hε)
  filter_upwards [h1, isOpen_ne.mem_nhds u.coe_ne_zero,
    continuous_norm.continuousAt (gt_mem_nhds (show ‖(u:ℂ)‖ < 2 by rw [u.norm_coe]; norm_num))]
    with y hy h0 h2
  have hn := (hit_prop (s:=1) (by norm_num) y h0 1 zero_le_one (hSq_one_pos y h0 h2).le).1
  let v : Circle := ⟨hit 1 y 1,mem_sphere_zero_iff_norm.mpr hn⟩
  refine ⟨h0, h2, v,rfl, hball ?_⟩
  change dist (hit 1 y 1) (((rot*u:Circle)):ℂ)<ε
  simpa only [hit_one_at_rot, mem_ball] using hy

lemma same_monocollar_forbidden {ι : Type*} {c : ℂ → ι}
    (hc : ∀ z w, dist z w = 1 → c z ≠ c w) {i : ι} {u : Circle} {s t : Bool}
    (ha : Collar u s (fun z ↦ c z = i)) (hb : Collar (rot*u) t (fun z ↦ c z = i)) : False := by
  have h1 := near_rot_hit u ((isOpen_Collar t _).mem_nhds hb)
  have h2 : ∀ᶠ r : ℝ in 𝓝 1, side s ‖(r:ℂ)*(u:ℂ)‖ → c ((r:ℂ)*(u:ℂ)) = i := by
    apply (show ContinuousAt (fun r : ℝ ↦ (r:ℂ)*(u:ℂ)) 1 by fun_prop).tendsto.eventually (p := fun z => side s ‖z‖ → c z = i)
    simpa [Collar] using ha
  have h3 : ∀ᶠ r : ℝ in 𝓝 1, let y := (r:ℂ)*(u:ℂ); y ≠ 0 ∧ ‖y‖ < 2 ∧
      ∃ v : Circle, hit 1 y 1 = (v:ℂ) ∧ Collar v t (fun z ↦ c z = i) := by
    apply (show ContinuousAt (fun r : ℝ ↦ (r:ℂ)*(u:ℂ)) 1 by fun_prop).tendsto.eventually (p := fun y => y ≠ 0 ∧ ‖y‖ < 2 ∧ ∃ v : Circle, hit 1 y 1 = (v:ℂ) ∧ Collar v t (fun z ↦ c z = i))
    simpa using h1
  obtain ⟨r,hr,hrp,hrc,h0,h2',v,hv,hvp⟩ := ((nearSide s).and_eventually
    ((lt_mem_nhds (show (0:ℝ)<1 by norm_num)).and (h2.and h3))).exists
  have hy := hrc (by simpa [u.norm_coe,Real.norm_eq_abs, abs_of_pos hrp] using hr)
  obtain ⟨w,hw,hc'⟩ := hit_Collar h0 h2' (by norm_num : (1:ℝ)^2=1) hv hvp
  exact hc _ _ hw (hc'.trans hy.symm)

/-- A collar predicate holds on a preconnected set that itself contains a one-sided collar. -/
lemma connected_Collar {u : Circle} {s : Bool} {P : ℂ → Prop} (hp : Collar u s P) :
    ∃ W : Set ℂ, IsPreconnected W ∧ W.Nonempty ∧ W ⊆ {y | P y} ∧ Collar u s (· ∈ W) := by
  let g : ℝ × ℂ → ℂ := fun p ↦ ((p.1:ℂ) / (‖p.2‖:ℂ)) * p.2
  have hgq {p : ℝ × ℂ} (h0 : p.2 ≠ 0) : ContinuousAt g p := by
    have hh : (‖p.2‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
    dsimp [g]; fun_prop (disch := assumption)
  have hu : g (1,(u:ℂ)) = u := by simp [g,u.norm_coe]
  have hpre : {p | side s ‖g p‖ → P (g p)} ∈ 𝓝 (1,(u:ℂ)) :=
    by
    apply (hgq u.coe_ne_zero).tendsto.eventually (p := fun z => side s ‖z‖ → P z)
    simpa only [hu,Collar] using hp
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨a,ha,haA⟩ := Metric.mem_nhds_iff.mp (inter_mem hA (lt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  obtain ⟨b,hb,hbB⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (isOpen_ne.mem_nhds u.coe_ne_zero))
  let R := (ball (1:ℝ) a) ∩ {r | side s r}
  let V := ball (u:ℂ) b
  have gnorm {p : ℝ × ℂ} (hp' : p ∈ R ×ˢ V) : ‖g p‖ = p.1 := by
    have h0 : p.2 ≠ 0 := (hbB hp'.2).2; have hp0 : 0 < p.1 := (haA hp'.1.1).2
    simp [g,norm_mul,norm_div,Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),abs_of_pos hp0,norm_ne_zero_iff.mpr h0]
  refine ⟨g '' (R ×ˢ V),?_,?_,?_,?_⟩
  · apply IsPreconnected.image _ _ (fun p h ↦ (hgq (hbB h.2).2).continuousWithinAt)
    apply IsPreconnected.prod _ (Metric.isPathConnected_ball hb).isConnected.isPreconnected
    apply Convex.isPreconnected
    apply (convex_ball 1 a).inter
    cases s <;> first | exact convex_Iio _ | exact convex_Ioi _
  · obtain ⟨r,hr,hm⟩ := ((nearSide s).and_eventually (ball_mem_nhds 1 ha)).exists
    exact ⟨_, ⟨(r,(u:ℂ)), ⟨⟨hm,hr⟩,mem_ball_self hb⟩,rfl⟩⟩
  · rintro _ ⟨p,hp',rfl⟩
    exact (hAB ⟨(haA hp'.1.1).1,(hbB hp'.2).1⟩) (by simpa [gnorm hp'] using hp'.1.2)
  · have hnorm : ∀ᶠ z in 𝓝 (u:ℂ), ‖z‖ ∈ ball (1:ℝ) a := by
      apply continuous_norm.continuousAt; simpa [u.norm_coe] using ball_mem_nhds (1:ℝ) ha
    filter_upwards [hnorm,ball_mem_nhds (u:ℂ) hb] with z hz hzb
    intro hs
    have h0 := (hbB hzb).2
    exact ⟨(‖z‖,z), ⟨⟨hz,hs⟩,hzb⟩,by simp [g, norm_ne_zero_iff.mpr h0]⟩

end
end HN.DenseC3
