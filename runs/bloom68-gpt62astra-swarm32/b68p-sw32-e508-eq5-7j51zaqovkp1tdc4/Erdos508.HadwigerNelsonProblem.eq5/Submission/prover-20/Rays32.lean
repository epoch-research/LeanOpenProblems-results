import Mathlib

open Set Metric Filter Topology Complex
open scoped RealInnerProductSpace
noncomputable section
namespace Rays32

/-- A stable ray, not necessarily with the origin in `K`. -/
def Ray (K : Set ℂ) (p d : ℂ) : Prop := ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • d ∈ K

def NoEdge (K : Set ℂ) : Prop := ∀ x ∈ interior K, ∀ y ∈ K, dist x y ≠ 1

/-- This interface is definitionally the `Sweep` used for shell dyads. -/
def Sweep (K : Set ℂ) : Prop := ∀ X : Set ℂ, X ⊆ K → IsPreconnected X → ∀ z : ℂ,
  (∃x∈X, dist z x < 1) → (∃y∈X, 1 < dist z y) → z ∉ K

private lemma sweepApply {K : Set ℂ} (h : Sweep K) (C : Set ℂ) (hc : IsPreconnected C)
    (hC : C ⊆ K) {z x y : ℂ} (hx : x ∈ C) (hy : y ∈ C) (h₁ : dist x z < 1) (h₂ : 1 < dist y z) : z ∉ K :=
  h C hC hc z ⟨x,hx,(dist_comm x z) ▸ h₁⟩ ⟨y,hy,(dist_comm y z) ▸ h₂⟩

def wheel (s : ℝ) : ℂ := (Circle.exp (s*Real.pi/3) : ℂ)
def tangent (s : ℝ) : ℂ := I * wheel s

lemma norm_wheel (s : ℝ) : ‖wheel s‖ = 1 := Circle.norm_coe _
lemma norm_tangent (s : ℝ) : ‖tangent s‖ = 1 := by simp [tangent,norm_wheel]
lemma wheel_cont : Continuous wheel := by unfold wheel; fun_prop
lemma inner_tangent (u v : ℝ) : inner ℝ (wheel u) (tangent v) = -Real.sin ((v-u)*Real.pi/3) := by
  simp only [wheel,tangent,Complex.inner,Circle.coe_exp,exp_mul_I, ←Complex.ofReal_cos, ←Complex.ofReal_sin]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin,mul_re,mul_im, sub_mul,sub_div, Real.sin_sub]
  ring

lemma ray_scaled {S : Set ℂ} {p d : ℂ} {c : ℝ} (hS : Ray S p d) (hc : 0<c) : Ray S p (c • d) := by
  have ht : Tendsto (fun t : ℝ => t*c) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ t:ℝ in 𝓝[>] 0, 0 < t) fun t ht => mul_pos ht hc⟩
    simpa using ((show Continuous (fun t:ℝ => t*c) by fun_prop).tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  exact (ht.eventually hS).mono fun t h => by simpa only [smul_smul] using h

private lemma coord_eq (u h : ℂ) (hu : ‖u‖=1) (hh : inner ℝ u h=0) (t : ℝ)
    (ht : 0 ≤ 1-t^2*‖h‖^2) : ‖(Real.sqrt (1-t^2*‖h‖^2)) • u + t • h‖ = 1 := by
  have hh' : ‖(Real.sqrt (1-t^2*‖h‖^2)) • u + t • h‖^2 = 1 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hh, norm_smul,norm_smul,
      hu,Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_one, mul_pow,
      sq_abs,Real.sq_sqrt ht]
    ring
  nlinarith [norm_nonneg ((Real.sqrt (1-t^2*‖h‖^2)) • u + t • h)]

/-- Two opposite hues cannot run along rays with equal projection onto a two-color chart. -/
lemma no_equal_proj {A B : Set ℂ} {p u a b : ℂ} (hA : NoEdge A) (hB : NoEdge B)
    (ha : Ray (interior A) p a) (hb : Ray (interior B) p b) (hu : ‖u‖=1)
    (hq : p+u ∈ interior (A∪B)) (he : inner ℝ u a = inner ℝ u b) : False := by
  let h : ℂ := (1/2 : ℝ) • (b-a)
  have hh : inner ℝ u h = 0 := by change inner ℝ u ((1/2:ℝ) • _) = _; rw [real_inner_smul_right,inner_sub_right,he]; ring
  let f (t : ℝ) := p + t • (a+h) + Real.sqrt (1-t^2*‖h‖^2) • u
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 = p+u := by simp [f]
  have hq' : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ interior (A∪B) :=
    ((hf.tendsto 0).eventually_mem (isOpen_interior.mem_nhds (hf0 ▸ hq))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < 1-t^2*‖h‖^2 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (show Continuous (fun x:ℝ => 1-x^2*‖h‖^2) by fun_prop).continuousAt.eventually (lt_mem_nhds (show 0 < 1-(0:ℝ)^2*‖h‖^2 by norm_num))
  obtain ⟨t,ht,hat,hbt,hqt⟩ := (hpos.and (ha.and (hb.and hq'))).exists
  have he1 : f t - (p+t•a) = Real.sqrt (1-t^2*‖h‖^2) • u + t • h := by simp [f,smul_add]; abel
  have hea : a+h-b = -h := by change a+(1/2:ℝ) • (b-a)-b = -((1/2:ℝ) • (b-a)); simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]; ring
  have he2 : f t - (p+t•b) = Real.sqrt (1-t^2*‖h‖^2) • u + t • (-h) := by
    rw [←hea, smul_sub]; dsimp [f]; abel
  rcases (interior_subset hqt : f t ∈ A∪B) with hm|hm
  · apply hA _ hat _ hm
    rw [dist_comm, dist_eq_norm,he1]
    exact coord_eq _ _ hu hh _ ht.le
  · apply hB _ hbt _ hm
    rw [dist_comm, dist_eq_norm,he2]
    simpa using coord_eq _ (-h) hu (by simp [hh]) t (by simpa using ht.le)

lemma cross_nonpos {A B : Set ℂ} {p u a b : ℂ} (hA : NoEdge A) (hB : NoEdge B)
    (ha : Ray (interior A) p a) (hb : Ray (interior B) p b) (hu : ‖u‖=1)
    (hq : p+u ∈ interior (A∪B)) : inner ℝ u a * inner ℝ u b ≤ 0 := by
  by_contra! h
  rcases mul_pos_iff.mp h with h|h
  · exact no_equal_proj hA hB (ray_scaled ha h.2) (ray_scaled hb h.1) hu hq (by simp only [real_inner_smul_right]; ring)
  · exact no_equal_proj hA hB (ray_scaled ha (neg_pos.mpr h.2)) (ray_scaled hb (neg_pos.mpr h.1)) hu hq (by simp only [real_inner_smul_right]; ring)

private lemma ray_trend (p d : ℂ) : Tendsto (fun t : ℝ => p+t•d) (𝓝[>] 0) (𝓝 p) := by
  have h := (show Continuous (fun t:ℝ => p+t•d) by fun_prop).tendsto 0
  simpa using h.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

private lemma ray_nearer {u d : ℂ} (hu : ‖u‖=1) (hs : 0 < inner ℝ u d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖u-t•d‖ < 1 := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t*‖d‖^2 < 2*inner ℝ u d := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (show Continuous (fun t:ℝ=>t*‖d‖^2) by fun_prop).continuousAt.eventually (gt_mem_nhds (show (0:ℝ)*‖d‖^2<2*inner ℝ u d by linarith))
  filter_upwards [he, (self_mem_nhdsWithin : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t)] with t he ht
  change 0<t at ht
  have hsq := norm_sub_sq_real u (t•d)
  rw [hu, real_inner_smul_right, norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hsq
  nlinarith only [hsq, norm_nonneg (u-t•d), mul_lt_mul_of_pos_left he ht]

private lemma ray_farther {u d : ℂ} (hu : ‖u‖=1) (hd : ‖d‖=1) (hs : inner ℝ u d ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < ‖u-t•d‖ := by
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t)] with t ht
  change 0<t at ht
  have hsq := norm_sub_sq_real u (t•d)
  rw [hu, real_inner_smul_right, norm_smul,Real.norm_eq_abs,abs_of_pos ht,hd,mul_one] at hsq
  nlinarith only [hsq, norm_nonneg (u-t•d), sq_pos_of_pos ht,mul_nonpos_of_nonneg_of_nonpos ht.le hs]

private lemma arc_sweep {K C : Set ℂ} {p d u v : ℂ} (hS : Sweep K) (hc : IsPreconnected C) (hC : C⊆K)
    (hu : p+u∈C) (hv : p+v∈C) (hnu : ‖u‖=1) (hnv : ‖v‖=1) (hnd : ‖d‖=1)
    (hui : inner ℝ u d ≤ 0) (hvi : 0 < inner ℝ v d) : Ray Kᶜ p d := by
  filter_upwards [ray_nearer hnv hvi, ray_farther hnu hnd hui] with t ht1 ht2
  exact sweepApply hS C hc hC hv hu (by simpa only [dist_eq_norm,add_sub_add_left_eq_sub] using ht1)
    (by simpa only [dist_eq_norm,add_sub_add_left_eq_sub] using ht2)

/-- A supported circular arc cuts both tangent rays at the center out of that hue. -/
lemma arc_tangents {K : Set ℂ} {p : ℂ} {B : Set ℝ} (hK : Sweep K)
    (ho : IsOpen B) (hB : ∀v∈B,p+wheel v∈K) {v : ℝ} (hv : v∈B) :
    Ray Kᶜ p (tangent v) ∧ Ray Kᶜ p (-tangent v) := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho v hv
  let q := min r 1 / 2
  have hq : 0<q := by dsimp [q]; positivity
  have hqr : q<r := by dsimp [q]; linarith [min_le_left r 1]
  have hq1 : q≤1 := by dsimp [q]; linarith [min_le_right r 1]
  let f := fun s:ℝ => p+wheel s
  let C := f '' ball v r
  have hf : Continuous f := continuous_const.add wheel_cont
  have hc : IsPreconnected C := (convex_ball v r).isPreconnected.image _ hf.continuousOn
  have hC : C⊆K := by rintro _ ⟨s,hs,rfl⟩; exact hB _ (hsub hs)
  have h0 : p+wheel v ∈ C := ⟨v, mem_ball_self hr, rfl⟩
  have h1 : p+wheel (v+q) ∈ C := ⟨_, by simp [Metric.mem_ball,abs_of_pos hq,hqr], rfl⟩
  have h2 : p+wheel (v-q) ∈ C := ⟨_, by simp [Metric.mem_ball,abs_of_pos hq,hqr], rfl⟩
  have ha : 0 < Real.sin (q * Real.pi/3) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right hq1 Real.pi_pos.le, Real.pi_pos])
  constructor
  · apply arc_sweep hK hc hC h0 h1 (norm_wheel _) (norm_wheel _) (norm_tangent _)
    · simp only [inner_tangent,sub_self,zero_mul,zero_div,Real.sin_zero,neg_zero,le_refl]
    · rw [inner_tangent, show v-(v+q)= -q by ring, neg_mul,neg_div,Real.sin_neg,neg_neg]; exact ha
  · apply arc_sweep hK hc hC h0 h2 (norm_wheel _) (norm_wheel _) (by rw [norm_neg,norm_tangent])
    · simp only [inner_neg_right,inner_tangent,sub_self,zero_mul,zero_div,Real.sin_zero,neg_zero,le_refl]
    · simpa only [inner_neg_right,inner_tangent,neg_neg,sub_sub_cancel] using! ha

lemma pure_ray {A B : Set ℂ} {p d : ℂ} (hA : IsClosed A) (hB : IsClosed B)
    (hgate : ∀ᶠ z in 𝓝 p,z∉(A∩B) ∩ interior (A∪B)) (hc : Ray (interior (A∪B)) p d) :
    Ray (interior A) p d ∨ Ray (interior B) p d := by
  let U := interior (A∪B) ∩ Bᶜ
  let W := interior (A∪B) ∩ Aᶜ
  have hU : IsOpen U := isOpen_interior.inter hB.isOpen_compl
  have hW : IsOpen W := isOpen_interior.inter hA.isOpen_compl
  have hdis : Disjoint U W := by
    apply Set.disjoint_left.mpr
    intro z hz h'z
    exact (interior_subset hz.1 : z∈A∪B).elim h'z.2 hz.2
  have hUI : U ⊆ interior A := hU.subset_interior_iff.mpr fun z hz => (interior_subset hz.1 : z∈A∪B).resolve_right hz.2
  have hWI : W ⊆ interior B := hW.subset_interior_iff.mpr fun z hz => (interior_subset hz.1 : z∈A∪B).resolve_left hz.2
  have h : ∀ᶠ t : ℝ in 𝓝[>]0, p+t•d∈U∪W := by
    filter_upwards [(ray_trend p d).eventually hgate,hc] with t ht htc
    by_cases hmem : p+t•d∈B
    · exact Or.inr ⟨htc,fun ha => ht ⟨⟨ha,hmem⟩,htc⟩⟩
    · exact Or.inl ⟨htc,hmem⟩
  obtain ⟨r,hr,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hconn := (isPreconnected_Ioo (a:=(0:ℝ)) (b:=r)).image (fun t => p+t•d) (by fun_prop)
  have hc' : ((fun t:ℝ => p+t•d) '' Ioo 0 r) ⊆ U∪W := by rintro _ ⟨t,ht,rfl⟩; exact h' ht
  rcases hconn.subset_or_subset hU hW hdis hc' with e|e
  · exact Or.inl (Eventually.mono (Ioo_mem_nhdsGT hr) fun t ht => hUI (e ⟨t,ht,rfl⟩))
  · exact Or.inr (Eventually.mono (Ioo_mem_nhdsGT hr) fun t ht => hWI (e ⟨t,ht,rfl⟩))

private lemma segment_orth' {K : Set ℂ} {p u d : ℂ} (hK : IsClosed K) (hS : Sweep K)
    (hu : ‖u‖=1) (hd : ‖d‖=1) (hq : p+u∈K) (h₁ : Ray (interior K) p d)
    (h₂ : Ray (interior K) p (-d)) : ¬ 0 < inner ℝ u d := by
  intro hpos
  have h₁' : Ray K p d := h₁.mono fun _ h => interior_subset h
  have h₂' : Ray K p (-d) := h₂.mono fun _ h => interior_subset h
  have hp : p∈K := hK.mem_of_tendsto (ray_trend p d) h₁'
  obtain ⟨r₁,hr₁,h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₁'
  obtain ⟨r₂,hr₂,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₂'
  let r := min r₁ r₂
  have hr : 0<r := lt_min hr₁ hr₂
  let f := fun t:ℝ => p+t•d
  let C := f '' Ioo (-r) r
  have hc : IsPreconnected C := isPreconnected_Ioo.image _ (by dsimp [f]; fun_prop)
  have hC : C ⊆ K := by
    rintro _ ⟨t,ht,rfl⟩
    rcases lt_trichotomy t 0 with ht'|rfl|ht'
    · have hneg : (-t)∈Ioo 0 r₂ := ⟨by linarith, lt_of_lt_of_le (by linarith [ht.1] : -t<r) (min_le_right _ _)⟩
      have htemp : p + (-t) • (-d) ∈ K := h₂ hneg
      simpa only [f,neg_smul,smul_neg,neg_neg] using htemp
    · simpa [f] using hp
    · exact h₁ ⟨ht',ht.2.trans_le (min_le_left _ _)⟩
  have hneg : inner ℝ u (-d) ≤ 0 := by rw [inner_neg_right]; linarith
  obtain ⟨t,ht,ht₁,ht₂⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hr : ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 r)
    ((ray_nearer hu hpos).and (ray_farther hu (by simpa using hd : ‖-d‖=1) hneg))).exists
  apply sweepApply hS C hc hC (x:=f t) (y:=f (-t)) _ _ _ _ hq
  · exact ⟨t,⟨by linarith [ht.1], ht.2⟩,rfl⟩
  · exact ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩
  · simpa only [dist_comm (f t),f,dist_eq_norm,add_sub_add_left_eq_sub] using ht₁
  · rw [dist_comm]
    simpa only [f,dist_eq_norm,add_sub_add_left_eq_sub,neg_smul,smul_neg] using ht₂

private lemma segment_orth {K : Set ℂ} {p u d : ℂ} (hK : IsClosed K) (hS : Sweep K)
    (hu : ‖u‖=1) (hd : ‖d‖=1) (hq : p+u∈K) (h₁ : Ray (interior K) p d)
    (h₂ : Ray (interior K) p (-d)) : inner ℝ u d = 0 := by
  have ha := segment_orth' hK hS hu hd hq h₁ h₂
  have hb := segment_orth' hK hS hu (by simpa using hd : ‖-d‖=1) hq h₂ (by simpa using h₁)
  rw [inner_neg_right] at hb
  linarith

private lemma arc_nonorth {A : Set ℝ} (hAo : IsOpen A) (hne : A.Nonempty) (v : ℝ) :
    ∃u∈A, inner ℝ (wheel u) (tangent v) ≠ 0 := by
  obtain ⟨u,hu⟩ := hne
  by_cases e : inner ℝ (wheel u) (tangent v) = 0
  · rw [inner_tangent,neg_eq_zero] at e
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hAo u hu
    let q := min r 1 / 2
    have hq : 0<q := by dsimp [q]; positivity
    have hqr : q<r := by dsimp [q]; linarith [min_le_left r 1]
    have hq1 : q≤1 := by dsimp [q]; linarith [min_le_right r 1]
    have ha : 0 < Real.sin (q*Real.pi/3) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right hq1 Real.pi_pos.le, Real.pi_pos])
    have hn : Real.cos ((v-u)*Real.pi/3)≠0 := by
      intro H; have := Real.sin_sq_add_cos_sq ((v-u)*Real.pi/3); simp [e,H] at this
    refine ⟨u+q,hsub (by simp [Metric.mem_ball,abs_of_pos hq,hqr]),?_⟩
    rw [inner_tangent, show (v-(u+q))*Real.pi/3 = (v-u)*Real.pi/3 - q*Real.pi/3 by ring,Real.sin_sub,e]
    simpa only [zero_mul,zero_sub,neg_neg] using mul_ne_zero hn ha.ne'
  · exact ⟨u,hu,e⟩

private lemma ray_cover {A B C D : Set ℂ} {p d : ℂ} (hc : IsClosed C) (hd : IsClosed D)
    (h0 : p ∈ interior ((A∪B)∪(C∪D))) (hC : Ray Cᶜ p d) (hD : Ray Dᶜ p d) : Ray (interior (A∪B)) p d := by
  let U := interior ((A∪B)∪(C∪D)) ∩ (C∪D)ᶜ
  have hU : IsOpen U := isOpen_interior.inter (hc.union hd).isOpen_compl
  have hU' : U ⊆ interior (A∪B) := hU.subset_interior_iff.mpr fun _ hz => (interior_subset hz.1).resolve_right hz.2
  filter_upwards [(ray_trend p d).eventually_mem (isOpen_interior.mem_nhds h0),hC,hD] with t ht hC hD
  exact hU' ⟨ht, fun h => h.elim hC hD⟩

/-- Both halves of every central tangent have stable *opposite* hues. -/
lemma opposite_rays {Ka Kb Kc Kd : Set ℂ} {A B : Set ℝ} {p : ℂ}
    (ca : IsClosed Ka) (cb : IsClosed Kb) (cc : IsClosed Kc) (cd : IsClosed Kd)
    (sa : Sweep Ka) (sb : Sweep Kb) (sc : Sweep Kc) (sd : Sweep Kd)
    (hA : IsOpen A) (ha : A.Nonempty) (hB : IsOpen B)
    (hLA : ∀u∈A,p+wheel u∈Ka∩Kb) (hLB : ∀v∈B,p+wheel v∈Kc∩Kd)
    (h0 : p∈ interior ((Ka∪Kb)∪(Kc∪Kd)))
    (hgate : ∀ᶠ z in 𝓝 p,z∉(Ka∩Kb) ∩ interior (Ka∪Kb)) {v : ℝ} (hv : v∈B) :
    ∃ s : ℝ, (s=1 ∨ s= -1) ∧ Ray (interior Ka) p (s • tangent v) ∧ Ray (interior Kb) p (-(s • tangent v)) := by
  obtain ⟨c₁,c₂⟩ := arc_tangents sc hB (fun t ht => (hLB t ht).1) hv
  obtain ⟨d₁,d₂⟩ := arc_tangents sd hB (fun t ht => (hLB t ht).2) hv
  obtain ⟨u,hu,he⟩ := arc_nonorth hA ha v
  have he' := hLA u hu
  rcases pure_ray ca cb hgate (ray_cover cc cd h0 c₁ d₁) with a|a <;>
    rcases pure_ray ca cb hgate (ray_cover cc cd h0 c₂ d₂) with b|b
  · exact False.elim <| he (segment_orth ca sa (norm_wheel _) (norm_tangent _) he'.1 a b)
  · exact ⟨1, Or.inl rfl, by simpa only [one_smul] using a, by simpa only [one_smul] using b⟩
  · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_smul] using b, by simpa only [neg_one_smul,neg_neg] using a⟩
  · exact False.elim <| he (segment_orth cb sb (norm_wheel _) (norm_tangent _) he'.2 a b)

/-- Geometric sign-coherence for the projective separation of complementary shell dyads. -/
theorem sign_coherence {Ka Kb Kc Kd : Set ℂ} {A B : Set ℝ} {p : ℂ}
    (ca : IsClosed Ka) (cb : IsClosed Kb) (cc : IsClosed Kc) (cd : IsClosed Kd)
    (na : NoEdge Ka) (nb : NoEdge Kb)
    (sa : Sweep Ka) (sb : Sweep Kb) (sc : Sweep Kc) (sd : Sweep Kd)
    (hA : IsOpen A) (ha : A.Nonempty) (hB : IsOpen B)
    (hLA : ∀u∈A,p+wheel u∈(Ka∩Kb) ∩ interior (Ka∪Kb)) (hLB : ∀v∈B,p+wheel v∈Kc∩Kd)
    (h0 : p∈ interior ((Ka∪Kb)∪(Kc∪Kd)))
    (hgate : ∀ᶠ z in 𝓝 p,z∉(Ka∩Kb) ∩ interior (Ka∪Kb)) :
    ∃ s : ℝ→ℝ, (∀v∈B, s v=1 ∨ s v= -1) ∧
    ∀u∈A,∀v∈B,∀w∈B,0 ≤ (s v*Real.sin ((v-u)*Real.pi/3))*(s w*Real.sin ((w-u)*Real.pi/3)) := by
  classical
  let H := fun v (hv : v∈B) => opposite_rays ca cb cc cd sa sb sc sd hA ha hB
      (fun t ht => (hLA t ht).1) hLB h0 hgate hv
  let s : ℝ→ℝ := fun v => if hv : v ∈ B then (H v hv).choose else 1
  have hs (v) (hv : v∈B) : (s v=1 ∨ s v= -1) ∧ Ray (interior Ka) p (s v • tangent v) ∧
      Ray (interior Kb) p (-(s v • tangent v)) := by simpa only [s,dif_pos hv] using (H v hv).choose_spec
  refine ⟨s, fun v hv => (hs v hv).1, ?_⟩
  intro u hu v hv w hw
  have e := cross_nonpos na nb (hs v hv).2.1 (hs w hw).2.2 (norm_wheel _) (hLA u hu).2
  simp only [inner_neg_right, real_inner_smul_right, inner_tangent] at e
  linarith

end Rays32
#print axioms Rays32.sign_coherence
