import Mathlib

namespace Gate32

open Complex Set Filter Metric Topology

/-- One of the two intersections of the unit circles centered at `x` and `y`,
for `0 < dist x y < 2`. -/
noncomputable def roof (x y : ℂ) : ℂ :=
  let r := ‖y-x‖ / 2
  x + (y-x)/(‖y-x‖:ℂ) * ((r:ℂ) + I * (Real.sqrt (1-r^2):ℝ))

theorem roof_cont {x y : ℂ} (h : y ≠ x) :
    ContinuousAt (fun s : ℂ × ℂ => roof s.1 s.2) (x,y) := by
  have hn : (‖y-x‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  dsimp [roof]; fun_prop (disch := assumption)

private theorem norm_arc (t : ℝ) (ht : t ^ 2 ≤ 1) :
    ‖(t:ℂ) + I * (Real.sqrt (1-t^2):ℝ)‖ = 1 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ht)
  have e : ‖(t:ℂ) + I * (Real.sqrt (1-t^2):ℝ)‖ ^ 2 = 1 := by
    simp [Complex.sq_norm, Complex.normSq_apply] ; nlinarith
  nlinarith [norm_nonneg ((t:ℂ) + I * (Real.sqrt (1-t^2):ℝ))]

theorem roof_eq_unit {x y : ℂ} (h : y ≠ x) (h2 : ‖y-x‖ < 2) :
    dist (roof x y) x = 1 ∧ dist (roof x y) y = 1 := by
  let t := ‖y-x‖ / 2
  let d := (y-x)/(‖y-x‖:ℂ)
  let s := Real.sqrt (1-t^2)
  have hp : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hn : (‖y-x‖:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd : ‖d‖ = 1 := by simp [d,hp.ne']
  have he : d * (t:ℂ) * 2 = y-x := by dsimp [d,t]; push_cast; field_simp
  have hle : t^2 ≤ 1 := by dsimp [t]; nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (show 0 ≤ 2 + ‖y-x‖ by positivity)]
  have h1 : ‖(t:ℂ) + I*(s:ℂ)‖ = 1 := norm_arc _ hle
  have h3 : ‖-(t:ℂ) + I*(s:ℂ)‖ = 1 := by simpa [s] using norm_arc (-t) (by simpa using hle)
  change dist (x + d*((t:ℂ)+I*(s:ℂ))) x = 1 ∧ dist (x + d*((t:ℂ)+I*(s:ℂ))) y = 1
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left]
  have he2 : x+d*((t:ℂ)+I*(s:ℂ))-y = d*(-(t:ℂ)+I*(s:ℂ)) := by linear_combination he
  simp [he2,hd,h1,h3]

private theorem open_avoid_closure {A : Set ℂ} (hA : IsOpen A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) {x y : ℂ} (hx : x∈A) (hy : y∈closure A) : dist x y ≠ 1 := by
  intro e
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hA x hx
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hy r hr
  rw [dist_comm] at hd
  have h' : x + (z-y) ∈ A := hs (by simpa [Metric.mem_ball, dist_eq_norm] using hd)
  apply hi _ h' z hz
  rw [dist_eq_norm] at e ⊢
  convert e using 2; abel

/-- Points of the two closures cannot have a transverse common unit neighbor
in a chart covered by just those two closures. -/
theorem roof_forbidden {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B)
    (ha : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) (hb : ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1)
    {x y : ℂ} (hx : x ∈ closure A) (hy : y ∈ closure B) (hne : y ≠ x) (hl : ‖y-x‖ < 2) :
    roof x y ∉ interior (closure A ∪ closure B) := by
  intro hf
  have e₁ : ∀ᶠ s : ℂ × ℂ in 𝓝 (x,y), s.2 ≠ s.1 :=
    (isOpen_ne_fun continuous_snd continuous_fst).eventually_mem hne
  have e₂ : ∀ᶠ s : ℂ × ℂ in 𝓝 (x,y), ‖s.2 - s.1‖ < 2 :=
    (isOpen_lt ((continuous_snd.sub continuous_fst).norm) continuous_const).eventually_mem hl
  have e₃ := (roof_cont hne).tendsto.eventually_mem (isOpen_interior.mem_nhds hf)
  have e₄ : ∀ᶠ s : ℂ × ℂ in 𝓝 (x,y), s.2 ≠ s.1 ∧ ‖s.2-s.1‖ < 2 ∧ roof s.1 s.2 ∈ closure A ∪ closure B :=
    e₁.and (e₂.and (e₃.mono fun s hs => interior_subset hs))
  have hm : (x,y) ∈ closure (A ×ˢ B) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  obtain ⟨s,⟨hne',hl',hf'⟩,has,hbs⟩ := mem_closure_iff_nhds.mp hm _ e₄
  obtain ⟨h1,h2⟩ := roof_eq_unit hne' hl'
  exact hf'.elim (fun h => open_avoid_closure hA ha has h ((dist_comm ..).trans h1))
    (fun h => open_avoid_closure hB hb hbs h ((dist_comm ..).trans h2))

private theorem dyad_exclusion {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B)
    (ha : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) (hb : ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1)
    {p q : ℂ} (hp : p ∈ (closure A ∩ closure B) ∩ interior (closure A ∪ closure B))
    (hq : q ∈ interior (closure A ∪ closure B)) : dist p q ≠ 1 := by
  intro he
  let u := q-p
  let v := -I*u
  have hu : ‖u‖ = 1 := by simpa [u,←dist_eq_norm,dist_comm] using he
  have hv : ‖v‖ = 1 := by simp [v,hu]
  let z (t:ℝ) := p+(t:ℂ)*v
  let f (t:ℝ) := p+v*((t/2:ℝ)+I*(Real.sqrt (1-(t/2)^2):ℝ))
  have hz0 : z 0 = p := by simp [z]
  have hf0 : f 0 = q := by simp [f,v,u]; ring_nf; simp [I_sq]
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hf : Continuous f := by dsimp [f]; fun_prop
  have ez := hz.continuousAt.tendsto.eventually_mem (isOpen_interior.mem_nhds (hz0 ▸ hp.2))
  have ef := hf.continuousAt.tendsto.eventually_mem (isOpen_interior.mem_nhds (hf0 ▸ hq))
  have et : ∀ᶠ t:ℝ in 𝓝[>] 0, 0<t ∧ t<2 := Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<2)))
  obtain ⟨t,⟨ht,ht'⟩,hzt,hft⟩ := (et.and ((ez.filter_mono nhdsWithin_le_nhds).and (ef.filter_mono nhdsWithin_le_nhds))).exists
  have hd : ‖z t-p‖ = t := by simp [z,hv,abs_of_pos ht]
  have htwo : ‖z t-p‖ < 2 := hd.trans_lt ht'
  have hn : z t ≠ p := by intro h; simp [h] at hd; linarith
  have hr : roof p (z t) = f t := by
    rw [roof,hd]; dsimp [z,f]; push_cast; field_simp [show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne']; ring
  rcases (interior_subset hzt : z t∈closure A ∪ closure B) with h | h
  · have H := roof_forbidden hB hA hb ha hp.1.2 h hn htwo
    exact H (by simpa [hr,union_comm] using hft)
  · exact roof_forbidden hA hB ha hb hp.1.1 h hn htwo (hr ▸ hft)

/-- The closure of the local two-color interface cannot be at unit distance from the
interior of the union of the same two color closures. No assumptions on the other hues. -/
theorem closed_dyad_exclusion (A B : Set ℂ) (hA : IsOpen A) (hB : IsOpen B)
    (ha : ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1) (hb : ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1)
    {p q : ℂ} (hp : p ∈ closure ((closure A ∩ closure B) ∩ interior (closure A ∪ closure B)))
    (hq : q ∈ interior (closure A ∪ closure B)) : dist p q ≠ 1 := by
  intro he
  have ht := ((continuous_id.add (continuous_const (y := q-p))).continuousAt (x:=p)).tendsto.eventually_mem
    (s:=interior (closure A∪closure B)) (isOpen_interior.mem_nhds (by simpa using hq))
  obtain ⟨w,hw,h⟩ := mem_closure_iff_nhds.mp hp _ ht
  exact dyad_exclusion hA hB ha hb h hw (by simpa [dist_eq_norm] using he)

#print axioms closed_dyad_exclusion
end Gate32
