import Submission.HNTop.TriangleGeometry
import Submission.HNTop.TriangleSwitch

/-! # Two crossed paths pin a clean center

Vary just one angle through a one-sided pure interval. The other angle is sampled
arbitrarily close to a switch, with the opposite bit. This replaces a claim about
fixed endpoints of a color-preserving local diffeomorphism by two ordinary IVTs.
-/
namespace HNTop.Triangle
open Set Filter
open scoped Topology

/-- If arbitrarily close parameter values forbid a crossing along the *open*
interval of a path, the limiting endpoints cannot strictly straddle one. -/
theorem no_straddle {a H : ℝ} (hH : 0 < H) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h : ∃ᶠ p in 𝓝 a, ∀ k ∈ Ioo 0 H, f (p,k) ≠ 1) :
    ¬ ((f (a,0) < 1 ∧ 1 < f (a,H)) ∨ (1 < f (a,0) ∧ f (a,H) < 1)) := by
  have h0 : Continuous fun p ↦ f (p,0) := hf.comp (continuous_id.prodMk continuous_const)
  have h1 : Continuous fun p ↦ f (p,H) := hf.comp (continuous_id.prodMk continuous_const)
  rintro (⟨hlo,hhi⟩|⟨hhi,hlo⟩)
  · obtain ⟨p,hp,h0',h1'⟩ := (h.and_eventually ((h0.tendsto a).eventually_lt_const hlo |>.and
      ((h1.tendsto a).eventually_const_lt hhi))).exists
    obtain ⟨k,hk,he⟩ := intermediate_value_Ioo hH.le (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show 1 ∈ Ioo (f (p,0)) (f (p,H)) from ⟨h0',h1'⟩)
    exact hp k hk he
  · obtain ⟨p,hp,h0',h1'⟩ := (h.and_eventually ((h0.tendsto a).eventually_const_lt hhi |>.and
      ((h1.tendsto a).eventually_lt_const hlo))).exists
    obtain ⟨k,hk,he⟩ := intermediate_value_Ioo' hH.le (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show 1 ∈ Ioo (f (p,H)) (f (p,0)) from ⟨h1',h0'⟩)
    exact hp k hk he

/-- A collision of opposite pure inputs in a small angular rectangle produces a
bad point. Then every sufficiently close center whose unit circle avoids bad
points is pinned at distance one from the rotated endpoint `z+dir t`. -/
theorem gap_pin (B : Trace step) {t : ℝ} {i : Bool} (G : B.Gap t i)
    (z : ℂ) (bad : ℂ → Prop)
    (hbox : ∀ᶠ uv : ℝ × ℝ in 𝓝 (t+step,t-step), ∀ j, uv.1 ∈ B.pure j →
      uv.2 ∈ B.pure (!j) → bad (z+dir uv.1+dir uv.2)) :
    ∀ᶠ x in 𝓝 z, (∀ w, bad w → dist x w ≠ 1) → dist x (z+dir t) = 1 := by
  let p := t+step
  let q := t-step
  rw [nhds_prod_eq, eventually_prod_iff] at hbox
  obtain ⟨U,hU,V,hV,hbox⟩ := hbox
  have L : B.Gap p (!i) := G.flipFwd B
  have R : B.Gap q (!i) := G.flipBack B
  obtain ⟨Hp, hp, hL⟩ := L.left
  obtain ⟨Hq, hq, hR⟩ := R.left
  have hc (s : ℝ) : Tendsto (fun k : ℝ ↦ s-k) (𝓝 0) (𝓝 s) := by
    simpa using ((show Continuous (fun k : ℝ ↦ s-k) by fun_prop).tendsto 0)
  have hev : ∀ᶠ k : ℝ in 𝓝 0, U (p-k) ∧ V (q-k) ∧ k < Hp ∧ k < Hq ∧ k < step := by
    filter_upwards [(hc p).eventually hU, (hc q).eventually hV, gt_mem_nhds hp, gt_mem_nhds hq,
      gt_mem_nhds step_pos] with k a b c d e using ⟨a,b,c,d,e⟩
  obtain ⟨l,r,hlr,hsub⟩ := hev.exists_Ioo_subset
  obtain ⟨H,hH,hHr⟩ := exists_between hlr.2
  have hs {k : ℝ} (hk : 0 < k) (hkr : k ≤ H) := hsub ⟨hlr.1.trans hk, hkr.trans_lt hHr⟩
  have HH := hs hH le_rfl
  have hends := split_arcs t hH HH.2.2.2.2
  let end1 := z + dir p + dir (q-H)
  let end2 := z + dir (p-H) + dir q
  have hdist (u v : ℝ) : dist z (z+dir u+dir v) = ‖dir u + dir v‖ := by rw [add_assoc, dist_self_add_right]
  have e1 : dist z end1 < 1 := by rw [show end1 = _ from rfl, hdist]; exact hends.1
  have e2 : 1 < dist z end2 := by rw [show end2 = _ from rfl, hdist]; exact hends.2
  have sum0 : z+dir p+dir q=z+dir t := by rw [add_assoc, hex_sum]
  filter_upwards [((continuous_id.dist continuous_const).tendsto z).eventually_lt_const e1,
    ((continuous_id.dist continuous_const).tendsto z).eventually_const_lt e2] with x hx1 hx2
  intro havoid
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · let f (v : ℝ × ℝ) := dist x (z+dir (p-v.2)+dir v.1)
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hfreq : ∃ᶠ u in 𝓝 q, u ∈ B.pure i := by simpa using R.freq_opp B
    have hn : ∃ᶠ u in 𝓝 q, ∀ k ∈ Ioo 0 H, f (u,k) ≠ 1 := by
      apply (hfreq.and_eventually hV).mono
      rintro u ⟨hu,hu'⟩ k hk
      have hs' := hs hk.1 hk.2.le
      exact havoid _ (hbox hs'.1 hu' (!i) (hL _ hk.1 hs'.2.2.1) (by simpa using hu))
    apply no_straddle hH hf hn
    exact .inl ⟨by simpa [f,sum0] using hlt, hx2⟩
  · let f (u : ℝ × ℝ) := dist x (z+dir u.1+dir (q-u.2))
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hfreq : ∃ᶠ u in 𝓝 p, u ∈ B.pure i := by simpa using L.freq_opp B
    have hn : ∃ᶠ u in 𝓝 p, ∀ k ∈ Ioo 0 H, f (u,k) ≠ 1 := by
      apply (hfreq.and_eventually hU).mono
      rintro u ⟨hu,hu'⟩ k hk
      have hs' := hs hk.1 hk.2.le
      exact havoid _ (hbox hu' hs'.2.1 i hu (hR _ hk.1 hs'.2.2.2.1))
    apply no_straddle hH hf hn
    exact .inr ⟨by simpa [f,sum0] using hgt, hx1⟩

#print axioms no_straddle
#print axioms gap_pin
end HNTop.Triangle
