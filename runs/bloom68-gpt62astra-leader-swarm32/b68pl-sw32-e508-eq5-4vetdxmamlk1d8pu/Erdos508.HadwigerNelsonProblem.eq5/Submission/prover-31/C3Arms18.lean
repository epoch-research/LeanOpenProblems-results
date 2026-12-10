import Submission.C3Shell18

/-! # A junction with three nondegenerate monochrome-pair arms is impossible -/

open Set Function Filter Metric Topology
open scoped Topology

namespace HN.DenseC3
noncomputable section

/-- An open monochrome region has no unit edges to its closure. -/
lemma no_unit_open_closure {ι : Type*} {c : ℂ → ι} (hc : ∀ a b, dist a b = 1 → c a ≠ c b)
    {i : ι} {U : Set ℂ} (ho : IsOpen U) (hm : ∀ z ∈ U, c z = i)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ closure U) (hxy : dist x y = 1) : False := by
  have h : ∀ᶠ z in 𝓝 y, x + (z - y) ∈ U := by
    apply (show ContinuousAt (fun z : ℂ ↦ x + (z-y)) y by fun_prop).eventually_mem
    simpa using ho.mem_nhds hx
  obtain ⟨v,hv,hvu⟩ := mem_closure_iff_nhds.mp hy _ h
  apply hc (x+(v-y)) v _ ((hm _ hv).trans (hm _ hvu).symm)
  rw [dist_eq_norm] at hxy ⊢
  convert hxy using 2 <;> abel

/-- Distance from a same-hue closure point cannot strictly straddle 1 along a continuum in the closure. -/
lemma no_straddle {ι : Type*} {c : ℂ → ι} (hc : ∀ a b, dist a b = 1 → c a ≠ c b)
    {i : ι} {U : Set ℂ} (ho : IsOpen U) (hm : ∀ z ∈ U, c z = i)
    {T : Set ℂ} (hT : IsPreconnected T) (hTU : T ⊆ closure U)
    {x z y : ℂ} (hx : x ∈ T) (hz : z ∈ T) (hy : y ∈ closure U)
    (hxy : dist x y < 1) (hzy : 1 < dist z y) : False := by
  have hd : ∀ᶠ y' in 𝓝 y, dist x y' < 1 ∧ 1 < dist z y' :=
    ((continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const hxy).and
      (continuousAt_const.eventually_lt (continuous_const.dist continuous_id).continuousAt hzy)
  obtain ⟨v,⟨hvx,hvz⟩,hv⟩ := mem_closure_iff_nhds.mp hy _ hd
  obtain ⟨t,ht,he⟩ := hT.intermediate_value hx hz (f := fun t => dist t v)
    ((continuous_id.dist continuous_const).continuousOn) (show 1 ∈ Icc _ _ from ⟨hvx.le,hvz.le⟩)
  exact no_unit_open_closure hc ho hm hv (hTU ht) ((dist_comm _ _).trans he)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
/-- Three continuum arms, one per edge of a hue triangle.  `colors` gives the three
root labels; arm `T j` is in both labels other than `colors j`.  The final assumption is
`HN.binary_locally_constant` for the translated coloring; it is separate here so the
circle geometry has no dependency on the independent local four-step proof. -/
theorem no_three_arms (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i))
    (c : ℂ → Fin 5) (hc : ∀ z w : ℂ, ‖z-w‖ = 1 → c z ≠ c w)
    (hcU : ∀ i z, z ∈ U i → c z = i) (hcl : ∀ z, z ∈ closure (U (c z)))
    {x : ℂ} (colors : Fin 3 → Fin 5) (hcolors : Injective colors)
    (T : Fin 3 → Set ℂ) (hx : ∀ i, x ∈ T i) (hpre : ∀ i, IsPreconnected (T i))
    (hnon : ∀ i, (T i).Nontrivial)
    (hpair : ∀ j i, j ≠ i → T j ⊆ closure (U (colors i)))
    (hlocal : ∀ (a b : Fin 5) {p y : ℂ}, dist y p = 1 →
      (∀ᶠ q in 𝓝 p, c (x+q) ∈ ({a,b} : Set (Fin 5))) →
      (∀ᶠ q in 𝓝 y, c (x+q) ∈ ({a,b} : Set (Fin 5))) → ∃ k, ∀ᶠ q in 𝓝 p, c (x+q) = k) : False := by
  classical
  have hd : ∀ z w : ℂ, dist z w = 1 → c z ≠ c w := fun z w h ↦ hc z w (by simpa [dist_eq_norm] using h)
  have pick (i : Fin 3) : ∃ u0 : Circle, ∀ u : Circle, u ≠ u0 → ∃ z ∈ T i, dist z (x+u) ≠ 1 := by
    by_cases H : ∃ v : Circle, ∀ z ∈ T i, dist z (x+v) = 1
    · obtain ⟨v,hv⟩ := H
      refine ⟨v,fun u huv => ?_⟩
      by_contra! h
      have he := exceptional_center_subsingleton (T i) (hpre i) (hnon i) h hv
      exact huv (Circle.ext (add_left_cancel he))
    · push_neg at H
      exact ⟨1,fun u _ => H u⟩
  choose e he using pick
  let E := Finset.univ.image e
  have cardE : E.card < 6 := lt_of_le_of_lt Finset.card_image_le (show (Finset.univ : Finset (Fin 3)).card < 6 by decide)
  have rest : ∃ a b : Fin 5, ∀ j, (∀ i, j ≠ colors i) → j ∈ ({a,b} : Set (Fin 5)) := by
    have h : ∀ f : Fin 3 → Fin 5, Injective f → ∃ a b : Fin 5, ∀ j, (∀ i, j ≠ f i) → j ∈ ({a,b} : Set (Fin 5)) := by decide
    exact h colors hcolors
  obtain ⟨a,b,hab⟩ := rest
  have transHC (z w : ℂ) (he : dist z w = 1) : c (x+z) ≠ c (x+w) := by
    apply hc; simpa [dist_eq_norm] using he
  apply binary_shell_impossible (fun q => c (x+q)) transHC (a:=a) (b:=b) (hlocal a b) E cardE
  intro u hu
  have hs (j : Fin 3) := he j u (show u ≠ e j from fun eq ↦ hu (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq.symm⟩))
  choose z hz hu' using hs
  let sideAt (j : Fin 3) := decide (1 < dist (z j) (x+(u:ℂ)))
  have reps : ∀ f : Fin 3 → Bool, ∃ j k : Fin 3, j ≠ k ∧ f j = f k := by decide
  obtain ⟨j,k,hjk,hEq⟩ := reps sideAt
  have ne' (l : Fin 3) : ∀ᶠ v in 𝓝 (u:ℂ),
      (1 < dist (z l) (x+v) ↔ sideAt l = true) ∧ dist (z l) (x+v) ≠ 1 := by
    have hc' : ContinuousAt (fun v : ℂ => dist (z l) (x+v)) (u:ℂ) := by fun_prop
    rcases lt_or_gt_of_ne (hu' l) with hl | hl
    · filter_upwards [hc'.eventually_lt continuousAt_const hl] with v hv
      simp [sideAt, hl.not_gt,hv.not_gt,hv.ne]
    · filter_upwards [continuousAt_const.eventually_lt hc' hl] with v hv
      simp [sideAt,hl,hv,hv.ne']
  refine ⟨sideAt j,?_⟩
  filter_upwards [ne' j,ne' k] with v hvj hvk
  intro hside
  apply hab _
  intro t heq
  have hyes : x+v ∈ closure (U (colors t)) := heq ▸ hcl (x+v)
  have hdv : dist x (x+v) = ‖v‖ := by simp [dist_eq_norm]
  have hbad (l : Fin 3) (hlt : l ≠ t) (hjl : sideAt j = sideAt l)
      (D : (1 < dist (z l) (x+v) ↔ sideAt l = true) ∧ dist (z l) (x+v) ≠ 1) : False := by
    have N := fun {p q} (hp : p ∈ T l) (hq : q ∈ T l) => no_straddle hd (hO _) (hcU _) (hpre l) (hpair l t hlt) hp hq hyes
    cases h : sideAt j with
    | true =>
      have h0 : ‖v‖ < 1 := by simpa [side,h] using hside
      exact N (hx l) (hz l) (hdv ▸ h0) (D.1.mpr (hjl.symm.trans h))
    | false =>
      have h0 : 1 < ‖v‖ := by simpa [side,h] using hside
      have h1 := D.1.not.mpr (show sideAt l ≠ true by rw [← hjl,h]; decide)
      exact N (hz l) (hx l) (lt_of_le_of_ne (not_lt.mp h1) D.2) (hdv ▸ h0)
  by_cases h : j = t
  · exact hbad k (h ▸ hjk.symm) hEq hvk
  · exact hbad j h rfl hvj

end
end HN.DenseC3
