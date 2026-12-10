import Submission.HNSix.MatchFiber

/-! # Pure tangent rays and the side selected by a projection fiber

General lemmas for two closed subsets of the plane with a cross-hue fiber
comparison. In particular the signs selected on a pair of opposite rays
are not assumed opposite: this follows from regular closure at the center.
-/
namespace HNSix.MatchGeom
open Set Filter Metric Complex
open scoped Topology
noncomputable section

def ray (x v : ℂ) (r : ℝ) := x + r • v
@[simp] lemma ray_zero (x v : ℂ) : ray x v 0 = x := by simp [ray]
@[fun_prop] lemma continuous_ray (x v : ℂ) : Continuous (ray x v) := by unfold ray; fun_prop
lemma tendsto_ray (x v : ℂ) : Tendsto (ray x v) (𝓝 0) (𝓝 x) := by
  simpa only [ray_zero] using (continuous_ray x v).tendsto 0
lemma ray_ne {x v : ℂ} {r : ℝ} (hv : v ≠ 0) (hr : r ≠ 0) : ray x v r ≠ x := by simp [ray,hv,hr]
@[simp] lemma dot_neg_right (n v : ℂ) : dot n (-v) = -dot n v := by simp [dot]; ring
@[simp] lemma dot_perp_det (n v : ℂ) : dot n (v*I) = -det n v := by simp [dot,det]; ring

/-- Except for the center, the central fiber misses both supports. -/
lemma Compare.zero_fiber {A B : Set ℂ} {x n : ℂ} (h : Compare A B x n) (ha : x ∈ A) (hb : x ∈ B) :
    ∀ᶠ z in 𝓝 x, z ≠ x → dot n (z-x) = 0 → z ∉ A ∧ z ∉ B := by
  obtain ⟨U,ho,hx,h⟩ := h
  filter_upwards [ho.mem_nhds hx] with z hz hzx he
  have heq := sub_eq_zero.mp (dot_sub _ _ _ ▸ he)
  exact ⟨fun hza => hzx (h z hz x hx hza hb heq),fun hzb => hzx (h x hx z hz ha hzb heq.symm).symm⟩

/-- No pair contact in an open two-hue region inside the comparison neighborhood:
    a short perpendicular move would be excluded from *both* closed supports. -/
lemma Compare.no_contact {A B : Set ℂ} {x n : ℂ} (h : Compare A B x n) (hn : n ≠ 0) :
    ∀ᶠ z in 𝓝 x, z ∈ interior (A ∪ B) → ¬ (z ∈ A ∧ z ∈ B) := by
  obtain ⟨U,ho,hx,h⟩ := h
  filter_upwards [ho.mem_nhds hx] with z hz hi ⟨ha,hb⟩
  obtain ⟨r,hr,hrU,hrAB⟩ := ((tendsto_ray z (n*I)).eventually
    (inter_mem (ho.mem_nhds hz) (mem_interior_iff_mem_nhds.mp hi))).exists_gt
  have hne := ray_ne (x:=z) (mul_ne_zero hn I_ne_zero) hr.ne'
  have he : dot n (ray z (n*I) r) = dot n z := by simp only [ray,dot_add,dot_smul,dot_perp,mul_zero,add_zero]
  rcases hrAB with hA | hB
  · exact hne (h _ hrU z hz hA hb he)
  · exact hne (h z hz _ hrU ha hB he.symm).symm

/-- A whole short open half-ray belongs to `A` and misses `B`. -/
def Pure (A B : Set ℂ) (x v : ℂ) : Prop := ∀ᶠ r in 𝓝[>] (0:ℝ), ray x v r ∈ A ∧ ray x v r ∉ B

/-- Each short ray locally covered only by this pair is pure, by connectedness. -/
lemma Compare.ray_pure {A B : Set ℂ} {x n v : ℂ} (h : Compare A B x n) (hn : n ≠ 0)
    (hA : IsClosed A) (hB : IsClosed B)
    (hi : ∀ᶠ r in 𝓝[>] (0:ℝ), ray x v r ∈ interior (A ∪ B)) : Pure A B x v ∨ Pure B A x v := by
  have hsep := (tendsto_ray x v).eventually (h.no_contact hn)
  have hgood := hi.and (hsep.filter_mono nhdsWithin_le_nhds)
  obtain ⟨u,hu,hub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgood
  let S := ray x v ⁻¹' A
  let T := ray x v ⁻¹' B
  have hsub : Ioo 0 u ⊆ S ∪ T := fun r hr => show ray x v r ∈ A ∪ B from interior_subset (hub hr).1
  have hdis : Ioo 0 u ∩ (S ∩ T) = ∅ := eq_empty_iff_forall_notMem.mpr fun r ⟨hr,hAB⟩ =>
    (hub hr).2 (hub hr).1 hAB
  obtain hS | hT := isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Ioo S T
    (hA.preimage (continuous_ray _ _)) (hB.preimage (continuous_ray _ _)) hsub hdis
  · left
    filter_upwards [Ioo_mem_nhdsGT hu] with r hr using ⟨hS hr,fun hb => (hub hr).2 (hub hr).1 ⟨hS hr,hb⟩⟩
  · right
    filter_upwards [Ioo_mem_nhdsGT hu] with r hr using ⟨hT hr,fun ha => (hub hr).2 (hub hr).1 ⟨ha,hT hr⟩⟩

/-- Comparing against the unique point on the test ray at the same
    projection level excludes the other support from that whole open side. -/
lemma Compare.block_side {A B : Set ℂ} {x n v : ℂ} (h : Compare A B x n) (hv : dot n v ≠ 0)
    (hP : Pure A B x v) : ∀ᶠ z in 𝓝 x, 0 < dot n (z-x)/dot n v → z ∉ B := by
  obtain ⟨U,ho,hx,h⟩ := h
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
  let f := fun z : ℂ => dot n (z-x)/dot n v
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hf : f x = 0 := by simp [f,dot]
  have hsmall := (continuous_ray x v).comp hc |>.tendsto x
  simp only [Function.comp_apply,hf,ray_zero] at hsmall
  filter_upwards [hsmall.eventually (ho.mem_nhds hx),ho.mem_nhds hx,
    hc.continuousAt.eventually_lt (g:=fun _ => δ) continuousAt_const (hf ▸ hδ)] with z h₁ h₂ h₃ hz hB
  have hr := hs (show f z ∈ Ioo 0 δ from ⟨hz,h₃⟩)
  have he : dot n (ray x v (f z)) = dot n z := by
    simp only [ray,dot_add,dot_smul,f,dot_sub,div_mul_cancel₀ _ hv,add_sub_cancel]
  have heq : ray x v (f z) = z := h _ h₁ z h₂ hr.1 hB he
  exact hr.2 (Eq.mpr (congrArg B heq) hB)

lemma frequent_noncenter {S : Set ℂ} {x : ℂ} (hx : x ∈ closure (interior S)) :
    ∃ᶠ z in 𝓝 x, z ∈ S ∧ z ≠ x := by
  apply mem_closure_iff_frequently.mp
  have hh := (dense_compl_singleton x).open_subset_closure_inter (s:=({x}ᶜ : Set ℂ)) (t:=interior S) isOpen_interior
  have hm : interior S ∩ ({x}ᶜ : Set ℂ) ⊆ {z | z ∈ S ∧ z ≠ x} := fun _ hz => ⟨interior_subset hz.1,hz.2⟩
  exact closure_minimal (hh.trans (closure_mono hm)) isClosed_closure hx

/-- Opposite rays cannot both be exclusively `A`: all possible sites
    of `B` near `x` would then lie on the zero fiber, which contains only `x`. -/
lemma Compare.not_both_rays {A B : Set ℂ} {x n v : ℂ} (h : Compare A B x n) (hv : dot n v ≠ 0)
    (hx : x ∈ A) (hb : x ∈ closure (interior B)) (hB : IsClosed B) (hp : Pure A B x v) : ¬Pure A B x (-v) := by
  intro hm
  obtain ⟨z,⟨hz,hne⟩,h₁,h₂,h₃⟩ := ((frequent_noncenter hb).and_eventually ((h.block_side hv hp).and
    ((h.block_side (by simpa using hv) hm).and (h.zero_fiber hx (closure_minimal interior_subset hB hb))))).exists
  by_cases h0 : dot n (z-x) = 0
  · exact (h₃ hne h0).2 hz
  · rcases lt_or_gt_of_ne (div_ne_zero h0 hv) with hlt | hgt
    · exact h₂ (by simpa only [dot_neg_right,div_neg,neg_pos] using hlt) hz
    · exact h₁ hgt hz

/-- The two possible ray labels on opposite tests are necessarily complementary. -/
lemma Compare.opposite_tests {A B : Set ℂ} {x n v : ℂ} (h : Compare A B x n) (hn : n ≠ 0)
    (hv : dot n v ≠ 0) (hA : IsClosed A) (hB : IsClosed B)
    (ha : x ∈ closure (interior A)) (hb : x ∈ closure (interior B))
    (h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), ray x v r ∈ interior (A ∪ B))
    (h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), ray x (-v) r ∈ interior (A ∪ B)) :
    (Pure A B x v ∧ Pure B A x (-v)) ∨ (Pure B A x v ∧ Pure A B x (-v)) := by
  rcases h.ray_pure hn hA hB h₁ with hp | hp <;> rcases h.ray_pure hn hA hB h₂ with hm | hm
  · exact (h.not_both_rays hv (closure_minimal interior_subset hA ha) hb hB hp hm).elim
  · exact Or.inl ⟨hp,hm⟩
  · exact Or.inr ⟨hp,hm⟩
  · exact (h.symm.not_both_rays hv (closure_minimal interior_subset hB hb) ha hA hp hm).elim

/-- A complementary pair of opposite test rays fixes a halfplane
    orientation for *every* comparison with positive projection on that ray. -/
lemma Compare.split {A B : Set ℂ} {x n v : ℂ} (h : Compare A B x n) (hv : 0 < dot n v)
    (ha : x ∈ A) (hb : x ∈ B) (hp : Pure A B x v) (hm : Pure B A x (-v)) : ∀ᶠ z in 𝓝 x, z ≠ x →
    (z ∈ A → 0 < dot n (z-x)) ∧ (z ∈ B → dot n (z-x) < 0) := by
  filter_upwards [h.block_side hv.ne' hp,h.symm.block_side (by simpa using hv.ne') hm,h.zero_fiber ha hb] with z h₁ h₂ h₃ hne
  rcases lt_trichotomy (dot n (z-x)) 0 with hlt | he | hgt
  · exact ⟨fun hz => (h₂ (div_pos_of_neg_of_neg hlt (by simp [hv])) hz).elim,fun _ => hlt⟩
  · obtain ⟨hnA,hnB⟩ := h₃ hne he
    exact ⟨fun hz => (hnA hz).elim,fun hz => (hnB hz).elim⟩
  · exact ⟨fun _ => hgt,fun hz => (h₁ (div_pos hgt hv) hz).elim⟩

end
end HNSix.MatchGeom
