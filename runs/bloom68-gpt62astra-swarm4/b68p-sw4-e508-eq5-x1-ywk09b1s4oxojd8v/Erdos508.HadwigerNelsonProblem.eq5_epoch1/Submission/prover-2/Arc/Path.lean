import Mathlib

/-!
# Crossing a sphere with a continuous path in one closure label

Neither the open label `O` nor its closure is assumed convex or connected.
It is the *parameter set of the path* which is preconnected.
-/

open Set Filter
open scoped Topology

namespace Arc

variable {E : Type*} [SeminormedAddCommGroup E]

/-- No two points of the set are a unit distance apart. -/
def UnitIndependent (O : Set E) : Prop :=
  ∀ ⦃p⦄, p ∈ O → ∀ ⦃q⦄, q ∈ O → dist p q ≠ 1

/-- One endpoint can be replaced by a closure point, as long as the other
is in the open label itself. Translate both endpoints by the same small vector. -/
theorem UnitIndependent.ne_one_of_mem_of_mem_closure {O : Set E}
    (h : UnitIndependent O) (ho : IsOpen O) {p q : E} (hp : p ∈ O) (hq : q ∈ closure O) :
    dist p q ≠ 1 := by
  have hn : (fun w : E => (p-q)+w) ⁻¹' O ∈ 𝓝 q :=
    ((continuous_const.add continuous_id).isOpen_preimage O ho).mem_nhds
      (by change (p-q)+q ∈ O; simpa using hp)
  obtain ⟨w, hw, hpw⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually hn).exists
  exact fun e => h hpw hw (by simpa only [dist_eq_norm, add_sub_cancel_right] using e)

/-- A continuous path in `closure O` on a preconnected parameter set cannot
have points strictly on opposite sides of the unit sphere about `y ∈ closure O`.
Equality at a point on its own is *not* excluded. -/
theorem UnitIndependent.not_cross_path {O : Set E} (h : UnitIndependent O) (ho : IsOpen O)
    {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsPreconnected s)
    {f : T → E} (hf : ContinuousOn f s) (hfs : MapsTo f s (closure O))
    {y : E} (hy : y ∈ closure O) {a b : T} (ha : a ∈ s) (hb : b ∈ s)
    (hlt : dist (f a) y < 1) (hgt : 1 < dist (f b) y) : False := by
  have hlo : {w : E | dist (f a) w < 1} ∈ 𝓝 y :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).mem_nhds hlt
  have hhi : {w : E | 1 < dist (f b) w} ∈ 𝓝 y :=
    (isOpen_lt continuous_const (continuous_const.dist continuous_id)).mem_nhds hgt
  obtain ⟨w, hw, hw₁, hw₂⟩ :=
    ((mem_closure_iff_frequently.mp hy).and_eventually (inter_mem hlo hhi)).exists
  have hfd : ContinuousOn (fun u => dist (f u) w) s :=
    (continuous_id.dist continuous_const).comp_continuousOn hf
  obtain ⟨v, hv, he⟩ := hs.intermediate_value ha hb hfd
    (show (1 : ℝ) ∈ Icc (dist (f a) w) (dist (f b) w) from ⟨le_of_lt hw₁, le_of_lt hw₂⟩)
  exact h.ne_one_of_mem_of_mem_closure ho hw (hfs hv) ((dist_comm _ _).trans he)

/-- Equivalent weak one-sided formulation, including a path tangent to the sphere. -/
theorem UnitIndependent.path_oneSided {O : Set E} (h : UnitIndependent O) (ho : IsOpen O)
    {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsPreconnected s)
    {f : T → E} (hf : ContinuousOn f s) (hfs : MapsTo f s (closure O))
    {y : E} (hy : y ∈ closure O) :
    (∀ u ∈ s, dist (f u) y ≤ 1) ∨ (∀ u ∈ s, 1 ≤ dist (f u) y) := by
  by_cases h₁ : ∀ u ∈ s, dist (f u) y ≤ 1
  · exact Or.inl h₁
  · push Not at h₁
    obtain ⟨b, hb, hgt⟩ := h₁
    exact Or.inr fun a ha => le_of_not_gt fun hlt => h.not_cross_path ho hs hf hfs hy ha hb hlt hgt

end Arc
