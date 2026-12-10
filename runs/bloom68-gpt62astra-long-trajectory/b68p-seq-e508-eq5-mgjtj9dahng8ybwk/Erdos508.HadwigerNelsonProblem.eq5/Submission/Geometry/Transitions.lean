import Submission.Geometry.TransitionRules
import Submission.Geometry.TransitionBoundary
import Submission.Tables.Fourfold

/-! # Fourfold word transitions on the circle of turns

`Cover.alternates_of_occurs` applies to each individual occurring word.
The opposite-phase transition used in the last sweep, in contrast, is only
asserted for *some* pair of word domains. All table entries in both sweeps
are actual lists obtained by `Cover.rules_of_cluster`.
-/

namespace Erdos508.Geometry
open Set Filter Topology

/-- A word on a regular hexagon is different from its shift. Thus the
partition into this word and all other words has a genuine boundary. -/
theorem Cover.exists_distinct_boundary (C : Cover) (hs : C.Shadows) {x : ℂ} {W : Tables.Word}
    (hw : C.Occurs x W) : ∃ (s : Circle) (D : Tables.Word), D ≠ W ∧
      s ∈ closure (C.poseDomain x W) ∧ s ∈ closure (C.poseDomain x D) := by
  have hne : (fun k => W (k+1)) ≠ W := by
    obtain ⟨u, hu, rfl⟩ := hw
    intro he
    obtain ⟨i, hi⟩ := C.nonempty (x + (Flower.dir u 0 : ℂ))
    have hm : i ∈ C.word x u 0 := hi
    exact Finset.disjoint_left.mp (Cover.word_adjacent hs hu 0) hm ((congrFun he 0).symm ▸ hm)
  obtain ⟨s, _, D, rfl, hd, h₀, h₁⟩ := C.exists_word_boundary x (· = W)
    ⟨W, hw, rfl⟩ ⟨_, Cover.occurs_shift hw, hne⟩
  exact ⟨s, D, hd, h₀, h₁⟩

/-- First sweep: the exterior bit alternates at every regular word that
actually occurs at the fourfold center. -/
theorem Cover.alternates_of_occurs (C : Cover) (hsmall : C.Small) (hop : C.Opposite) (hs : C.Shadows)
    (nofive : ∀ y, (C.L y).card ≤ 4) (hr : C.ReturnFilter) {x : ℂ} (hx : (C.L x).card = 4)
    {e : Fin 5} (he : e ∉ C.L x) {W : Tables.Word} (hw : C.Occurs x W) : Tables.Alternates e W := by
  obtain ⟨s, D, hd, h₀, h₁⟩ := C.exists_distinct_boundary hs hw
  obtain ⟨_, rules⟩ := Cover.rules_of_cluster hsmall hop hs nofive hr hx h₀ h₁
  exact rules.alternates he hd

/-- Once exterior membership alternates, the two phase domains both occur
(a sixth-turn exchanges them). Some two words of opposite phase cluster
at a common turn. Neither word is prescribed. -/
theorem Cover.exists_phase_boundary (C : Cover) (x : ℂ) (e : Fin 5)
    (alt : ∀ W, C.Occurs x W → Tables.Alternates e W) :
    ∃ (s : Circle) (W D : Tables.Word), e ∈ W 0 ∧ e ∉ D 0 ∧
      s ∈ closure (C.poseDomain x W) ∧ s ∈ closure (C.poseDomain x D) := by
  obtain ⟨u, hu⟩ := (frequently_of_residual 1 (C.eventually_good x)).exists
  let W := C.word x u
  let D : Tables.Word := fun k => W (k+1)
  have hw : C.Occurs x W := ⟨u, hu, rfl⟩
  have hd : C.Occurs x D := Cover.occurs_shift hw
  have step : e ∈ D 0 ↔ e ∉ W 0 := alt W hw 0
  have sides : (∃ V, C.Occurs x V ∧ e ∈ V 0) ∧ (∃ V, C.Occurs x V ∧ e ∉ V 0) := by
    by_cases h : e ∈ W 0
    · exact ⟨⟨W, hw, h⟩, ⟨D, hd, fun h' => step.mp h' h⟩⟩
    · exact ⟨⟨D, hd, step.mpr h⟩, ⟨W, hw, h⟩⟩
  exact C.exists_word_boundary x (fun V => e ∈ V 0) sides.1 sides.2

/-- Last sweep: some *occurring* word repeats its internal pair at three
alternate slots. This conclusion uses the phase boundary and the finite
rules only; it does not assume the geometric exclusion of a repeated pair. -/
theorem Cover.exists_occurs_repeated (C : Cover) (hsmall : C.Small) (hop : C.Opposite) (hs : C.Shadows)
    (nofive : ∀ y, (C.L y).card ≤ 4) (hr : C.ReturnFilter) {x : ℂ} (hx : (C.L x).card = 4)
    {e : Fin 5} (he : e ∉ C.L x) : ∃ W, C.Occurs x W ∧ Tables.Repeated e W := by
  obtain ⟨s, W, D, hw, hd, h₀, h₁⟩ := C.exists_phase_boundary x e fun _ =>
    C.alternates_of_occurs hsmall hop hs nofive hr hx he
  obtain ⟨_, rules⟩ := Cover.rules_of_cluster hsmall hop hs nofive hr hx h₀ h₁
  rcases rules.repeated_of_phase_at he 0 (iff_of_false hd (not_not_intro hw)) with h | h
  · exact ⟨W, (mem_closure_iff_frequently.mp h₀).exists, h⟩
  · exact ⟨D, (mem_closure_iff_frequently.mp h₁).exists, h⟩

end Erdos508.Geometry
