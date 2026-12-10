import Submission.Arc.Palette

/-! # Singleton closure palettes near a unit neighbor

An auxiliary criterion for the central palette and the root ring in f-37/f-38.
The singleton condition is about *all ambient closure labels*. It applies to
an angular singleton at a regular orientation by `Sample.agrees`.
-/

open Set Filter
open scoped Topology

namespace Arc

/-- The interior of a closure label still has no unit neighbor in the closure.
(We do not assert that the interior of the closure equals the original open set.) -/
theorem UnitIndependent.ne_one_of_interior_closure {O : Set ℂ} (h : UnitIndependent O)
    (ho : IsOpen O) {p q : ℂ} (hp : p ∈ interior (closure O)) (hq : q ∈ closure O) :
    dist p q ≠ 1 := by
  have hn : (fun w : ℂ => (p-q)+w) ⁻¹' interior (closure O) ∈ 𝓝 q :=
    ((continuous_const.add continuous_id).isOpen_preimage _ isOpen_interior).mem_nhds
      (by change (p-q)+q ∈ interior (closure O); simpa using hp)
  obtain ⟨w, hw, hpw⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually hn).exists
  have hh := h.ne_one_of_mem_of_mem_closure ho hw (interior_subset (s := closure O) hpw)
  rw [dist_comm] at hh
  simpa only [dist_eq_norm, add_sub_cancel_right] using hh

namespace Coloring

variable {ι : Type*} [Finite ι] (C : Coloring ι)

/-- With only one possible label at a point, that same closure covers a whole
*planar* neighborhood: all the other finitely many closed labels are absent. -/
theorem mem_interior_of_singleton {p : ℂ} {i : ι} (hs : C.paletteAt p = {i}) :
    p ∈ interior (C.F i) := by
  have hN : ∀ᶠ w in 𝓝 p, ∀ j, j ≠ i → w ∉ C.F j := by
    apply eventually_all.mpr
    intro j
    by_cases he : j = i
    · exact Eventually.of_forall fun _ hji => (hji he).elim
    · have hp : p ∉ C.F j := fun hj => he ((Set.eq_singleton_iff_unique_mem.mp hs).2 j hj)
      exact eventually_of_mem ((isClosed_closure (s := C.O j)).isOpen_compl.mem_nhds hp)
        fun _ hw _ => hw
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hN] with w hw
  obtain ⟨j, hj⟩ := C.paletteAt_nonempty w
  by_cases he : j = i
  · exact he ▸ hj
  · exact (hw j he hj).elim

/-- Any singleton closure label at a unit neighbor is absent from the centre's palette. -/
theorem singleton_excludes_unit_neighbor {p q : ℂ} {i : ι} (hs : C.paletteAt p = {i})
    (hd : dist p q = 1) : i ∉ C.paletteAt q := fun hq =>
  (C.independent i).ne_one_of_interior_closure (C.isOpen i) (C.mem_interior_of_singleton hs) hq hd

/-- If all labels meet at `c`, every point of the unit circle has two distinct
closure labels. At regular angles this is exactly the f-38 richness clause. -/
theorem rich_of_full_center {c p : ℂ} (hc : C.paletteAt c = univ) (hpc : dist p c = 1) :
    ∃ i j, i ≠ j ∧ i ∈ C.paletteAt p ∧ j ∈ C.paletteAt p := by
  obtain ⟨i, hi⟩ := C.paletteAt_nonempty p
  by_contra! h
  have hs : C.paletteAt p = {i} := Set.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj =>
    by_contra fun hne => h j i hne hj hi⟩
  have hn := C.singleton_excludes_unit_neighbor hs hpc
  rw [hc] at hn
  exact hn (mem_univ i)

end Coloring
end Arc
