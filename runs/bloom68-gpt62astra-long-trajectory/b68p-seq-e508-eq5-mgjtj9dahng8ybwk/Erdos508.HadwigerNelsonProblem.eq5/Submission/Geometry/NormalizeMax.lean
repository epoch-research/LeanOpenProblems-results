import Submission.Geometry.Trace

/-! # Maximal open independent masks

Maximality is imposed on the five opens *individually*. It puts no
restriction on the overlap between different names. The unit rim of any
point outside a maximal mask hits its closure.
-/

namespace Erdos508.Geometry
open Set Filter Topology
open scoped Pointwise

/-- No unit edge has both endpoints in this set. -/
def UnitIndependent (V : Set ℂ) : Prop := ∀ x ∈ V, ∀ y ∈ V, dist x y ≠ 1

/-- Each open color is inclusion-maximal among open independent sets. -/
def Cover.MaximalOpens (M : Cover) : Prop :=
  ∀ i, Maximal (fun V : Set ℂ => IsOpen V ∧ UnitIndependent V) (M.U i)

/-- Enlarge all five names by taking unions along chains separately for each name. -/
theorem Cover.exists_maximal_enlargement (C : Cover) :
    ∃ M : Cover, (∀ i, C.U i ⊆ M.U i) ∧ M.MaximalOpens := by
  let P := fun V : Set ℂ => IsOpen V ∧ UnitIndependent V
  have enlarge (i : Fin 5) : ∃ V, C.U i ⊆ V ∧ Maximal P V := by
    apply zorn_subset_nonempty {V | P V} _ (C.U i) ⟨C.opened i, C.indep i⟩
    intro A hA hchain _
    refine ⟨⋃₀ A, ⟨isOpen_sUnion fun V hV => (hA hV).1, ?_⟩, fun _ => subset_sUnion_of_mem⟩
    rintro x ⟨V, hV, hx⟩ y ⟨W, hW, hy⟩
    rcases hchain.total hV hW with h | h
    · exact (hA hW).2 x (h hx) y hy
    · exact (hA hV).2 x hx y (h hy)
  choose V hle hmax using enlarge
  let M : Cover := {
    U := V
    opened := fun i => (hmax i).prop.1
    indep := fun i => (hmax i).prop.2
    covers := fun x => (C.covers x).imp fun i hx => closure_mono (hle i) hx }
  exact ⟨M, hle, hmax⟩

private theorem mem_unitSum_iff {K : Set ℂ} {x : ℂ} :
    x ∈ K + Metric.sphere 0 1 ↔ ∃ y ∈ K, dist x y = 1 := by
  constructor
  · rintro ⟨y, hy, v, hv, rfl⟩
    exact ⟨y, hy, by simpa [dist_eq_norm] using mem_sphere_zero_iff_norm.mp hv⟩
  · rintro ⟨y, hy, hd⟩
    exact mem_add.mpr ⟨y, hy, x-y, mem_sphere_zero_iff_norm.mpr (dist_eq_norm x y ▸ hd), by abel⟩

/-- The unit shadow of the closure is closed. Off that shadow one can add a
small open patch, hence every such point is already in the maximal open. -/
theorem Cover.MaximalOpens.eq_compl_unitSum {M : Cover} (hm : M.MaximalOpens) (i : Fin 5) :
    M.U i = (M.F i + Metric.sphere 0 1)ᶜ := by
  apply Subset.antisymm
  · intro x hx h
    obtain ⟨y, hy, hd⟩ := mem_unitSum_iff.mp h
    exact M.no_open_closure hx hy hd
  · intro x hx
    let B := (M.F i + Metric.sphere 0 1)ᶜ ∩ Metric.ball x (1/2)
    have hB : IsOpen B :=
      (isClosed_closure.add_right_of_isCompact (isCompact_sphere (0 : ℂ) 1)).isOpen_compl.inter
        Metric.isOpen_ball
    have hcross {y z : ℂ} (hy : y ∈ B) (hz : z ∈ M.U i) : dist y z ≠ 1 := fun e =>
      hy.1 (mem_unitSum_iff.mpr ⟨z, subset_closure hz, e⟩)
    have hind : UnitIndependent (M.U i ∪ B) := by
      rintro y (hy | hy) z (hz | hz)
      · exact M.indep i y hy z hz
      · rw [dist_comm]; exact hcross hz hy
      · exact hcross hy hz
      · exact ne_of_lt ((dist_triangle_right y z x).trans_lt (by
          have := Metric.mem_ball.mp hy.2; have := Metric.mem_ball.mp hz.2; linarith))
    rw [(hm i).eq_of_subset ⟨(M.opened i).union hB, hind⟩ subset_union_left]
    exact Or.inr ⟨hx, Metric.mem_ball_self (by norm_num)⟩

/-- A point outside a maximal open has an actual unit neighbor in its closure. -/
theorem Cover.MaximalOpens.rim_neighbor {M : Cover} (hm : M.MaximalOpens) {i : Fin 5} {x : ℂ}
    (hx : x ∉ M.U i) : ∃ v : ℂ, ‖v‖ = 1 ∧ x+v ∈ M.F i := by
  rw [hm.eq_compl_unitSum i, notMem_compl_iff] at hx
  obtain ⟨y, hy, hd⟩ := mem_unitSum_iff.mp hx
  exact ⟨y-x, by rwa [← dist_eq_norm, dist_comm], by simpa using hy⟩

/-- Maximal open independent masks are regular open. -/
theorem Cover.MaximalOpens.eq_interior {M : Cover} (hm : M.MaximalOpens) (i : Fin 5) :
    M.U i = interior (M.F i) := by
  apply Subset.antisymm (interior_maximal subset_closure (M.opened i))
  intro x hx
  by_contra hn
  obtain ⟨v, hv, hy⟩ := hm.rim_neighbor hn
  have hnear : ∀ᶠ z in 𝓝 (x+v), z-v ∈ interior (M.F i) := by
    apply Filter.Tendsto.eventually _ (isOpen_interior.mem_nhds hx)
    simpa using ((show Continuous (fun z : ℂ => z-v) by fun_prop).continuousAt (x := x+v)).tendsto
  obtain ⟨z, hz, hz'⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually hnear).exists
  exact M.no_open_closure hz (interior_subset hz') (by simpa [dist_eq_norm] using hv)

end Erdos508.Geometry
