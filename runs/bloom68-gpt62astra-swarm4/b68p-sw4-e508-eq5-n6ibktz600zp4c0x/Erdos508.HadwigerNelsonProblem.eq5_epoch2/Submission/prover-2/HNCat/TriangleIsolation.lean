import Submission.HNCat.TriangleTrace
import Submission.HNCat.ParentsDrift
import Submission.HNCat.OrbitDrift

/-!
# Local finiteness of the centers of one link-triangle type

This is the glue between the virtual bit construction, the parent maps and
the fixed-point obstruction. The regular set at the first center (hence the
drift tolerance) is fixed before choosing a nearby center. Only the ordered
spare *digits*, not the regular sets, are shared by the two centers.
-/

namespace HNCat

open Set Filter
open scoped Topology

/-- Nonzero sufficiently small displacements cannot lead to the same triangle type. -/
theorem eventually_triangleAt_add_eq_zero {M : OpenModel} (H : TraceGeometry M)
    {o : ℂ} {i j k : Digit} (C : TriangleAt M o i j k) :
    ∀ᶠ h in 𝓝 (0 : ℂ), TriangleAt M (o + h) i j k → h = 0 := by
  obtain ⟨l, m, P⟩ := exists_triangleSpares C.1.1 C.2.1.1 C.2.2.1
  obtain ⟨T⟩ := exists_triangleTrace H C P
  obtain ⟨ε, hε, block⟩ :=
    exists_orbitDrift_tolerance isClosed_closure isClosed_closure T.dense_opposite_closures
  filter_upwards [eventually_parent_transport ε hε] with h hh C'
  obtain ⟨S⟩ := exists_triangleTrace H C' P
  obtain ⟨f, g, hf, hg, hsum, hstep, hpull, hn, hfix⟩ := hh
  have maps := T.mapsTo_closure_B H S hf hg hsum hpull hn
  exact block h f hf hstep (maps false) (maps true) hfix

/-- The discreteness premise in `HNCat.Seams.exists_triangle_seams`. -/
theorem isDiscrete_triangleAt {M : OpenModel} (H : TraceGeometry M) (i j k : Digit) :
    IsDiscrete {o : ℂ | TriangleAt M o i j k} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro o C
  have ht : Tendsto (fun z : ℂ => z - o) (𝓝 o) (𝓝 0) := by
    simpa only [sub_self] using
      (show Continuous (fun z : ℂ => z - o) from continuous_id.sub continuous_const).tendsto o
  have he : ∀ᶠ z in 𝓝 o, TriangleAt M z i j k → z = o := by
    filter_upwards [ht.eventually (eventually_triangleAt_add_eq_zero H C)] with z hz Cz
    exact sub_eq_zero.mp (hz (by simpa using Cz))
  obtain ⟨U, hu, ho, hU⟩ := mem_nhds_iff.mp he
  refine ⟨U, ho, Set.Subset.antisymm (fun z hz => hu hz.1 hz.2) ?_⟩
  exact singleton_subset_iff.mpr ⟨hU, C⟩

/-- Closedness uses the definition of `Link`, not the virtual-bit argument. -/
theorem isClosed_triangleAt (M : OpenModel) (i j k : Digit) :
    IsClosed {o : ℂ | TriangleAt M o i j k} := by
  have edge (a b : Digit) : IsClosed {o : ℂ | Link M o a b} := by
    by_cases h : a = b
    · simp [Link, h]
    · simp [Link, h]
  exact (edge i j).inter ((edge j k).inter (edge k i))

/-- In particular every compact window contains only finitely many centers of a fixed type. -/
theorem finite_triangleAt_in_compact {M : OpenModel} (H : TraceGeometry M)
    (i j k : Digit) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {o : ℂ | TriangleAt M o i j k}).Finite :=
  (hK.inter_right (isClosed_triangleAt M i j k)).finite ((isDiscrete_triangleAt H i j k).mono inter_subset_right)

end HNCat
