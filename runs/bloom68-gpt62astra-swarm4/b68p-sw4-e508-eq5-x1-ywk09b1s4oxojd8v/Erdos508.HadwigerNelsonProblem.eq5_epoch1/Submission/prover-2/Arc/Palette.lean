import Submission.Arc.Path
import Submission.Arc.Rotation

/-!
# Angular closure palettes

We take the closure in the ambient plane *before* restricting to a circle.
An arc label means that a whole angular neighborhood maps into this closure.
It does not require even a single point of the open label on the circle.
-/

open Set Filter
open scoped Topology

namespace Arc

/-- A fixed closure-label arc excludes this label at a transverse unit neighbor.
There is no common-arc assumption about the second endpoint. -/
theorem UnitIndependent.exclude_of_arc {O : Set ℂ} (h : UnitIndependent O) (ho : IsOpen O)
    {c x y : ℂ} {t : ℝ} (hxy : dist x y = 1) (hd : radialDet x y ≠ 0)
    (hx : t ∈ interior (position c x ⁻¹' closure O)) : position c y t ∉ closure O := by
  intro hy
  obtain ⟨l, r, ht, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨⟨a, ha, hlt⟩, b, hb, hgt⟩ := transverse_crosses hxy hd c t (Ioo_mem_nhds ht.1 ht.2)
  exact h.not_cross_path ho isPreconnected_Ioo (continuous_position c x).continuousOn hs hy
    ha hb hlt hgt

/-- The hypotheses needed of a dense-open coloring. Pairwise disjointness of
the open classes is not needed for these lemmas, so overlap is allowed. -/
structure Coloring (ι : Type*) where
  O : ι → Set ℂ
  isOpen : ∀ i, IsOpen (O i)
  independent : ∀ i, UnitIndependent (O i)
  dense_union : Dense (⋃ i, O i)

abbrev FiveColoring := Coloring (Fin 5)

/-- The geometric part of the finite list CSP, independent of the representation
of vertices. `v j` is the displacement of site `j` from the rotation centre. -/
structure ListAssignment {ι V : Type*} (v : V → ℂ) (L : V → Set ι) : Prop where
  covers : ∀ j, (L j).Nonempty
  separated : ∀ j k, dist (v j) (v k) = 1 → radialDet (v j) (v k) ≠ 0 → Disjoint (L j) (L k)

namespace Coloring

variable {ι V : Type*} (C : Coloring ι)

def F (i : ι) : Set ℂ := closure (C.O i)

def paletteAt (p : ℂ) : Set ι := {i | p ∈ C.F i}

/-- Closed angular trace, not `closure (position c z ⁻¹' C.O i)`. -/
def trace (c z : ℂ) (i : ι) : Set ℝ := position c z ⁻¹' C.F i

theorem isClosed_trace (c z : ℂ) (i : ι) : IsClosed (C.trace c z i) :=
  isClosed_closure.preimage (continuous_position c z)

/-- List of labels supported by a whole (possibly very short) arc about `t`. -/
def arcPalette (c z : ℂ) (t : ℝ) : Set ι := {i | t ∈ interior (C.trace c z i)}

theorem mem_arcPalette_iff {c z : ℂ} {t : ℝ} {i : ι} :
    i ∈ C.arcPalette c z t ↔ ∃ l r, t ∈ Ioo l r ∧ ∀ s ∈ Ioo l r, position c z s ∈ C.F i :=
  mem_interior_iff_mem_nhds.trans mem_nhds_iff_exists_Ioo_subset

/-- The witnesses in `O i` may approach an arc point from *any planar direction*. -/
theorem mem_arcPalette_iff_approx {c z : ℂ} {t : ℝ} {i : ι} :
    i ∈ C.arcPalette c z t ↔ ∃ l r, t ∈ Ioo l r ∧
      ∀ s ∈ Ioo l r, ∀ ε > 0, ∃ p ∈ C.O i, dist (position c z s) p < ε := by
  simp only [mem_arcPalette_iff, F, Metric.mem_closure_iff]

theorem arcPalette_subset (c z : ℂ) (t : ℝ) : C.arcPalette c z t ⊆ C.paletteAt (position c z t) :=
  fun i hi => interior_subset (s := C.trace c z i) hi

/-- For disjointness of two *arc lists*, genericity is unnecessary. In fact
only the first endpoint needs an arc; the second list can be the full point list. -/
theorem disjoint_arc_point {x y : ℂ} (hxy : dist x y = 1) (hd : radialDet x y ≠ 0)
    (c : ℂ) (t : ℝ) : Disjoint (C.arcPalette c x t) (C.paletteAt (position c y t)) :=
  Set.disjoint_left.mpr fun {i} hi => (C.independent i).exclude_of_arc (C.isOpen i) hxy hd hi

theorem disjoint_arcs {x y : ℂ} (hxy : dist x y = 1) (hd : radialDet x y ≠ 0)
    (c : ℂ) (t : ℝ) : Disjoint (C.arcPalette c x t) (C.arcPalette c y t) :=
  (C.disjoint_arc_point hxy hd c t).mono_right (C.arcPalette_subset c y t)

/-- Every *point* has a label, including on a circle omitted by all open classes. -/
theorem paletteAt_nonempty [Finite ι] (p : ℂ) : (C.paletteAt p).Nonempty := by
  have h : p ∈ closure (⋃ i, C.O i) := C.dense_union p
  rw [closure_iUnion_of_finite] at h
  exact mem_iUnion.mp h

/-- Remove the boundaries on the **angle line** for the chosen vertex family. -/
def regularAngles (c : ℂ) (v : V → ℂ) : Set ℝ := ⋂ j, ⋂ i, (frontier (C.trace c (v j) i))ᶜ

theorem mem_regularAngles {c : ℂ} {v : V → ℂ} {t : ℝ} :
    t ∈ C.regularAngles c v ↔ ∀ j i, t ∉ frontier (C.trace c (v j) i) := by
  simp only [regularAngles, mem_iInter, mem_compl_iff]

theorem isOpen_regularAngles [Finite ι] [Finite V] (c : ℂ) (v : V → ℂ) :
    IsOpen (C.regularAngles c v) :=
  isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isClosed_frontier.isOpen_compl

theorem dense_regularAngles [Finite ι] [Finite V] (c : ℂ) (v : V → ℂ) :
    Dense (C.regularAngles c v) := by
  apply dense_iInter_of_isOpen (fun _ => isOpen_iInter_of_finite fun _ => isClosed_frontier.isOpen_compl)
  intro j
  apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
  intro i
  exact interior_eq_empty_iff_dense_compl.mp (interior_frontier (C.isClosed_trace c (v j) i))

/-- Point and arc palettes agree for each of the specified sites at a common regular angle. -/
theorem arcPalette_eq_at_regular {c : ℂ} {v : V → ℂ} {t : ℝ} (ht : t ∈ C.regularAngles c v) (j : V) :
    C.arcPalette c (v j) t = C.paletteAt (position c (v j) t) := by
  apply subset_antisymm (C.arcPalette_subset ..)
  intro i hi
  exact (mem_interior_iff_notMem_frontier (s := C.trace c (v j) i) hi).mpr
    (C.mem_regularAngles.mp ht j i)

/-- *One* neighborhood works for all sites and all colors, and their entire
closure lists (not just chosen witnesses) are constant there. -/
theorem eventually_palettes_eq [Finite ι] [Finite V] {c : ℂ} {v : V → ℂ} {t : ℝ}
    (ht : t ∈ C.regularAngles c v) : ∀ᶠ u in 𝓝 t, ∀ j,
      C.paletteAt (position c (v j) u) = C.paletteAt (position c (v j) t) := by
  apply eventually_all.mpr
  intro j
  suffices H : ∀ᶠ u in 𝓝 t, ∀ i, u ∈ C.trace c (v j) i ↔ t ∈ C.trace c (v j) i from
    H.mono fun _ h => Set.ext h
  apply eventually_all.mpr
  intro i
  by_cases hi : t ∈ C.trace c (v j) i
  · have hN := mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier hi).mpr
      (C.mem_regularAngles.mp ht j i))
    exact eventually_of_mem hN fun _ hu => iff_of_true hu hi
  · have hN := (C.isClosed_trace c (v j) i).isOpen_compl.mem_nhds hi
    exact eventually_of_mem hN fun _ hu => iff_of_false hu hi

/-- Stable interface for a finite configuration at **one** common angle `t`. -/
structure Sample (c : ℂ) (v : V → ℂ) (t : ℝ) : Prop where
  regular : t ∈ C.regularAngles c v
  agrees : ∀ j, C.arcPalette c (v j) t = C.paletteAt (position c (v j) t)
  locally_constant : ∀ᶠ u in 𝓝 t, ∀ j, C.paletteAt (position c (v j) u) = C.paletteAt (position c (v j) t)
  lists : ListAssignment v (fun j => C.paletteAt (position c (v j) t))

theorem Sample.arcLists {C : Coloring ι} {c : ℂ} {v : V → ℂ} {t : ℝ} (S : C.Sample c v t) :
    ListAssignment v (fun j => C.arcPalette c (v j) t) := by
  simpa only [S.agrees] using S.lists

theorem sample_of_regular [Finite ι] [Finite V] {c : ℂ} {v : V → ℂ} {t : ℝ}
    (ht : t ∈ C.regularAngles c v) : C.Sample c v t := by
  refine ⟨ht, C.arcPalette_eq_at_regular ht, C.eventually_palettes_eq ht,
    ⟨fun _ => C.paletteAt_nonempty _, ?_⟩⟩
  intro j k hxy hd
  rw [← C.arcPalette_eq_at_regular ht j]
  exact C.disjoint_arc_point hxy hd c t

/-- On any nonempty open angle window, find a common realization of the CSP
cover and disjointness conditions. The displacements may have arbitrary fixed
radii and orientations. No claim about radial/tangent edges is made. -/
theorem exists_sample [Finite ι] [Finite V] (c : ℂ) (v : V → ℂ) {W : Set ℝ}
    (hW : IsOpen W) (hne : W.Nonempty) : ∃ t ∈ W, C.Sample c v t := by
  obtain ⟨t, htW, ht⟩ := (C.dense_regularAngles c v).inter_open_nonempty W hW hne
  exact ⟨t, htW, C.sample_of_regular ht⟩

/-- In fact there is a *single open subinterval* of the requested window with
one constant list assignment at all sites. This is the shared-arc form: the
assignment agrees both with the ambient labels and with the angular germs. -/
theorem exists_uniform_arc [Finite ι] [Finite V] (c : ℂ) (v : V → ℂ) {W : Set ℝ}
    (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ W ∧ ∃ L : V → Set ι, ListAssignment v L ∧
      ∀ u ∈ Ioo l r, u ∈ C.regularAngles c v ∧ ∀ j,
        C.arcPalette c (v j) u = L j ∧ C.paletteAt (position c (v j) u) = L j := by
  obtain ⟨t, htW, S⟩ := C.exists_sample c v hW hne
  let L (j : V) := C.paletteAt (position c (v j) t)
  have hN : {u | u ∈ W ∧ u ∈ C.regularAngles c v ∧ ∀ j, C.paletteAt (position c (v j) u) = L j} ∈ 𝓝 t :=
    inter_mem (hW.mem_nhds htW) (inter_mem ((C.isOpen_regularAngles c v).mem_nhds S.regular) S.locally_constant)
  obtain ⟨l, r, hlt, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  refine ⟨l, r, hlt.1.trans hlt.2, fun u hu => (hsub hu).1, L, S.lists, ?_⟩
  intro u hu
  obtain ⟨_, hreg, hL⟩ := hsub hu
  exact ⟨hreg, fun j => ⟨(C.arcPalette_eq_at_regular hreg j).trans (hL j), hL j⟩⟩

end Coloring
end Arc
