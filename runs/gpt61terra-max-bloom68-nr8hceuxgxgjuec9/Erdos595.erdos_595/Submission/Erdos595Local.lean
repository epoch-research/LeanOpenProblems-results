import Submission.Spec

/-!
# Countably colorable neighborhoods

Direct each edge towards its larger endpoint in an arbitrary well-order and
label it by the color of its smaller endpoint in the larger endpoint's
neighborhood. A monochromatic triangle would give two adjacent neighbors of its
largest vertex the same color. Thus each label class is triangle-free.

This is a conditional result; no witness to Erdős 595 is constructed.
-/

open SimpleGraph

namespace Erdos595.Partial

universe u
variable {V : Type u}

/-- The edges whose lower endpoint has local color `i` at the upper endpoint. -/
private def localClass [LinearOrder V] (G : SimpleGraph V) (f : V → V → ℕ)
    (i : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x < y ∧ f y x = i) ∨ (y < x ∧ f x y = i))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

/-- A proper coloring on every neighborhood makes each local class triangle-free. -/
private theorem localClass_triangleFree [LinearOrder V] (G : SimpleGraph V) (f : V → V → ℕ)
    (hf : ∀ v x y, G.Adj x y → G.Adj v x → G.Adj v y → f v x ≠ f v y)
    (i : ℕ) : (localClass G f i).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hxyG := hxy.1
  have hxzG := hxz.1
  have hyzG := hyz.1
  rcases hxy.2 with ⟨hxy, hxyc⟩ | ⟨hyx, hyxc⟩ <;>
  rcases hxz.2 with ⟨hxz, hxzc⟩ | ⟨hzx, hzxc⟩ <;>
  rcases hyz.2 with ⟨hyz, hyzc⟩ | ⟨hzy, hzyc⟩
  · exact (hf z x y hxyG hxzG.symm hyzG.symm) (hxzc.trans hyzc.symm)
  · exact (hf y x z hxzG hxyG.symm hyzG) (hxyc.trans hzyc.symm)
  · exact (lt_irrefl x) (lt_trans (lt_trans hxy hyz) hzx)
  · exact (hf y x z hxzG hxyG.symm hyzG) (hxyc.trans hzyc.symm)
  · exact (hf z x y hxyG hxzG.symm hyzG.symm) (hxzc.trans hyzc.symm)
  · exact (lt_irrefl x) (lt_trans (lt_trans hxz hzy) hyx)
  · exact (hf x y z hyzG hxyG hxzG) (hyxc.trans hzxc.symm)
  · exact (hf x y z hyzG hxyG hxzG) (hyxc.trans hzxc.symm)

/-- Every edge appears in the class given by its upper endpoint's local color. -/
private theorem localClass_cover [LinearOrder V] (G : SimpleGraph V) (f : V → V → ℕ) :
    G = ⨆ i, localClass G f i := by
  classical
  ext x y
  rw [SimpleGraph.iSup_adj]
  constructor
  · intro hxy
    rcases lt_or_gt_of_ne hxy.ne with hlt | hgt
    · exact ⟨f y x, hxy, Or.inl ⟨hlt, rfl⟩⟩
    · exact ⟨f x y, hxy, Or.inr ⟨hgt, rfl⟩⟩
  · rintro ⟨i, hi⟩
    exact hi.1

/-- If every neighborhood-induced graph has a proper `ℕ`-coloring, then `G` is
    a countable union of triangle-free subgraphs. No clique-freeness or
    cardinality hypothesis on `G` is needed. -/
theorem countable_union_of_countably_colorable_neighborhoods (G : SimpleGraph V)
    (hloc : ∀ v, Nonempty ((G.induce (G.neighborSet v)).Coloring ℕ)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let col (v : V) : (G.induce (G.neighborSet v)).Coloring ℕ :=
    Classical.choice (hloc v)
  -- Extend the local colors arbitrarily to non-neighbors; only neighbors are used.
  let f (v x : V) : ℕ := if hx : x ∈ G.neighborSet v then col v ⟨x, hx⟩ else 0
  have hf (v x y : V) (hxy : G.Adj x y) (hvx : G.Adj v x) (hvy : G.Adj v y) :
      f v x ≠ f v y := by
    have hx : x ∈ G.neighborSet v := hvx
    have hy : y ∈ G.neighborSet v := hvy
    have hc := (col v).valid
      (show (G.induce (G.neighborSet v)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    simpa only [f, dif_pos hx, dif_pos hy] using hc
  exact ⟨localClass G f, (fun i ↦ localClass_triangleFree G f hf i), localClass_cover G f⟩

/-- A graph that is not a countable union of triangle-free graphs has a
    neighborhood whose induced graph is not `ℕ`-colorable. In particular this
    is a necessary condition for any witness to the Erdős problem. -/
theorem exists_neighborhood_not_countably_colorable (G : SimpleGraph V)
    (hbad : ¬ Erdos595.IsCountableUnionOfTriangleFree G) :
    ∃ v, ¬ Nonempty ((G.induce (G.neighborSet v)).Coloring ℕ) := by
  classical
  by_contra hnone
  apply hbad
  apply countable_union_of_countably_colorable_neighborhoods
  intro v
  by_contra hcol
  exact hnone ⟨v, hcol⟩

#print axioms countable_union_of_countably_colorable_neighborhoods
#print axioms exists_neighborhood_not_countably_colorable

end Erdos595.Partial
