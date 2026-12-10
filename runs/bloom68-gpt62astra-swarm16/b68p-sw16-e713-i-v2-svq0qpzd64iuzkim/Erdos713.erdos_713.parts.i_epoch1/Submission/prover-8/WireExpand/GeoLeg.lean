import Submission.WireExpand.Ordinary
import Submission.WireTransfer.DoubleLoads

/-! # Ordinary route legs from geometric stars and turns -/

namespace Erdos713.WireExpand

open scoped Classical

variable {P : Type*} {G : SimpleGraph P} {R : P → P → Prop}
  (hI : ∀ ⦃x y⦄, R x y → G.Adj x y)

/-- Read a primal pencil in the host graph. Its incidence flags point toward the center. -/
def primal (x : WGeo.Star R) : Star G where
  lab := x.lab
  flag i := (hI (x.flag i)).symm

/-- A dual pencil has the same ordinary label type, and its flags already point outward. -/
def dualStar (y : WGeo.Star (WGeo.dual R)) : Star G where
  lab := y.lab
  flag i := hI (y.flag i)

@[simp] theorem primal_labels (x : WGeo.Star R) : (primal hI x).labels = x.labels :=
  (primal hI x).labels_eq_image

@[simp] theorem dualStar_labels (y : WGeo.Star (WGeo.dual R)) :
    (dualStar hI y).labels = y.labels :=
  (dualStar hI y).labels_eq_image

/-- The four links of an actual geometric turn give the four ordered crossover edges. -/
theorem turn_cross {x : WGeo.Star R} {y : WGeo.Star (WGeo.dual R)} (t : WGeo.Turn x y) :
    (primal hI x).cross (dualStar hI y) := fun i => hI (t.link i)

/-- Realize the two turns of a double, allowing precisely its middle footprint. -/
theorem double_leg (d : WGeo.Double R) (B : Finset P) :
    Nonempty (OrdRoute G (primal hI d.A) (primal hI d.C) 2 (B \ d.M.labels)) := by
  refine ⟨{ inside := [dualStar hI d.M], length_eq := rfl, chain := ?_, apart := ?_, safe := ?_ }⟩
  · exact .cons_cons (turn_cross hI d.am) (.cons_cons (Star.cross_symm (turn_cross hI d.cm)) (.singleton _))
  · simp [← WGeo.Star.apart_iff_disjoint_labels, d.am.apart, d.cm.apart.symm, d.ac]
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rw [dualStar_labels]
    exact Finset.disjoint_sdiff

/-- Reserve the five final labels while obtaining the micro route. Then its endpoint `C`
becomes the last strict interior state, using its own allowed footprint for the final turn. -/
theorem macro_leg (m : WGeo.Macro R) {b : ℕ} (B : Finset P)
    (supply : ∀ S : Finset P, S.card ≤ B.card + 5 →
      Nonempty (OrdRoute G (primal hI m.d.A) (primal hI m.d.C) b S)) :
    Nonempty (OrdRoute G (primal hI m.d.A) (dualStar hI m.B) (b + 1) (B \ m.d.C.labels)) := by
  obtain ⟨micro⟩ := supply (B ∪ m.B.labels) (by simpa using Finset.card_union_le B m.B.labels)
  refine ⟨{ inside := micro.inside ++ [primal hI m.d.C]
            length_eq := by simp [micro.length_eq]
            chain := ?_, apart := ?_, safe := ?_ }⟩
  · simp only [List.cons_append, List.append_assoc]
    exact List.isChain_cons_split.mpr ⟨micro.chain, List.isChain_pair.mpr (turn_cross hI m.cb)⟩
  · refine List.pairwise_append.mpr ⟨micro.apart, List.pairwise_singleton .., ?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Star.disjoint_labels_iff.mpr m.ab
    rcases List.mem_append.mp hx with hx | hx
    · rw [dualStar_labels]
      exact (micro.safe x hx).mono_right Finset.subset_union_right
    · obtain rfl := List.mem_singleton.mp hx
      exact Star.disjoint_labels_iff.mpr m.cb.apart
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (micro.safe x hx).mono_right (Finset.sdiff_subset.trans Finset.subset_union_left)
    · obtain rfl := List.mem_singleton.mp hx
      rw [primal_labels]
      exact Finset.disjoint_sdiff

end Erdos713.WireExpand
