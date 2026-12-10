import Submission.Basic
import Submission.ShortCovers
import Submission.Tower

/-!
# Heredity and compactness for small bipartizations

The local edge-deletion condition pulls back along injective graph
homomorphisms. Applying the finite-graph coloring theorem to every finite
subgraph, graph-homomorphism compactness gives three colors on an arbitrary
vertex type.
-/

namespace Erdos74Proof

open SimpleGraph

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Small bipartizations pull back along injective graph homomorphisms. -/
theorem SmallBipartizations.of_injective_hom (h : SmallBipartizations G)
    (f : H →g G) (hf : Function.Injective f) : SmallBipartizations H := by
  intro k hk B hB hBcard
  have hmapcard : (B.map f).verts.ncard = B.verts.ncard :=
    Set.ncard_image_of_injective _ hf
  obtain ⟨E, hEB, hEcard, hEbip⟩ :=
    h k hk (B.map f) (hB.image f) (hmapcard.trans_le hBcard)
  have hEimage : E ⊆ Sym2.map f '' B.edgeSet := by
    simpa only [Subgraph.edgeSet_map] using hEB
  have hf₂ : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  let E' : Set (Sym2 W) := Sym2.map f ⁻¹' E
  have hE'B : E' ⊆ B.edgeSet := by
    intro e he
    obtain ⟨d, hd, hde⟩ := hEimage he
    exact hf₂ hde ▸ hd
  have hE'card : E'.ncard = E.ncard := by
    apply Set.ncard_preimage_of_injective_subset_range hf₂
    intro e he
    obtain ⟨d, _, rfl⟩ := hEimage he
    exact ⟨d, rfl⟩
  refine ⟨E', hE'B, hE'card.trans_lt hEcard, ?_⟩
  let pullback : (B.deleteEdges E').coe →g ((B.map f).deleteEdges E).coe :=
    { toFun := fun x ↦ ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
      map_rel' := by
        intro x y hxy
        change B.Adj x.val y.val ∧ s(x.val, y.val) ∉ E' at hxy
        change (B.map f).Adj (f x.val) (f y.val) ∧ s(f x.val, f y.val) ∉ E
        exact ⟨⟨x.val, y.val, hxy.1, rfl, rfl⟩, hxy.2⟩ }
  exact Colorable.of_hom pullback hEbip

/-- In particular, every subgraph inherits the local deletion condition. -/
theorem SmallBipartizations.subgraph (h : SmallBipartizations G) (A : G.Subgraph) :
    SmallBipartizations A.coe :=
  h.of_injective_hom A.hom Subgraph.hom_injective

/-- The completed short-cover argument gives three colors on a finite graph. -/
theorem colorable_of_small_bipartizations_finite [Finite V] (G : SimpleGraph V)
    (h : SmallBipartizations G) : G.Colorable 3 :=
  colorable_of_short_covers G (short_covers_of_small h)

/-- The local small-bipartization hypothesis implies three-colorability, with
no finiteness assumption on the vertex type. -/
theorem colorable_of_small_bipartizations (G : SimpleGraph V)
    (h : SmallBipartizations G) : G.Colorable 3 := by
  classical
  exact SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom fun A hA ↦ by
    letI : Fintype A.verts := hA.fintype
    exact Classical.choice (colorable_of_small_bipartizations_finite A.coe (h.subgraph A))

end Erdos74Proof
