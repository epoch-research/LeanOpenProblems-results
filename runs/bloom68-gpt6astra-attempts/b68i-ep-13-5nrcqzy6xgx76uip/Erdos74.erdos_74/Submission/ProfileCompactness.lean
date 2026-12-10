import Submission.HitSets

/-!
# Hereditary deletion profiles and coloring compactness

A deletion profile at scales `L t` asks for fewer than `t` edges whose deletion
makes all induced subgraphs of order at most `L t` bipartite, for every `t ≥ 2`.
Such profiles pull back along injective graph homomorphisms, without any
finiteness assumption on either graph.  In particular, they restrict to finite
induced subgraphs.

The final compactness theorem lifts a coloring theorem for those finite
induced subgraphs to the ambient graph.  This file is independent of both
`Submission.Spec` and the finite shell-coloring theorem.
-/

namespace Erdos74.ProfileCompactness

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-- The edge-deletion profile at arbitrary prescribed local scales.  Deletion
sets may contain nonedges; no monotonicity of the scales or sets is required. -/
def Profile (G : SimpleGraph V) (L : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∃ Z : Finset (Sym2 V), Z.card < t ∧
    HitSets.LocalBip (G.deleteEdges (Z : Set (Sym2 V))) (L t)

/-- Local bipartiteness pulls back along any graph homomorphism.  The image of
a finite vertex set has no greater cardinality than the original set. -/
theorem localBip_of_hom {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (f : H →g G) (h : HitSets.LocalBip G n) : HitSets.LocalBip H n := by
  classical
  intro s hs
  refine Colorable.of_hom
    { toFun := fun x ↦ ⟨f x.1, Finset.mem_image_of_mem f x.2⟩
      map_rel' := fun hab ↦ f.map_rel hab }
    (h (s.image f) (Finset.card_image_le.trans hs))

/-- In particular, local bipartiteness restricts to arbitrary induced
subgraphs, including infinite ones. -/
theorem localBip_induce {G : SimpleGraph V} {n : ℕ}
    (h : HitSets.LocalBip G n) (S : Set V) : HitSets.LocalBip (G.induce S) n :=
  localBip_of_hom
    { toFun := Subtype.val
      map_rel' := fun hab ↦ hab } h

/-- Pull a finite deletion set back along an injective graph homomorphism.
The preimage under `Sym2.map f` is finite even when the source vertex type is
infinite, and its cardinality is at most that of the original deletion set. -/
theorem exists_deleteEdges_localBip_of_injective_hom
    {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (f : H →g G) (hf : Function.Injective f) (Z : Finset (Sym2 V))
    (h : HitSets.LocalBip (G.deleteEdges (Z : Set (Sym2 V))) n) :
    ∃ Z' : Finset (Sym2 W), Z'.card ≤ Z.card ∧
      HitSets.LocalBip (H.deleteEdges (Z' : Set (Sym2 W))) n := by
  classical
  let Z' := Z.preimage (Sym2.map f) (Sym2.map.injective hf).injOn
  refine ⟨Z', ?_, ?_⟩
  · change (Z.preimage (Sym2.map f) (Sym2.map.injective hf).injOn).card ≤ Z.card
    rw [Finset.card_preimage]
    exact Finset.card_filter_le _ _
  · refine localBip_of_hom
      { toFun := f
        map_rel' := ?_ } h
    intro a b hab
    obtain ⟨hab, hnot⟩ := SimpleGraph.deleteEdges_adj.mp hab
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨f.map_rel hab, ?_⟩
    intro he
    apply hnot
    exact Finset.mem_preimage.mpr he

/-- Deletion profiles are inherited by any graph admitting an injective
homomorphism into the original graph. -/
theorem profile_of_injective_hom {G : SimpleGraph V} {H : SimpleGraph W}
    {L : ℕ → ℕ} (f : H →g G) (hf : Function.Injective f) (h : Profile G L) :
    Profile H L := by
  intro t ht
  obtain ⟨Z, hZ, hb⟩ := h t ht
  obtain ⟨Z', hZ', hb'⟩ := exists_deleteEdges_localBip_of_injective_hom f hf Z hb
  exact ⟨Z', hZ'.trans_lt hZ, hb'⟩

/-- The deletion profile restricts to every induced subgraph, with exactly
the same scale function and deletion budget. -/
theorem profile_induce {G : SimpleGraph V} {L : ℕ → ℕ}
    (h : Profile G L) (S : Set V) : Profile (G.induce S) L :=
  profile_of_injective_hom
    { toFun := Subtype.val
      map_rel' := fun hab ↦ hab } Subtype.val_injective h

/-- The finite-induced-subgraph interface for the deletion profile. -/
theorem profile_induce_finset {G : SimpleGraph V} {L : ℕ → ℕ}
    (h : Profile G L) (s : Finset V) : Profile (G.induce (s : Set V)) L :=
  profile_induce h (s : Set V)

/-- Coloring compactness for an arbitrary finite number of colors.  Rado
selection chooses a global coloring agreeing with a finite coloring on each
pair of vertices; no compatibility between the finite colorings is needed. -/
theorem colorable_of_finite_induced {G : SimpleGraph V} {k : ℕ}
    (h : ∀ s : Finset V, (G.induce (s : Set V)).Colorable k) : G.Colorable k := by
  classical
  obtain ⟨c, hc⟩ := Finset.rado_selection_subtype
    (β := fun _ : V ↦ Fin k) (fun s x ↦ (h s).some x)
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro a b hab
  obtain ⟨t, hst, ht⟩ := hc {a, b}
  rw [ht ⟨a, by simp⟩, ht ⟨b, by simp⟩]
  exact ((h t).some).valid hab

/-- Lift a finite coloring theorem for graphs with a deletion profile to an
arbitrary ambient graph with that profile.  The finite theorem is needed only
on finite induced subgraphs of this graph, avoiding any universe-polymorphic
hypothesis.  Taking `k = 5` gives the five-color compactness interface. -/
theorem global_colorable_of_finite_profile (G : SimpleGraph V) (L : ℕ → ℕ) {k : ℕ}
    (hfinite : ∀ s : Finset V, Profile (G.induce (s : Set V)) L →
      (G.induce (s : Set V)).Colorable k)
    (hprofile : Profile G L) : G.Colorable k :=
  colorable_of_finite_induced (fun s ↦ hfinite s (profile_induce_finset hprofile s))

end Erdos74.ProfileCompactness
