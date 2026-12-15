import Submission.TreeCountFamily
import Submission.TreeCountMultiplicity

/-!
# The ordinary distinct-graph-copy overlap family

Unlike `overlapUnionFamily`, which distinguishes labelled maps, this family
requires the copied *subgraphs* to be different: their vertex sets and edge
sets cannot both agree.  Its elements are still exact unions of `p` copies,
with roots identified and arbitrary overlaps.  We first show that any rooted
power with pairwise different vertex images contains a member of this family.
-/

open Finset
open scoped Classical

namespace E571TreeCount

variable {W V X : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The actual vertex and edge sets of the graph copy described by `f`. -/
noncomputable def graphSignature [DecidableEq X] (T : SimpleGraph W) (f : W → X) :
    Finset X × Finset (Sym2 X) :=
  (vertexImage f, T.edgeFinset.image (Sym2.map f))

/-- The signature agrees exactly with mathlib's actual subgraph copy, so
signature inequality is not merely inequality of labels. -/
theorem graphSignature_eq_iff_toSubgraph_eq (T : SimpleGraph W) (G : SimpleGraph V)
    (f g : T.Copy G) :
    graphSignature T f = graphSignature T g ↔ f.toSubgraph = g.toSubgraph := by
  classical
  have hv (f : T.Copy G) : (vertexImage f : Set V) = f.toSubgraph.verts := by
    simp [vertexImage, SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.map_verts,
      SimpleGraph.Subgraph.verts_top]
  have he (f : T.Copy G) :
      ((T.edgeFinset.image (Sym2.map f)) : Set (Sym2 V)) = f.toSubgraph.edgeSet := by
    simp [SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.edgeSet_map,
      SimpleGraph.Subgraph.edgeSet_top, SimpleGraph.coe_edgeFinset]
  constructor
  · intro h
    have hverts : f.toSubgraph.verts = g.toSubgraph.verts := by
      rw [← hv, ← hv]
      exact congrArg (fun z : Finset V × Finset (Sym2 V) => (z.1 : Set V)) h
    have hedges : f.toSubgraph.edgeSet = g.toSubgraph.edgeSet := by
      rw [← he, ← he]
      exact congrArg (fun z : Finset V × Finset (Sym2 V) => (z.2 : Set (Sym2 V))) h
    apply SimpleGraph.Subgraph.ext hverts
    funext x y
    apply propext
    rw [← SimpleGraph.Subgraph.mem_edgeSet, ← SimpleGraph.Subgraph.mem_edgeSet, hedges]
  · intro h
    apply Prod.ext
    · change vertexImage f = vertexImage g
      apply Finset.coe_injective
      rw [hv, hv, h]
    · change T.edgeFinset.image (Sym2.map f) = T.edgeFinset.image (Sym2.map g)
      apply Finset.coe_injective
      rw [he, he, h]

/-- Distinctness here means distinct vertex/edge subgraphs, not just distinct
labelled parametrisations.  There are no additional vertices or edges. -/
noncomputable def IsGraphDistinctOverlapUnion [DecidableEq X]
    (T : SimpleGraph W) (R : Finset W) (p : ℕ) (H : SimpleGraph X) : Prop :=
  ∃ fs : Fin p → (W ↪ X), Function.Injective (fun i => graphSignature T (fs i)) ∧
    (∀ i j w, w ∈ R → fs i w = fs j w) ∧
    (∀ x : X, ∃ i w, fs i w = x) ∧ H = overlapGraph T fs

/-- A rooted power whose copied vertex/edge subgraphs are pairwise distinct,
even if different copies use the same vertex set. -/
noncomputable def HasGraphDistinctPower (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) : Prop :=
  ∃ (root : W → V) (fs : Fin p → (W → V)),
    Function.Injective (fun i => graphSignature T (fs i)) ∧
      ∀ i, fs i ∈ E571Rooted.rootedCopies T G U root

/-- All possible ordinary `p`-copy graph unions, labelled on at most
`p * |V(T)|` vertices. -/
noncomputable def graphDistinctFamily (T : SimpleGraph W) (R : Finset W) (p : ℕ) :
    Set (PackedGraphs (p * Fintype.card W)) :=
  {K | IsGraphDistinctOverlapUnion T R p K.2}

theorem graphDistinctFamily_finite (T : SimpleGraph W) (R : Finset W) (p : ℕ) :
    (graphDistinctFamily T R p).Finite := by
  classical
  exact Set.toFinite _

/-- Every union of genuinely distinct subgraphs is also a union of distinct
labelled embeddings. -/
theorem graphDistinctFamily_subset (T : SimpleGraph W) (R : Finset W) (p : ℕ) :
    graphDistinctFamily T R p ⊆ overlapUnionFamily T R p := by
  intro K hK
  obtain ⟨fs, hsig, hroot, hcover, heq⟩ := hK
  refine ⟨fs, ?_, hroot, hcover, heq⟩
  intro i j hij
  apply hsig
  exact congrArg (fun f : W ↪ Fin K.1.val => graphSignature T f) hij

/-- A rooted power of genuinely different graph copies gives a member of
the finite graph-copy union family that is contained in the host. -/
theorem graphDistinctFamily_copy_of_graph_power (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ) (hpower : HasGraphDistinctPower T G Rᶜ p) :
    ∃ K : PackedGraphs (p * Fintype.card W),
      K ∈ graphDistinctFamily T R p ∧ K.2.IsContained G := by
  classical
  obtain ⟨root, fs, hdistinct, hfs⟩ := hpower
  have hprops (i : Fin p) := (E571Rooted.mem_rootedCopies T G Rᶜ root (fs i)).mp (hfs i)
  let S : Finset V := univ.image (fun iw : Fin p × W => fs iw.1 iw.2)
  have hS : S.card ≤ p * Fintype.card W := by
    calc
      S.card ≤ (univ : Finset (Fin p × W)).card := Finset.card_image_le
      _ = p * Fintype.card W := by simp [Fintype.card_prod]
  let lift (i : Fin p) (w : W) : ↥S :=
    ⟨fs i w, Finset.mem_image.mpr ⟨(i, w), Finset.mem_univ _, rfl⟩⟩
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let F (i : Fin p) : W ↪ Fin S.card :=
    ⟨fun w => e (lift i w), by
      intro a b hab
      apply (hprops i).1
      exact congrArg Subtype.val (e.injective hab)⟩
  let j : Fin S.card → V := fun x => (e.symm x).1
  have hj : Function.Injective j := Subtype.val_injective.comp e.symm.injective
  have hcomp (i : Fin p) (w : W) : j (F i w) = fs i w := by
    change (e.symm (e (lift i w))).1 = fs i w
    simp [lift]
  have hsigmap (i : Fin p) : graphSignature T (fs i) =
      (((graphSignature T (F i)).1).image j,
        ((graphSignature T (F i)).2).image (Sym2.map j)) := by
    have hfun : fs i = j ∘ F i := funext fun w => (hcomp i w).symm
    rw [hfun]
    simp only [graphSignature, vertexImage, Finset.image_image, Sym2.map_comp]
  have hFsig : Function.Injective (fun i => graphSignature T (F i)) := by
    intro i k hik
    apply hdistinct
    change graphSignature T (fs i) = graphSignature T (fs k)
    change graphSignature T (F i) = graphSignature T (F k) at hik
    rw [hsigmap i, hsigmap k, hik]
  have hroots : ∀ i k w, w ∈ R → F i w = F k w := by
    intro i k w hw
    apply congrArg e
    apply Subtype.ext
    have hw' : w ∉ Rᶜ := by simpa using hw
    exact ((hprops i).2.2 w hw').trans ((hprops k).2.2 w hw').symm
  have hcover : ∀ x : Fin S.card, ∃ i w, F i w = x := by
    intro x
    obtain ⟨⟨i, w⟩, _, he⟩ := Finset.mem_image.mp (e.symm x).2
    refine ⟨i, w, ?_⟩
    change e (lift i w) = x
    rw [← e.apply_symm_apply x]
    apply congrArg e
    exact Subtype.ext he
  let K : PackedGraphs (p * Fintype.card W) :=
    ⟨⟨S.card, by omega⟩, overlapGraph T F⟩
  refine ⟨K, ⟨F, hFsig, hroots, hcover, rfl⟩, ?_⟩
  refine ⟨⟨⟨j, ?_⟩, hj⟩⟩
  rintro x y ⟨i, a, b, hab, rfl, rfl⟩
  change G.Adj (e.symm (e (lift i a))).1 (e.symm (e (lift i b))).1
  simpa [lift] using (hprops i).2.1 a b hab

/-- Containing one family member yields genuinely distinct rooted subgraphs;
injective host maps cannot merge either their vertex or their edge sets. -/
theorem graph_power_of_family_copy (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ) (hp : 0 < p)
    (K : PackedGraphs (p * Fintype.card W)) (hK : K ∈ graphDistinctFamily T R p)
    (hc : K.2.IsContained G) : HasGraphDistinctPower T G Rᶜ p := by
  classical
  obtain ⟨fs, hsig, hroots, _, heq⟩ := hK
  obtain ⟨j⟩ := hc
  let i₀ : Fin p := ⟨0, hp⟩
  let maps : Fin p → (W → V) := fun i w => j (fs i w)
  let root : W → V := maps i₀
  have hmap_sig (i : Fin p) : graphSignature T (maps i) =
      (((graphSignature T (fs i)).1).image j,
        ((graphSignature T (fs i)).2).image (Sym2.map j)) := by
    change graphSignature T (j ∘ fs i) = _
    simp only [graphSignature, vertexImage, Finset.image_image, Sym2.map_comp]
  refine ⟨root, maps, ?_, ?_⟩
  · intro i k hik
    apply hsig
    change graphSignature T (maps i) = graphSignature T (maps k) at hik
    rw [hmap_sig i, hmap_sig k] at hik
    apply Prod.ext
    · exact Finset.image_injective j.injective (congrArg Prod.fst hik)
    · exact Finset.image_injective (Sym2.map.injective j.injective) (congrArg Prod.snd hik)
  · intro i
    apply (E571Rooted.mem_rootedCopies T G Rᶜ root (maps i)).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      exact (fs i).injective (j.injective hab)
    · intro a b hab
      apply j.toHom.map_adj
      rw [heq]
      exact ⟨i, a, b, hab, rfl, rfl⟩
    · intro w hw
      have hwR : w ∈ R := by simpa using hw
      exact congrArg j (hroots i i₀ w hwR)

/-- The standard graph-copy rooted power is exactly containment of an actual
member of the finite overlap-union family. -/
theorem graph_power_iff_contains_family (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ) (hp : 0 < p) :
    HasGraphDistinctPower T G Rᶜ p ↔
      ∃ K : PackedGraphs (p * Fintype.card W),
        K ∈ graphDistinctFamily T R p ∧ K.2.IsContained G :=
  ⟨graphDistinctFamily_copy_of_graph_power T G R p,
    fun ⟨K, hK, hc⟩ => graph_power_of_family_copy T G R p hp K hK hc⟩

/-- Different vertex sets automatically give different actual graph copies. -/
theorem graph_power_of_vertex_power (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (h : HasVertexDistinctPower T G U p) :
    HasGraphDistinctPower T G U p := by
  obtain ⟨root, fs, hv, hm⟩ := h
  refine ⟨root, fs, ?_, hm⟩
  intro i j hij
  apply hv
  exact congrArg Prod.fst hij

/-- In particular, a vertex-distinct rooted power gives a graph-family copy. -/
theorem graphDistinctFamily_copy_of_vertex_power (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ) (hpower : HasVertexDistinctPower T G Rᶜ p) :
    ∃ K : PackedGraphs (p * Fintype.card W),
      K ∈ graphDistinctFamily T R p ∧ K.2.IsContained G :=
  graphDistinctFamily_copy_of_graph_power T G R p (graph_power_of_vertex_power T G Rᶜ p hpower)

/-- Avoiding the family of unions of genuinely distinct subgraphs forbids
rooted powers with different vertex sets. -/
theorem no_vertex_power_of_graph_family_free (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ)
    (hfree : ∀ K ∈ graphDistinctFamily T R p, K.2.Free G) :
    ¬ HasVertexDistinctPower T G Rᶜ p := by
  intro h
  obtain ⟨K, hK, hc⟩ := graphDistinctFamily_copy_of_vertex_power T G R p h
  exact hfree K hK hc

/-- Equivalently, family-freeness bounds the labelled fibres after the explicit
`|V(T)|^|V(T)|` loss. -/
theorem graph_family_free_root_fibre_le (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ)
    (hfree : ∀ K ∈ graphDistinctFamily T R (p+1), K.2.Free G) :
    ∀ root : W → V, (E571Rooted.rootedCopies T G Rᶜ root).card ≤
      p * (Fintype.card W)^Fintype.card W :=
  rooted_fibres_le_of_vertex_image_bound T G Rᶜ p
    (vertex_images_le_of_no_power T G Rᶜ p
      (no_vertex_power_of_graph_family_free T G R (p+1) hfree))

end E571TreeCount

#print axioms E571TreeCount.graphDistinctFamily_finite
#print axioms E571TreeCount.graphDistinctFamily_copy_of_vertex_power
#print axioms E571TreeCount.graph_family_free_root_fibre_le
