import Submission.Greedy

/-!
# Balanced unions of overlapping rooted graph copies

This file proves the combinatorial overlap inequality used in the generic-fibre
argument.  It handles arbitrary overlap patterns, including cross-role
collisions, and requires no assumption that the host or pattern is a tree.
-/

open Finset

namespace E571BalancedUnion

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- The edges in `E` meeting `S`. -/
noncomputable def incident (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact E.filter fun e => ∃ v ∈ S, v ∈ e

/-- If every copied edge has endpoints among the shared roots and that copy's
nonroots, and every nonroot subset satisfies the same balance inequality, then
the union satisfies the inequality as well.  Different copies may have arbitrary
intersections outside the common roots. -/
theorem balanced_union
    (a b : ℕ) (R : Set V) (vertices : I → Finset V) (edges : I → Finset (Sym2 V))
    (hdisj : ∀ i v, v ∈ vertices i → v ∉ R)
    (hcover : ∀ i e, e ∈ edges i → ∀ v, v ∈ e → v ∈ vertices i ∨ v ∈ R)
    (hbal : ∀ i S, S ⊆ vertices i → b * S.card ≤ a * (incident (edges i) S).card)
    (s : Finset I) :
    b * (s.biUnion vertices).card ≤ a * (s.biUnion edges).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let oldV := s.biUnion vertices
    let oldE := s.biUnion edges
    let newV := vertices i \ oldV
    have hnewsub : newV ⊆ vertices i := Finset.sdiff_subset
    have hedges : incident (edges i) newV ⊆ edges i \ oldE := by
      intro e he
      obtain ⟨hei, v, hvnew, hve⟩ := Finset.mem_filter.mp he
      apply Finset.mem_sdiff.mpr
      refine ⟨hei, ?_⟩
      intro heold
      obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp heold
      rcases hcover j e hej v hve with hvold | hvroot
      · exact (Finset.mem_sdiff.mp hvnew).2 (Finset.mem_biUnion.mpr ⟨j, hj, hvold⟩)
      · exact hdisj i v (Finset.mem_sdiff.mp hvnew).1 hvroot
    have hnew : b * newV.card ≤ a * (edges i \ oldE).card :=
      (hbal i newV hnewsub).trans (Nat.mul_le_mul_left a (Finset.card_le_card hedges))
    simp only [Finset.biUnion_insert]
    change b * (vertices i ∪ oldV).card ≤ a * (edges i ∪ oldE).card
    rw [← Finset.card_sdiff_add_card (vertices i) oldV,
      ← Finset.card_sdiff_add_card (edges i) oldE, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add hnew ih

open Classical in
/-- An injective vertex map gives at least as many incident image edges as
    the original incident edges, whenever the source set maps into `Q`. -/
theorem incident_image_card_le {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (f : W ↪ V) (S : Finset W) (Q : Finset V)
    (hSQ : ∀ u ∈ S, f u ∈ Q) :
    (E571Greedy.incidentEdges T S).card ≤
      (incident (T.edgeFinset.image (Sym2.map f)) Q).card := by
  classical
  calc
    _ = ((E571Greedy.incidentEdges T S).image (Sym2.map f)).card := by
      symm
      exact Finset.card_image_of_injective _ (Sym2.map.injective f.injective)
    _ ≤ _ := Finset.card_le_card (by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨heT, u, huS, hue⟩ := (E571Greedy.mem_incidentEdges_iff T S e₀).mp he₀
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨e₀, heT, rfl⟩, f u, hSQ u huS, ?_⟩
      exact Sym2.mem_map.mpr ⟨u, hue, rfl⟩)

open Classical in
/-- The Bukh–Conlon overlap inequality for a finite family of injective
    labelled copies of one balanced rooted graph.  The copies all agree on
    roots `W \ U`; they need not be distinct or internally disjoint.  Edges
    are represented by unordered `Sym2` pairs. -/
theorem balanced_union_of_embeddings {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity T U)
    (root : W → V) (copies : I → (W ↪ V))
    (hroot : ∀ i w, w ∉ U → copies i w = root w) (s : Finset I) :
    T.edgeFinset.card * (s.biUnion fun i => U.image (copies i)).card ≤
      U.card * (s.biUnion fun i => T.edgeFinset.image (Sym2.map (copies i))).card := by
  classical
  let R : Set V := {v | ∃ w, w ∉ U ∧ root w = v}
  apply balanced_union U.card T.edgeFinset.card R
    (fun i => U.image (copies i)) (fun i => T.edgeFinset.image (Sym2.map (copies i)))
  · intro i v hv hvR
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w, hw, heq⟩ := hvR
    have heq' : copies i w = copies i u := (hroot i w hw).trans heq
    rw [(copies i).injective heq'] at hw
    exact hw hu
  · intro i e he v hv
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u, hue, huv⟩ := Sym2.mem_map.mp hv
    by_cases hU : u ∈ U
    · left
      exact Finset.mem_image.mpr ⟨u, hU, huv⟩
    · right
      exact ⟨u, hU, (hroot i u hU).symm.trans huv⟩
  · intro i S hS
    let S₀ := U.filter fun u => copies i u ∈ S
    have hS₀sub : S₀ ⊆ U := Finset.filter_subset _ _
    have himage : S₀.image (copies i) = S := by
      apply Finset.Subset.antisymm
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hu).2
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hS hv)
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hv⟩, rfl⟩
    have hcard : S₀.card = S.card := by
      rw [← himage, Finset.card_image_of_injective _ (copies i).injective]
    have hincident := incident_image_card_le T (copies i) S₀ S
      (fun u hu => (Finset.mem_filter.mp hu).2)
    have hsource := hbalanced S₀ hS₀sub
    rw [hcard] at hsource
    exact hsource.trans (Nat.mul_le_mul_left U.card hincident)

#print axioms balanced_union
#print axioms incident_image_card_le
#print axioms balanced_union_of_embeddings

end E571BalancedUnion
