import Submission.PathStart
import Submission.PathChains

/-! An external client for the combined seed and chains APIs. -/

namespace EG.Checked

open SimpleGraph

open scoped Classical in
/-- A partition into a bounded set of single edges and positive-length simple paths.
Endpoint incidences count both starts and ends, even at a shared vertex. -/
theorem paths {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (K : SimpleGraph V) (n : ℕ) (src dst : Fin n → V) (p : ∀ i, G.Walk (src i) (dst i)),
      n ≤ 2 * Fintype.card V ∧ K ≤ G ∧ K.edgeFinset.card ≤ 2 * Fintype.card V ∧
      (∀ i, (p i).IsPath ∧ 0 < (p i).length) ∧
      (Pairwise fun i j => Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (∀ i, Disjoint (p i).edgeSet K.edgeSet) ∧
      G.edgeSet = K.edgeSet ∪ ⋃ i, (p i).edgeSet ∧
      ∀ v, (Finset.univ.filter (fun i => src i = v)).card +
        (Finset.univ.filter (fun i => dst i = v)).card ≤ 4 := by
  classical
  obtain ⟨K, hKG, hK, E, iE, d, hcover, hdis, hbad⟩ := EG.exists_path_seed G
  let C := d.chains
  let n := Fintype.card d.Bad
  let e : Fin n ≃ d.Bad := (Fintype.equivFin _).symm
  have hbound (f : Fin n ≃ d.Bad) (v : V) :
      (Finset.univ.filter (fun i => d.dst (f i) = v)).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun i : Fin n => (f i).val) ?_ ?_) (hbad v)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f i).property, (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact f.injective (Subtype.ext hij)
  have hn : n ≤ 2 * Fintype.card V := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (f := fun i : Fin n => d.dst (e i)) (fun _ _ => Finset.mem_univ _) 2
        (fun v _ => hbound e v))
  refine ⟨K, n, fun i => C.src (e i), fun i => C.dst (e i), fun i => C.p (e i), hn, hKG, hK,
    fun i => ⟨C.isPath _, C.length_pos _⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact C.disjoint (e.injective.ne hij)
  · intro i
    apply Set.disjoint_left.mpr
    intro a ha hka
    obtain ⟨f, rfl⟩ := C.uses_seed (e i) a ha
    exact hdis f hka
  · apply Set.ext
    intro a
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · refine Sym2.inductionOn a ?_
      intro x y hxy
      rcases hcover hxy with h | ⟨f, he⟩
      · exact Or.inl h
      · obtain ⟨j, hj⟩ := C.covers f
        refine Or.inr ⟨e.symm j, ?_⟩
        rwa [e.apply_symm_apply, he]
    · rintro (hk | ⟨i, hi⟩)
      · exact SimpleGraph.edgeSet_mono hKG hk
      · exact (C.p (e i)).edges_subset_edgeSet hi
  · intro v
    exact Nat.add_le_add (hbound e v) (hbound (e.trans C.finish) v)


end EG.Checked
