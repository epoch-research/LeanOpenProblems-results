import Submission.Parity

/-! # Changing vertex sets and assembling exact cycle-or-edge decompositions. -/
namespace EGCyclePacking
open SimpleGraph
open scoped Classical
variable {V W : Type*} {G : SimpleGraph V} {J : SimpleGraph W}

/-- Relabelling one subgraph by an injective graph homomorphism changes its
subtype of vertices by an isomorphism, even if the ambient graph is larger. -/
noncomputable def subgraph_map_iso (f : G →g J) (hf : Function.Injective f) (H : G.Subgraph) :
    H.coe ≃g (H.map f).coe where
  __ := Equiv.Set.image f H.verts hf
  map_rel_iff' := by
    intro x y
    change Relation.Map H.Adj f f (f x.val) (f y.val) ↔ H.Adj x.val y.val
    constructor
    · rintro ⟨a, b, hab, hxa, hyb⟩
      simpa [hf hxa, hf hyb] using hab
    · exact fun h ↦ ⟨_, _, h, rfl, rfl⟩

variable [Fintype V] [Fintype W] {b : ℕ}

lemma CE.map_iso (iso : G ≃g J) (h : CE G) : CE J := by
  classical
  rcases h with ⟨hc, hr⟩|he
  · left; refine ⟨iso.connected_iff.mp hc, ?_⟩
    intro y; obtain ⟨x, rfl⟩ := iso.surjective y
    rw [iso.degree_eq]; exact hr x
  · right; exact iso.card_edgeFinset_eq.symm.trans he

/-- Push a partition through an injective homomorphism onto all ambient edges.
The target graph may have arbitrary extra isolated vertices. -/
lemma Bounded.of_inj_onto_edges (f : G →g J) (hf : Function.Injective f)
    (hcov : Sym2.map f '' G.edgeSet = J.edgeSet) (h : Bounded G b) : Bounded J b := by
  classical
  obtain ⟨D, hD, ⟨hd, hc⟩, hb⟩ := h
  refine ⟨D.image (Subgraph.map f), ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hb⟩
  · intro K hK; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
    exact (hD H hH).map_iso (subgraph_map_iso f hf H)
  · intro X hX Y hY hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    change Disjoint (A.map f).edgeSet (B.map f).edgeSet
    simpa only [Subgraph.edgeSet_map] using Set.disjoint_image_of_injective
      (Sym2.map.injective hf) (hd hA hB (fun heq ↦ hne (congrArg _ heq)))
  · rw [← hcov, ← hc]
    simp [Finset.mem_image, Subgraph.edgeSet_map, Set.image_iUnion]

/-- Push an exact partition to the relabelled graph on a larger type. -/
lemma Bounded.mapEmbed (f : V ↪ W) (h : Bounded G b) : Bounded (G.map f) b := by
  let e := Embedding.map f G
  apply h.of_inj_onto_edges e.toHom e.injective
  exact (edgeSet_map f G).symm

lemma Bounded.of_iso (iso : G ≃g J) (h : Bounded G b) : Bounded J b := by
  apply h.of_inj_onto_edges iso.toHom iso.injective
  apply Set.Subset.antisymm iso.toHom.image_edgeSet_subset
  intro e he
  refine ⟨Sym2.map iso.symm e, ?_, ?_⟩
  · exact iso.symm.map_mem_edgeSet_iff.mpr he
  · cases e using Sym2.ind with | _ a b => simp

/-- Solve a graph using its true supported vertex set instead of a padded
type containing isolated vertices. -/
lemma Bounded.of_induce_of_support_subset (s : Set V) (hs : G.support ⊆ s)
    (h : Bounded (G.induce s) b) : Bounded G b := by
  classical
  let e : G.induce s ↪g G := Embedding.induce s
  apply h.of_inj_onto_edges e.toHom e.injective
  apply Set.Subset.antisymm e.toHom.image_edgeSet_subset
  intro x hx
  cases x using Sym2.ind with | _ x y =>
    have hadj := G.mem_edgeSet.mp hx
    exact ⟨s(⟨x, hs ⟨_, hadj⟩⟩, ⟨y, hs ⟨_, hadj.symm⟩⟩), hadj, rfl⟩

/-- Finite supremum of pairwise edge-disjoint graphs: add the corresponding
budgets. The index type need not be finite. -/
lemma Bounded.finset_sup {ι : Type*} (s : Finset ι) (graphs : ι → SimpleGraph V) (sizes : ι → ℕ)
    (hB : ∀ i ∈ s, Bounded (graphs i) (sizes i))
    (hdisj : (s : Set ι).PairwiseDisjoint graphs) :
    Bounded (s.sup graphs) (∑ i ∈ s, sizes i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, ?_, by simp⟩
    simp [IsDecomposition]
  | @insert x s hx ih =>
    rw [Finset.sup_insert, Finset.sum_insert hx]
    apply Bounded.sup (G := graphs x) ?_ (hB x (by simp))
    · apply ih (fun i hi ↦ hB i (by simp [hi]))
      intro i hi j hj hij
      exact hdisj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    · apply Finset.disjoint_sup_right.mpr
      intro i hi
      exact hdisj (by simp) (by simp [hi]) (fun eq ↦ hx (eq ▸ hi))

/-- A family presented using an equality of edge sets rather than a graph
supremum. -/
lemma Bounded.of_edgeFinset_partition {ι : Type*} (s : Finset ι) (graphs : ι → SimpleGraph V)
    (sizes : ι → ℕ) (hB : ∀ i ∈ s, Bounded (graphs i) (sizes i))
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ (graphs i).edgeFinset)
    (hcov : s.biUnion (fun i ↦ (graphs i).edgeFinset) = G.edgeFinset) :
    Bounded G (∑ i ∈ s, sizes i) := by
  classical
  have hedges : ∀ t : Finset ι, (t.sup graphs).edgeFinset = t.biUnion fun i ↦ (graphs i).edgeFinset := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.sup_insert, Finset.biUnion_insert, ← ih]
      convert! @edgeFinset_sup V (graphs x) (t.sup graphs) _ _ _ _
  have hG : s.sup graphs = G := edgeFinset_inj.mp ((hedges s).trans hcov)
  rw [← hG]; apply Bounded.finset_sup s graphs sizes hB
  intro i hi j hj hij
  exact disjoint_edgeFinset.mp (hdisj hi hj hij)
end EGCyclePacking
