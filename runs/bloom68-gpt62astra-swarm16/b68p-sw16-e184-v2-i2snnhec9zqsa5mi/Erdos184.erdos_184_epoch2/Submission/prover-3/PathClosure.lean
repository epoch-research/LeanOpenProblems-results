import Submission.PathPacking
import Submission.Transport

/-! # Closing an exact path partition with disjoint return paths

The graph being paid for contains exactly the original edges and the *used* return edges,
not the whole routing graph. A return path may meet other original paths at vertices.
-/

universe u v

namespace EGPaths
open SimpleGraph EGCyclePacking

/-- Unconditional path packing, with the local route supplied by `exists_route_local`. -/
alias bounded_paths := exists_bounded_paths

variable {V : Type u} {J : Type v} {G K : SimpleGraph V}

/-- The edges of a walk, on the original ambient vertex type. -/
abbrev pathGraph {x y : V} (p : G.Walk x y) : SimpleGraph V := p.toSubgraph.spanningCoe

@[simp] lemma edgeSet_pathGraph {x y : V} (p : G.Walk x y) :
    (pathGraph p).edgeSet = p.edgeSet := by
  rw [pathGraph, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]

/-- Nontriviality rules out a nil circuit; edge disjointness rules out the two-edge backtrack. -/
private theorem cycle_of_two_paths {a b : V} {p : G.Walk a b} {q : G.Walk b a}
    (hp : p.IsPath) (hn : ¬p.Nil) (hq : q.IsPath) (he : Disjoint p.edgeSet q.edgeSet)
    (hv : ∀ x ∈ q.support, x ∈ p.support → x = a ∨ x = b) : (p.append q).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_append, Walk.tail_support_append, List.nodup_append']
  refine ⟨⟨hp.isTrail, hq.isTrail, List.disjoint_left.mpr (Set.disjoint_left.mp he)⟩,
    fun h ↦ hn (Walk.nil_append_iff.mp (Walk.eq_nil_iff_nil.mp h)).1,
    hp.support_nodup.tail, hq.support_nodup.tail, List.disjoint_left.mpr ?_⟩
  intro x hx hy
  have hp' := hp.support_nodup
  have hq' := hq.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hp'
  rw [← q.cons_tail_support, List.nodup_cons] at hq'
  rcases hv x (List.mem_of_mem_tail hy) (List.mem_of_mem_tail hx) with h | h
  · exact hp'.1 (h ▸ hx)
  · exact hq'.1 (h ▸ hy)

/-- Two simple walks in possibly different graphs close to a single cycle if they share no
edges and meet only at their endpoints. Unused ambient vertices need not be on the cycle. -/
theorem bounded_two_paths [Fintype V] {a b : V} (p : G.Walk a b) (q : K.Walk b a)
    (hp : p.IsPath) (hn : ¬p.Nil) (hq : q.IsPath) (he : Disjoint p.edgeSet q.edgeSet)
    (hv : ∀ x ∈ q.support, x ∈ p.support → x = a ∨ x = b) :
    Bounded (pathGraph p ⊔ pathGraph q) 1 := by
  classical
  let L := pathGraph p ⊔ pathGraph q
  have h₁ : ∀ e ∈ p.edges, e ∈ L.edgeSet := fun e h ↦
    edgeSet_mono (show pathGraph p ≤ L from le_sup_left)
      (by simpa only [edgeSet_pathGraph, Walk.mem_edgeSet] using h)
  have h₂ : ∀ e ∈ q.edges, e ∈ L.edgeSet := fun e h ↦
    edgeSet_mono (show pathGraph q ≤ L from le_sup_right)
      (by simpa only [edgeSet_pathGraph, Walk.mem_edgeSet] using h)
  let w := (p.transfer L h₁).append (q.transfer L h₂)
  have hc : w.IsCycle := by
    refine cycle_of_two_paths (hp.transfer h₁) ?_ (hq.transfer h₂) ?_ ?_
    · simpa only [← Walk.length_eq_zero_iff, p.length_transfer h₁] using hn
    · simpa only [p.edgeSet_transfer h₁, q.edgeSet_transfer h₂] using he
    · simpa only [p.support_transfer h₁, q.support_transfer h₂] using hv
  refine ⟨{w.toSubgraph}, ?_, ⟨by simp, ?_⟩, by simp⟩
  · simpa only [Finset.mem_singleton, forall_eq] using cycle_good hc
  · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Walk.edgeSet_toSubgraph, w,
      Walk.edgeSet_append, p.edgeSet_transfer h₁, q.edgeSet_transfer h₂, SimpleGraph.edgeSet_sup,
      edgeSet_pathGraph]

namespace PathSystem

variable (P : PathSystem G J)

theorem edges_disjoint : Pairwise fun i j ↦ Disjoint (P.path i).edgeSet (P.path j).edgeSet := by
  intro i j hij
  refine Set.disjoint_left.mpr fun {e} hi hj ↦ ?_
  exact hij ((P.uniquePath e ((P.path i).edges_subset_edgeSet hi)).unique hi hj)

/-- Every vertex of a path in the partition is supported, including its endpoints. -/
theorem support_subset (i : J) {x : V} (hx : x ∈ (P.path i).support) : x ∈ G.support :=
  mem_support_of_mem_walk_support _ (P.nontrivial i) hx

/-- Supremum of all original path graphs: an equality on the ambient vertex type, not a bound. -/
theorem sup_pathGraph [Fintype J] : Finset.univ.sup (fun i ↦ pathGraph (P.path i)) = G := by
  classical
  refine le_antisymm (Finset.sup_le fun i _ ↦ (P.path i).toSubgraph.spanningCoe_le) ?_
  apply edgeSet_subset_edgeSet.mp
  intro e he
  obtain ⟨i, hi, -⟩ := P.uniquePath e he
  apply edgeSet_mono (Finset.le_sup (f := fun j ↦ pathGraph (P.path j)) (Finset.mem_univ i))
  simpa only [edgeSet_pathGraph, Walk.mem_edgeSet] using hi

/-- Close just the jobs in `s`. Only their used return edges must avoid `G`;
unused edges of `K` may coincide with original edges. -/
theorem close_paths_finset [Fintype V] (s : Finset J) (p : ∀ i, K.Walk (P.dst i) (P.src i))
    (hGK : ∀ i ∈ s, Disjoint G.edgeSet (p i).edgeSet) (hp : ∀ i ∈ s, (p i).IsPath)
    (hsep : ∀ i ∈ s, ∀ x ∈ (p i).support, x ∈ (P.path i).support → x = P.src i ∨ x = P.dst i)
    (hpair : (s : Set J).PairwiseDisjoint (fun i ↦ (p i).edgeSet)) :
    Bounded (s.sup (fun i ↦ pathGraph (P.path i)) ⊔ s.sup (fun i ↦ pathGraph (p i))) s.card := by
  classical
  let A i := pathGraph (P.path i)
  let B i := pathGraph (p i)
  have hab (i j : J) (hj : j ∈ s) : Disjoint (A i) (B j) := by
    apply disjoint_edgeSet.mp
    rw [show (B j).edgeSet = _ from edgeSet_pathGraph (p j)]
    exact (hGK j hj).mono_left (edgeSet_mono (P.path i).toSubgraph.spanningCoe_le)
  have hd : (s : Set J).PairwiseDisjoint (A ⊔ B) := by
    intro i hi j hj hij
    change Disjoint (A i ⊔ B i) (A j ⊔ B j)
    rw [disjoint_sup_left, disjoint_sup_right, disjoint_sup_right]
    refine ⟨⟨?_, hab i j hj⟩, ⟨(hab j i hi).symm, ?_⟩⟩
    · apply disjoint_edgeSet.mp
      simpa only [A, edgeSet_pathGraph] using P.edges_disjoint hij
    · apply disjoint_edgeSet.mp
      simpa only [B, edgeSet_pathGraph] using hpair hi hj hij
  have hB (i : J) (hi : i ∈ s) : Bounded ((A ⊔ B) i) 1 :=
    bounded_two_paths (P.path i) (p i) (P.simple i) (P.nontrivial i) (hp i hi)
      ((hGK i hi).mono_left (P.path i).edges_subset_edgeSet) (hsep i hi)
  simpa only [Finset.sup_sup, Finset.sum_const, nsmul_one, Nat.cast_id] using
    Bounded.finset_sup s (A ⊔ B) (fun _ ↦ 1) hB hd

/-- Whole-partition form for use when only the *used* edges, not the ambient graphs, are disjoint. -/
theorem close_paths_of_used_disjoint [Fintype V] [Fintype J] (p : ∀ i, K.Walk (P.dst i) (P.src i))
    (hGK : ∀ i, Disjoint G.edgeSet (p i).edgeSet) (hp : ∀ i, (p i).IsPath)
    (hsep : ∀ i, ∀ x ∈ (p i).support, x ∈ (P.path i).support → x = P.src i ∨ x = P.dst i)
    (hpair : Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) :
    Bounded (G ⊔ Finset.univ.sup (fun i ↦ pathGraph (p i))) (Fintype.card J) := by
  have h := P.close_paths_finset Finset.univ p (fun i _ ↦ hGK i) (fun i _ ↦ hp i)
    (fun i _ ↦ hsep i) (fun _ _ _ _ hij ↦ hpair hij)
  rwa [P.sup_pathGraph, Finset.card_univ] at h

/-- Close an exact partition of `G` by pairwise edge-disjoint return paths in `K`.
The resulting graph consists of exactly `G` and the used return edges. -/
theorem close_paths [Fintype V] [Fintype J] (p : ∀ i, K.Walk (P.dst i) (P.src i))
    (hGK : Disjoint G K) (hp : ∀ i, (p i).IsPath)
    (hsep : ∀ i, ∀ x ∈ (p i).support, x ∈ (P.path i).support → x = P.src i ∨ x = P.dst i)
    (hpair : Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) :
    Bounded (G ⊔ Finset.univ.sup (fun i ↦ pathGraph (p i))) (Fintype.card J) :=
  P.close_paths_of_used_disjoint p
    (fun i ↦ (disjoint_edgeSet.mpr hGK).mono_right (p i).edges_subset_edgeSet) hp hsep hpair

/-- Block/reservoir interface. Original edges lie inside `B ∖ Z`, all routing edges touch
`U ⊆ Z`, and all internal vertices of each return path lie in `U`. The edge hypothesis also
handles length-one returns, where a condition on internal vertices alone would be vacuous. -/
theorem close_paths_in_block [Fintype V] [Fintype J] (B Z U : Finset V)
    (p : ∀ i, K.Walk (P.dst i) (P.src i)) (hG : G.support ⊆ (B : Set V) \ (Z : Set V))
    (hUZ : U ⊆ Z) (hK : ∀ x y, K.Adj x y → x ∈ U ∨ y ∈ U) (hp : ∀ i, (p i).IsPath)
    (hin : ∀ i, ∀ x ∈ (p i).support, x ≠ P.dst i → x ≠ P.src i → x ∈ U)
    (hpair : Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) :
    Bounded (G ⊔ Finset.univ.sup (fun i ↦ pathGraph (p i))) (Fintype.card J) := by
  have avoid {x : V} (hx : x ∈ G.support) (hu : x ∈ U) := (hG hx).2 (hUZ hu)
  apply P.close_paths p (SimpleGraph.disjoint_left.mpr ?_) hp ?_ hpair
  · intro x y hg hk
    exact (hK x y hk).elim (avoid hg.left_mem_support) (avoid hg.right_mem_support)
  · intro i x hx hx'
    by_contra! h
    exact avoid (P.support_subset i hx') (hin i x hx h.2 h.1)

/-- Push a path partition along an injective homomorphism onto all edges.
The target may have extra isolated vertices. -/
def mapOntoEdges {W : Type*} {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    (hcov : Sym2.map f '' G.edgeSet = H.edgeSet) : PathSystem H J where
  src i := f (P.src i)
  dst i := f (P.dst i)
  path i := (P.path i).map f
  simple i := (P.simple i).map hf
  nontrivial i h := P.nontrivial i ((Walk.nil_map_iff f).mp h)
  uniquePath e he := by
    obtain ⟨d, hd, rfl⟩ := hcov.symm ▸ he
    have hm (i : J) : Sym2.map f d ∈ ((P.path i).map f).edges ↔ d ∈ (P.path i).edges := by
      rw [Walk.edges_map, List.mem_map]
      exact ⟨fun ⟨d', h, heq⟩ ↦ Sym2.map.injective hf heq ▸ h, fun h ↦ ⟨_, h, rfl⟩⟩
    simpa only [hm] using P.uniquePath d hd

end PathSystem

open Classical in
/-- Localize the path count to a finite support bound. This does not require the ambient `V`
to be finite: pack the induced graph on `B` and send its paths back along the inclusion. -/
theorem bounded_paths_supported (G : SimpleGraph V) (B : Finset V) (hB : G.support ⊆ B) :
    ∃ (I : Type u) (_ : Fintype I) (P : PathSystem G I),
      (∀ v, (Finset.univ.filter (fun i ↦ P.src i = v)).card ≤ 4 ∧
            (Finset.univ.filter (fun i ↦ P.dst i = v)).card ≤ 4) ∧
        Fintype.card I ≤ 4 * B.card := by
  classical
  let e : G.induce (B : Set V) ↪g G := Embedding.induce _
  have hcov : Sym2.map e.toHom '' (G.induce (B : Set V)).edgeSet = G.edgeSet :=
    (edgeSet_map (Function.Embedding.subtype _) (G.induce (B : Set V))).symm.trans
      (congrArg edgeSet ((G.spanningCoe_induce_eq_self (B : Set V)).mpr hB))
  obtain ⟨I, _, P, hload, hcard⟩ := bounded_paths (G.induce (B : Set V))
  refine ⟨I, inferInstance, P.mapOntoEdges e.toHom e.injective hcov, ?_, ?_⟩
  · have lift_load (f : I → B) (hf : ∀ z, (Finset.univ.filter (fun i ↦ f i = z)).card ≤ 4)
        (v : V) : (Finset.univ.filter (fun i ↦ (f i : V) = v)).card ≤ 4 := by
      by_cases hv : v ∈ B
      · have heq : (Finset.univ.filter (fun i ↦ (f i : V) = v)) =
            Finset.univ.filter (fun i ↦ f i = ⟨v, hv⟩) :=
          Finset.filter_congr fun i _ ↦ @Subtype.coe_inj V (· ∈ B) (f i) ⟨v, hv⟩
        exact heq ▸ hf ⟨v, hv⟩
      · rw [Finset.filter_false_of_mem (p := fun i ↦ (f i : V) = v)
          (fun i _ h ↦ hv (h ▸ (f i).property))]
        simp
    intro v
    constructor
    · apply lift_load P.src _ v
      intro z
      convert! (hload z).1 using 2
      congr 2
    · apply lift_load P.dst _ v
      intro z
      convert! (hload z).2 using 2
      congr 2
  · exact hcard.trans_eq (congrArg (4 * ·) (Fintype.card_coe B))

end EGPaths
