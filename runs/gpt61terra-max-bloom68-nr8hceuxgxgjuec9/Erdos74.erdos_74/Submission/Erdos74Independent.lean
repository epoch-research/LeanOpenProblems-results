import Submission.Spec
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Logic.Denumerable

/-!
# Independent reductions for Erdős 74

These results analyze the definitions in `Submission.Spec` and reduce the
proposition to countable, monotone-budget and induced-subgraph forms. References
to `Erdos74.erdos_74` via `type_of%` use its statement, not its proof. Neither
sorry-backed assertion from the specification is invoked.

The auxiliary minimum has an infinite-edge-set caveat: `Set.ncard` reports zero
for infinite sets. The supremum in the specification ranges over finite-vertex
subgraphs, where the deletion sets are genuinely finite.
-/

open Filter SimpleGraph
open scoped Topology Real

namespace Independent74

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Deleting all edges always yields a bipartite graph. -/
lemma delete_all_bipartite (A : G.Subgraph) : (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro x y h
  change A.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ A.edgeSet at h
  exact False.elim (h.2 (by simpa only [Subgraph.mem_edgeSet] using h.1))

/-- This set is nonempty even for infinite graphs. -/
lemma distances_nonempty (A : G.Subgraph) :
    (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  exact ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

lemma dist_le_all_edges (A : G.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := by
  apply Nat.sInf_le
  exact ⟨A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

/-- A genuine defect in the unrestricted auxiliary definition: deleting an infinite
edge set is registered as deleting zero edges. -/
lemma infinite_edge_dist_zero (A : G.Subgraph) (h : A.edgeSet.Infinite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A = 0 := by
  exact Nat.eq_zero_of_le_zero <| (dist_le_all_edges A).trans (le_of_eq h.ncard)

/-- Finite vertices prevent the above defect for every subgraph considered by `sSup`. -/
lemma edge_set_finite (A : G.Subgraph) (h : A.verts.Finite) : A.edgeSet.Finite := by
  let : Finite A.verts := h
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite A.coe.edgeSet).image _

/-- A coarse uniform bound suffices; it does not depend on the ambient universe or graph. -/
lemma edges_le_verts_sq (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  let : Finite A.verts := h
  let f : A.verts × A.verts → Sym2 V := fun p => s(p.1.1, p.2.1)
  have hsub : A.edgeSet ⊆ Set.range f := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have hxy : A.Adj x y := by simpa only [Subgraph.mem_edgeSet] using he
      exact ⟨(⟨x, A.edge_vert hxy⟩, ⟨y, A.edge_vert hxy.symm⟩), rfl⟩
  calc
    A.edgeSet.ncard ≤ (Set.range f).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range f)
    _ ≤ (Set.univ : Set (A.verts × A.verts)).ncard := by
      simpa only [Set.image_univ] using
        (Set.ncard_image_le (f := f) (s := (Set.univ : Set (A.verts × A.verts)))
          (Set.toFinite _))
    _ = A.verts.ncard ^ 2 := by
      simp only [Set.ncard_univ, Nat.card_prod, Nat.card_coe_set_eq, pow_two]

/-- The natural-valued supremum is never being applied to an unbounded set. -/
lemma subgraph_distances_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hcard, hfin, rfl⟩
  exact (dist_le_all_edges A).trans (hcard ▸ edges_le_verts_sq A hfin)

lemma max_dist_le_sq (G : SimpleGraph V) (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ n ^ 2 := by
  apply csSup_le'
  rintro k ⟨A, hcard, hfin, rfl⟩
  exact (dist_le_all_edges A).trans (hcard ▸ edges_le_verts_sq A hfin)

/-- Every n-vertex subgraph's minimum is actually controlled by the supremum. -/
lemma min_le_max (A : G.Subgraph) (hfin : A.verts.Finite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G A.verts.ncard := by
  apply le_csSup (subgraph_distances_bdd G A.verts.ncard)
  exact ⟨A, rfl, hfin, rfl⟩

/-- With finite vertices, the infimum is attained by a genuinely finite deletion set. -/
lemma min_attained (A : G.Subgraph) (hfin : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E.Finite ∧ E ⊆ A.edgeSet ∧
      (A.deleteEdges E).coe.IsBipartite ∧
      E.ncard = Erdos74.SimpleGraph.minEdgeDistToBipartite A := by
  have hmem := Nat.sInf_mem (distances_nonempty A)
  obtain ⟨E, hsub, hbip, heq⟩ := hmem
  exact ⟨E, (edge_set_finite A hfin).subset hsub, hsub, hbip, heq⟩

/-- For finite subgraphs, distance zero has its ordinary meaning. -/
lemma finite_dist_zero_iff (A : G.Subgraph) (hfin : A.verts.Finite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A = 0 ↔ A.coe.IsBipartite := by
  constructor
  · intro hzero
    obtain ⟨E, hEfin, _, hbip, heq⟩ := min_attained A hfin
    have hE0 : E.ncard = 0 := heq.trans hzero
    have hE : E = ∅ := (Set.ncard_eq_zero hEfin).mp hE0
    subst E
    obtain ⟨col⟩ := hbip
    refine ⟨SimpleGraph.Coloring.mk (fun v => col v) ?_⟩
    intro x y hxy
    apply col.valid
    change A.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ (∅ : Set (Sym2 V))
    exact ⟨hxy, by simp⟩
  · intro hbip
    have hdeleted : (A.deleteEdges ∅).coe.IsBipartite := by
      obtain ⟨col⟩ := hbip
      refine ⟨SimpleGraph.Coloring.mk (fun v => col v) ?_⟩
      intro x y hxy
      apply col.valid
      exact hxy.1
    have hmem : (0 : ℕ) ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
      refine ⟨∅, Set.empty_subset _, hdeleted, ?_⟩
      simp
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)

lemma max_zero_iff_all_bipartite (G : SimpleGraph V) (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0 ↔
      ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard = n → A.coe.IsBipartite := by
  constructor
  · intro hmax A hfin hcard
    have hle := min_le_max A hfin
    rw [hcard, hmax] at hle
    exact (finite_dist_zero_iff A hfin).mp (Nat.eq_zero_of_le_zero hle)
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply csSup_le'
    rintro _ ⟨A, hcard, hfin, rfl⟩
    rw [(finite_dist_zero_iff A hfin).mpr (h A hfin hcard)]

/-- Replacing any subgraph by the induced graph on the same vertices cannot lower
its bipartite-deletion distance. -/
lemma induced_distance_ge (A : G.Subgraph) (hfin : A.verts.Finite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
      Erdos74.SimpleGraph.minEdgeDistToBipartite ((⊤ : G.Subgraph).induce A.verts) := by
  let B : G.Subgraph := (⊤ : G.Subgraph).induce A.verts
  have hfinB : B.verts.Finite := hfin
  obtain ⟨E, hEfin, hEsub, hbip, heq⟩ := min_attained B hfinB
  let E' : Set (Sym2 V) := E ∩ A.edgeSet
  have hbipA : (A.deleteEdges E').coe.IsBipartite := by
    apply SimpleGraph.Colorable.mono_left (G' := (B.deleteEdges E).coe) _ hbip
    intro x y hxy
    change A.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ E ∩ A.edgeSet at hxy
    change (x.1 ∈ A.verts ∧ y.1 ∈ A.verts ∧ G.Adj x.1 y.1) ∧ s(x.1, y.1) ∉ E
    refine ⟨⟨x.2, y.2, A.adj_sub hxy.1⟩, ?_⟩
    intro he
    exact hxy.2 ⟨he, (Subgraph.mem_edgeSet).2 hxy.1⟩
  have hE' : E' ⊆ A.edgeSet := Set.inter_subset_right
  have hmem : E'.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
    ⟨E', hE', hbipA, rfl⟩
  calc
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ E'.ncard := Nat.sInf_le hmem
    _ ≤ E.ncard := Set.ncard_le_ncard Set.inter_subset_left hEfin
    _ = Erdos74.SimpleGraph.minEdgeDistToBipartite B := heq

/-- Exact intended meaning: the supremum bound is equivalent to the deletion
property for every finite, not-necessarily-induced, n-vertex subgraph. -/
lemma max_bound_iff (G : SimpleGraph V) (n k : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ k ↔
      ∀ A : G.Subgraph, A.verts.ncard = n → A.verts.Finite →
        ∃ E : Set (Sym2 V), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ k := by
  constructor
  · intro hmax A hcard hfin
    obtain ⟨E, hEfin, hEsub, hbip, heq⟩ := min_attained A hfin
    refine ⟨E, hEfin, hEsub, hbip, ?_⟩
    rw [heq]
    have h := min_le_max A hfin
    rw [hcard] at h
    exact h.trans hmax
  · intro h
    apply csSup_le'
    rintro x ⟨A, hcard, hfin, rfl⟩
    obtain ⟨E, _, hEsub, hbip, hEcard⟩ := h A hcard hfin
    have hm : E.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
      ⟨E, hEsub, hbip, rfl⟩
    exact (Nat.sInf_le hm).trans hEcard

/-- It is equivalent even if the right side only mentions induced subgraphs. -/
lemma max_bound_iff_induced (G : SimpleGraph V) (n k : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ k ↔
      ∀ A : G.Subgraph, A.verts.ncard = n → A.verts.Finite → A.IsInduced →
        ∃ E : Set (Sym2 V), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ k := by
  constructor
  · intro h A hc hf _
    exact (max_bound_iff G n k).mp h A hc hf
  · intro hind
    apply (max_bound_iff G n k).mpr
    intro A hc hf
    let B : G.Subgraph := (⊤ : G.Subgraph).induce A.verts
    have hB : B.IsInduced := (Subgraph.isInduced_iff_exists_eq_induce_top B).mpr ⟨A.verts, rfl⟩
    obtain ⟨E, _, hEsub, hbip, hEcard⟩ := hind B hc hf hB
    have hm : E.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite B :=
      ⟨E, hEsub, hbip, rfl⟩
    have hminB : Erdos74.SimpleGraph.minEdgeDistToBipartite B ≤ k :=
      (Nat.sInf_le hm).trans hEcard
    have hminA := (induced_distance_ge A hf).trans hminB
    obtain ⟨E', hE'fin, hE'sub, hbip', heq⟩ := min_attained A hf
    exact ⟨E', hE'fin, hE'sub, hbip', heq ▸ hminA⟩

/-- A graph with infinite chromatic number necessarily has an infinite vertex type. -/
lemma vertices_infinite_of_chromatic_top (h : G.chromaticNumber = ⊤) : Infinite V := by
  by_contra hn
  let : Finite V := Finite.of_not_infinite hn
  let : Fintype V := Fintype.ofFinite V
  have hc := (SimpleGraph.colorable_of_fintype G).chromaticNumber_le
  rw [h] at hc
  simp at hc

/-- Infinite chromaticity ensures the set over which the supremum is taken is nonempty. -/
lemma subgraph_distances_nonempty (G : SimpleGraph V) (h : G.chromaticNumber = ⊤) (n : ℕ) :
    (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n).Nonempty := by
  let : Infinite V := vertices_infinite_of_chromatic_top h
  obtain ⟨S, _, hfin, hcard⟩ := (Set.infinite_univ : (Set.univ : Set V).Infinite).exists_subset_ncard_eq n
  let A : G.Subgraph := (⊤ : G.Subgraph).induce S
  exact ⟨Erdos74.SimpleGraph.minEdgeDistToBipartite A, A, hcard, hfin, rfl⟩

/-- Consequently, for infinite-chromatic graphs the maximum is attained, for every n. -/
lemma max_attained (G : SimpleGraph V) (h : G.chromaticNumber = ⊤) (n : ℕ) :
    ∃ A : G.Subgraph, A.verts.ncard = n ∧ A.verts.Finite ∧
      Erdos74.SimpleGraph.minEdgeDistToBipartite A =
        Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n := by
  have hm := Nat.sSup_mem (subgraph_distances_nonempty G h n) (subgraph_distances_bdd G n)
  obtain ⟨A, hcard, hfin, heq⟩ := hm
  exact ⟨A, hcard, hfin, heq⟩

/-- Compactness: an infinite-chromatic graph has a finite subgraph that cannot be
colored with k colors, for each k. -/
lemma finite_witness_of_chromatic_top (h : G.chromaticNumber = ⊤) (k : ℕ) :
    ∃ A : G.Subgraph, A.verts.Finite ∧ ¬A.coe.Colorable k := by
  classical
  by_contra hn
  push Not at hn
  have hc : G.Colorable k :=
    nonempty_hom_of_forall_finite_subgraph_hom
      (F := completeGraph (Fin k)) (fun A hf => (hn A hf).some)
  have hle := hc.chromaticNumber_le
  rw [h] at hle
  simp at hle

/-- Compactness plus countable choice gives an infinite-chromatic induced graph
on a countable vertex set, in any initial universe. -/
lemma countable_witness_of_chromatic_top (h : G.chromaticNumber = ⊤) :
    ∃ S : Set V, S.Countable ∧ (G.induce S).chromaticNumber = ⊤ := by
  classical
  choose A hfin hno using finite_witness_of_chromatic_top h
  let S : Set V := ⋃ k, (A k).verts
  refine ⟨S, Set.countable_iUnion (fun k => (hfin k).countable), ?_⟩
  by_contra hc
  obtain ⟨k, hcol⟩ := chromaticNumber_ne_top_iff_exists.mp hc
  have hm : (A k).coe →g G.induce S :=
    { toFun := fun v => ⟨v.1, Set.mem_iUnion.mpr ⟨k, v.2⟩⟩
      map_rel' := fun hxy => (A k).adj_sub hxy }
  exact hno k (hcol.of_hom hm)

/-- Extremal distances are hereditary under injective graph embeddings, even
when the codomain's universe is different. -/
lemma embedding_preserves_max {W : Type*} {H : SimpleGraph W} (e : H ↪g G) (n k : ℕ)
    (hG : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ k) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ k := by
  classical
  apply (max_bound_iff H n k).mpr
  intro A hcard hfin
  let B : G.Subgraph := A.map e.toHom
  have hfinB : B.verts.Finite := hfin.image e
  have hcardB : B.verts.ncard = n := by
    change (e '' A.verts).ncard = n
    rw [Set.ncard_image_of_injective _ e.injective]
    exact hcard
  obtain ⟨E, hEfin, hEsub, hbip, hEcard⟩ := (max_bound_iff G n k).mp hG B hcardB hfinB
  let E' : Set (Sym2 W) := Sym2.map e ⁻¹' E ∩ A.edgeSet
  have hfinE' : E'.Finite := (edge_set_finite A hfin).subset Set.inter_subset_right
  have hE'card : E'.ncard ≤ E.ncard := by
    apply Set.ncard_le_ncard_of_injOn (Sym2.map e) _ (Sym2.map.injective e.injective).injOn hEfin
    intro x hx
    exact hx.1
  have hhom : (A.deleteEdges E').coe →g (B.deleteEdges E).coe :=
    { toFun := fun v => ⟨e v.1, ⟨v.1, v.2, rfl⟩⟩
      map_rel' := by
        intro x y hxy
        change A.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ E' at hxy
        change B.Adj (e x.1) (e y.1) ∧ s(e x.1, e y.1) ∉ E
        refine ⟨⟨x.1, y.1, hxy.1, rfl, rfl⟩, ?_⟩
        intro he
        apply hxy.2
        exact ⟨he, (Subgraph.mem_edgeSet).2 hxy.1⟩ }
  exact ⟨E', hfinE', Set.inter_subset_right, hbip.of_hom hhom, hE'card.trans hEcard⟩

/-- Any witness in an arbitrary universe has a witness on the natural numbers.
This uses compactness, countable choice, and the heredity lemma above. -/
lemma nat_witness_of_any_universe (f : ℕ → ℕ) (hχ : G.chromaticNumber = ⊤)
    (hG : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) :
    ∃ H : SimpleGraph ℕ, H.chromaticNumber = ⊤ ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ f n := by
  classical
  obtain ⟨S, hScount, hSχ⟩ := countable_witness_of_chromatic_top hχ
  let : Countable S := hScount
  let : Infinite S := vertices_infinite_of_chromatic_top hSχ
  let e : ℕ ≃ S := Classical.choice (inferInstance : Nonempty (ℕ ≃ S))
  let H : SimpleGraph ℕ := (G.induce S).comap e
  have hHχ : H.chromaticNumber = ⊤ := by
    calc
      H.chromaticNumber = (G.induce S).chromaticNumber :=
        chromaticNumber_congr (SimpleGraph.Iso.comap e (G.induce S))
      _ = ⊤ := hSχ
  let emb : H ↪g G := (SimpleGraph.Embedding.induce S).comp
    (SimpleGraph.Embedding.comap e.toEmbedding (G.induce S))
  refine ⟨H, hHχ, ?_⟩
  intro n
  exact embedding_preserves_max emb n (f n) (hG n)

/-- A witness on ℕ can be lifted into an arbitrary `Type u`. -/
lemma ulift_witness_from_nat (f : ℕ → ℕ) {H : SimpleGraph ℕ} (hχ : H.chromaticNumber = ⊤)
    (hH : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ f n) :
    ∃ (U : Type u) (J : SimpleGraph U), J.chromaticNumber = ⊤ ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite J n ≤ f n := by
  let e : ULift.{u} ℕ ≃ ℕ :=
    { toFun := ULift.down, invFun := ULift.up
      left_inv := fun x => by cases x; rfl
      right_inv := fun _ => rfl }
  let J : SimpleGraph (ULift.{u} ℕ) := H.comap e
  refine ⟨ULift.{u} ℕ, J, ?_, ?_⟩
  · exact (chromaticNumber_congr (SimpleGraph.Iso.comap e H)).trans hχ
  · intro n
    exact embedding_preserves_max (SimpleGraph.Embedding.comap e.toEmbedding H) n (f n) (hH n)

/-- The existential graph claim is independent of the chosen universe: it is
equivalent, in every universe, to asking for a graph on ℕ. -/
lemma universe_equiv_nat (f : ℕ → ℕ) :
    (∃ (U : Type u) (J : SimpleGraph U), J.chromaticNumber = ⊤ ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite J n ≤ f n) ↔
    (∃ H : SimpleGraph ℕ, H.chromaticNumber = ⊤ ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ f n) := by
  constructor
  · rintro ⟨_, _, hχ, hG⟩
    exact nat_witness_of_any_universe f hχ hG
  · rintro ⟨_, hχ, hH⟩
    exact ulift_witness_from_nat f hχ hH

/-- Every divergent function admits a monotone divergent minorant. Thus dropping
monotonicity from the problem's f quantifier does not by itself create a counterexample. -/
noncomputable def tailMinorant (f : ℕ → ℕ) (n : ℕ) : ℕ := sInf (f '' Set.Ici n)

lemma tail_nonempty (f : ℕ → ℕ) (n : ℕ) : (f '' Set.Ici n).Nonempty :=
  ⟨f n, n, by simp, rfl⟩

lemma tailMinorant_le (f : ℕ → ℕ) (n : ℕ) : tailMinorant f n ≤ f n :=
  Nat.sInf_le ⟨n, by simp, rfl⟩

lemma tailMinorant_mono (f : ℕ → ℕ) : Monotone (tailMinorant f) := by
  intro a b hab
  obtain ⟨m, hm, heq⟩ := Nat.sInf_mem (tail_nonempty f b)
  apply Nat.sInf_le
  exact ⟨m, hab.trans hm, heq⟩

lemma tailMinorant_tendsto (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    Tendsto (tailMinorant f) atTop atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hf B
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨m, hm, heq⟩ := Nat.sInf_mem (tail_nonempty f n)
  have h := hN m (hn.trans hm)
  rw [heq] at h
  exact h

lemma monotone_divergent_minorant (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    ∃ g : ℕ → ℕ, Monotone g ∧ Tendsto g atTop atTop ∧ ∀ n, g n ≤ f n :=
  ⟨tailMinorant f, tailMinorant_mono f, tailMinorant_tendsto f hf, tailMinorant_le f⟩

/-- Formally, arbitrary divergent functions are equivalent to monotone divergent
functions for the existence assertion; finite initial zeros are not discarded. -/
def NatWitness (f : ℕ → ℕ) : Prop :=
  ∃ H : SimpleGraph ℕ, H.chromaticNumber = ⊤ ∧
    ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ f n

lemma all_f_iff_monotone_f :
    (∀ f : ℕ → ℕ, Tendsto f atTop atTop → NatWitness f) ↔
    (∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop → NatWitness f) := by
  constructor
  · intro hall f _ hf
    exact hall f hf
  · intro hm f hf
    obtain ⟨g, hgmono, hgtend, hgf⟩ := monotone_divergent_minorant f hf
    obtain ⟨H, hχ, hH⟩ := hm g hgmono hgtend
    exact ⟨H, hχ, fun n => (hH n).trans (hgf n)⟩

/-- An explicit non-aggregated version of the intended finite-graph property. -/
def NatInducedWitness (f : ℕ → ℕ) : Prop :=
  ∃ H : SimpleGraph ℕ, H.chromaticNumber = ⊤ ∧
    ∀ A : H.Subgraph, A.verts.Finite → A.IsInduced →
      ∃ E : Set (Sym2 ℕ), E.Finite ∧ E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard

lemma nat_witness_iff_induced (f : ℕ → ℕ) : NatWitness f ↔ NatInducedWitness f := by
  constructor
  · rintro ⟨H, hχ, hH⟩
    refine ⟨H, hχ, ?_⟩
    intro A hfin hind
    exact (max_bound_iff_induced H A.verts.ncard (f A.verts.ncard)).mp
      (hH A.verts.ncard) A rfl hfin hind
  · rintro ⟨H, hχ, hH⟩
    refine ⟨H, hχ, ?_⟩
    intro n
    apply (max_bound_iff_induced H n (f n)).mpr
    intro A hcard hfin hind
    simpa only [hcard] using hH A hfin hind

/-- Equivalence with the actual stated proposition (not with its sorry-backed
proof): the choice of universe does not change the problem. -/
lemma formal_spec_iff_nat :
    (type_of% @Erdos74.erdos_74.{u}) ↔
      (∀ f : ℕ → ℕ, Tendsto f atTop atTop → NatWitness f) := by
  constructor
  · intro h f hf
    exact (universe_equiv_nat.{u} f).mp (h f hf)
  · intro h f hf
    exact (universe_equiv_nat.{u} f).mpr (h f hf)

/-- The actual specification is equivalently the monotone-f natural-vertex version. -/
lemma formal_spec_iff_monotone_nat :
    (type_of% @Erdos74.erdos_74.{u}) ↔
      (∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop → NatWitness f) :=
  formal_spec_iff_nat.{u}.trans all_f_iff_monotone_f

/-- A graph-theoretic normal form of the original proposition, with no natural
infima or suprema and no higher-universe quantification left. -/
lemma formal_spec_iff_induced_property :
    (type_of% @Erdos74.erdos_74.{u}) ↔
      (∀ f : ℕ → ℕ, Tendsto f atTop atTop → NatInducedWitness f) := by
  rw [formal_spec_iff_nat.{u}]
  constructor
  · intro h f hf
    exact (nat_witness_iff_induced f).mp (h f hf)
  · intro h f hf
    exact (nat_witness_iff_induced f).mpr (h f hf)

/-- A separate documentation edge case: the supremum is zero when there are no
n-vertex subgraphs, but is not the distance of any such subgraph. -/
lemma empty_graph_one_vertex_distances_empty :
    Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite (⊥ : SimpleGraph Empty) 1 = ∅ := by
  ext k
  constructor
  · rintro ⟨A, hcard, _, _⟩
    have hverts : A.verts = ∅ := by
      ext x
      exact isEmptyElim x
    simp [hverts] at hcard
  · simp

lemma empty_graph_max_one_zero :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (⊥ : SimpleGraph Empty) 1 = 0 := by
  simp [Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite,
    empty_graph_one_vertex_distances_empty]

/-- Arbitrarily long finite stretches of zeros are permitted by the limit hypothesis. -/
def initialZeros (N n : ℕ) : ℕ := if n ≤ N then 0 else n

lemma initialZeros_tendsto (N : ℕ) : Tendsto (initialZeros N) atTop atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro b
  refine ⟨max (N + 1) b, ?_⟩
  intro n hn
  have hnot : ¬n ≤ N := by omega
  simp [initialZeros, hnot]
  omega

lemma initialZeros_eq_zero (N n : ℕ) (h : n ≤ N) : initialZeros N n = 0 := by
  simp [initialZeros, h]

/-- Every *fixed* infinite-chromatic graph is defeated by some divergent f,
but f in this lemma depends on G. This is not the quantifier order of the spec. -/
lemma some_divergent_f_defeats_graph (hχ : G.chromaticNumber = ⊤) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ¬ ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  obtain ⟨A, hfin, hnot⟩ := finite_witness_of_chromatic_top hχ 2
  let n := A.verts.ncard
  refine ⟨initialZeros n, initialZeros_tendsto n, ?_⟩
  intro hall
  have hmax : Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa [initialZeros] using hall n
  have hbip := (max_zero_iff_all_bipartite G n).mp hmax A hfin rfl
  exact hnot hbip

/-- A single fixed G cannot work for all f, but the actual theorem permits G to
be chosen after f. -/
lemma no_single_graph_works_for_all_f (hχ : G.chromaticNumber = ⊤) :
    ¬ (∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) := by
  intro hall
  obtain ⟨f, hf, hbad⟩ := some_divergent_f_defeats_graph hχ
  exact hbad (hall f hf)

/-- An explicit infinite, non-bipartite auxiliary input with recorded distance 0. -/
lemma complete_nat_edgeSet_infinite :
    (⊤ : (⊤ : SimpleGraph ℕ).Subgraph).edgeSet.Infinite := by
  let f : ℕ → Sym2 ℕ := fun n => s(0, n + 1)
  have hinj : Function.Injective f := by
    intro m n h
    simp only [f, Sym2.eq_iff] at h
    omega
  apply Set.infinite_of_injective_forall_mem hinj
  intro n
  change (⊤ : SimpleGraph ℕ).Adj 0 (n + 1)
  simp

lemma complete_nat_not_bipartite :
    ¬ (⊤ : (⊤ : SimpleGraph ℕ).Subgraph).coe.IsBipartite := by
  let A : (⊤ : SimpleGraph ℕ).Subgraph := ⊤
  let : Infinite A.verts := by
    apply Set.infinite_coe_iff.mpr
    simpa [A] using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
  have heq : A.coe = (⊤ : SimpleGraph A.verts) := by
    ext x y
    simp [A, SimpleGraph.top_adj, Subtype.ext_iff]
  intro h
  have hc := h.chromaticNumber_le
  change A.coe.chromaticNumber ≤ (2 : ℕ∞) at hc
  rw [heq, chromaticNumber_top_eq_top_of_infinite A.verts] at hc
  simp at hc

lemma complete_nat_bad_dist :
    Erdos74.SimpleGraph.minEdgeDistToBipartite (⊤ : (⊤ : SimpleGraph ℕ).Subgraph) = 0 ∧
      ¬ (⊤ : (⊤ : SimpleGraph ℕ).Subgraph).coe.IsBipartite :=
  ⟨infinite_edge_dist_zero _ complete_nat_edgeSet_infinite, complete_nat_not_bipartite⟩

/-- In fact, no finite deletion set makes the infinite complete graph bipartite,
although the auxiliary minimum reports zero. -/
lemma complete_nat_no_finite_deletion (E : Set (Sym2 ℕ)) (hE : E.Finite) :
    ¬ ((⊤ : (⊤ : SimpleGraph ℕ).Subgraph).deleteEdges E).coe.IsBipartite := by
  classical
  let T : Set ℕ := ⋃ e ∈ E, (↑e.toFinset : Set ℕ)
  have hT : T.Finite := hE.biUnion (fun e _ => e.toFinset.finite_toSet)
  obtain ⟨a, ha⟩ := hT.exists_notMem
  obtain ⟨b, hb⟩ := (hT.insert a).exists_notMem
  obtain ⟨c, hc⟩ := ((hT.insert b).insert a).exists_notMem
  simp only [Set.mem_insert_iff, not_or] at hb hc
  have hab : a ≠ b := fun h => hb.1 h.symm
  have hac : a ≠ c := fun h => hc.1 h.symm
  have hbc : b ≠ c := fun h => hc.2.1 h.symm
  have absent : ∀ x, x ∉ T → ∀ y, s(x, y) ∉ E := by
    intro x hx y he
    apply hx
    dsimp [T]
    refine Set.mem_iUnion.mpr ⟨s(x, y), Set.mem_iUnion.mpr ⟨he, ?_⟩⟩
    simp [Sym2.mem_toFinset, Sym2.mem_iff]
  let A : (⊤ : SimpleGraph ℕ).Subgraph := ⊤
  let a' : A.verts := ⟨a, by simp [A]⟩
  let b' : A.verts := ⟨b, by simp [A]⟩
  let c' : A.verts := ⟨c, by simp [A]⟩
  have hab' : (A.deleteEdges E).coe.Adj a' b' := by
    change (⊤ : SimpleGraph ℕ).Adj a b ∧ s(a, b) ∉ E
    exact ⟨hab, absent a ha b⟩
  have hac' : (A.deleteEdges E).coe.Adj a' c' := by
    change (⊤ : SimpleGraph ℕ).Adj a c ∧ s(a, c) ∉ E
    exact ⟨hac, absent a ha c⟩
  have hbc' : (A.deleteEdges E).coe.Adj b' c' := by
    change (⊤ : SimpleGraph ℕ).Adj b c ∧ s(b, c) ∉ E
    exact ⟨hbc, absent b hb.2 c⟩
  intro hbi
  obtain ⟨col⟩ := hbi
  have h₁ : (col a').val ≠ (col b').val := fun he => col.valid hab' (Fin.ext he)
  have h₂ : (col a').val ≠ (col c').val := fun he => col.valid hac' (Fin.ext he)
  have h₃ : (col b').val ≠ (col c').val := fun he => col.valid hbc' (Fin.ext he)
  have ha' := (col a').isLt
  have hb' := (col b').isLt
  have hc' := (col c').isLt
  omega

/-- The infinite-edge loophole cannot trivialize the final supremum: the
three-vertex triangle in the same complete graph has strictly positive distance. -/
lemma complete_nat_max_three_pos :
    0 < Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (⊤ : SimpleGraph ℕ) 3 := by
  classical
  let G : SimpleGraph ℕ := ⊤
  let A : G.Subgraph := (⊤ : G.Subgraph).induce ({0, 1, 2} : Set ℕ)
  have hcard : A.verts.ncard = 3 := by
    simp [A]
  have hfin : A.verts.Finite := by
    simp [A]
  have hnonbip : ¬A.coe.IsBipartite := by
    let : Fintype A.verts := hfin.fintype
    have htop : A.coe = (⊤ : SimpleGraph A.verts) := by
      ext x y
      have hx : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by simpa [A] using x.2
      have hy : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 := by simpa [A] using y.2
      simp [A, G, SimpleGraph.top_adj, Subtype.ext_iff, hx, hy]
    have hc : Fintype.card A.verts = 3 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hcard
    intro hb
    have hle := hb.chromaticNumber_le
    rw [htop, chromaticNumber_top, hc] at hle
    norm_num at hle
  have hpos : 0 < Erdos74.SimpleGraph.minEdgeDistToBipartite A := by
    apply Nat.pos_of_ne_zero
    intro heq
    obtain ⟨E, hEfin, _, hbip, hEcard⟩ := min_attained A hfin
    rw [heq] at hEcard
    have hE : E = ∅ := (Set.ncard_eq_zero hEfin).mp hEcard
    subst E
    apply hnonbip
    obtain ⟨col⟩ := hbip
    refine ⟨SimpleGraph.Coloring.mk (fun v => col v) ?_⟩
    intro x y hxy
    apply col.valid
    change A.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ (∅ : Set (Sym2 ℕ))
    exact ⟨hxy, by simp⟩
  have hle := min_le_max A hfin
  rw [hcard] at hle
  exact hpos.trans_le hle

end Independent74
