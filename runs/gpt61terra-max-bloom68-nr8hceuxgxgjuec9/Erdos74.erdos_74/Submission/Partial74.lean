import Submission.Spec
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# A finite 3-chromatic approximation to Erdős problem 74

This file proves a finite-graph analogue of the statement in `Submission.Spec`.
It does not use either of the theorem statements in that file.
-/

open Filter SimpleGraph
open scoped Topology

namespace Partial74

/-- Apart from the wraparound edge, the cycle graph is the path graph. -/
lemma cycle_adj_path_or_wrap (k : ℕ) {u v : Fin (k + 3)}
    (h : (cycleGraph (k + 3)).Adj u v) :
    (pathGraph (k + 3)).Adj u v ∨
      (u = 0 ∧ v = -1) ∨ (v = 0 ∧ u = -1) := by
  have step {a b : Fin (k + 3)} (hab : a - b = 1) :
      (pathGraph (k + 3)).Adj a b ∨ (a = 0 ∧ b = -1) := by
    have heq : a = b + 1 := sub_eq_iff_eq_add'.mp hab
    have hval : a.val = if k + 3 ≤ b.val + 1 then b.val + 1 - (k + 3)
        else b.val + 1 := by
      rw [heq, Fin.val_add_eq_ite]
      simp
    split_ifs at hval with hwrap
    · right
      constructor
      · apply Fin.ext
        simp only [Fin.val_zero]
        have hb := b.isLt
        omega
      · apply Fin.ext
        rw [Fin.coe_neg_one]
        have hb := b.isLt
        omega
    · left
      rw [pathGraph_adj]
      exact Or.inr hval.symm
  rw [cycleGraph_adj] at h
  rcases h with h | h
  · rcases step h with hpath | hwrap
    · exact Or.inl hpath
    · exact Or.inr (Or.inl hwrap)
  · rcases step h with hpath | hwrap
    · exact Or.inl hpath.symm
    · exact Or.inr (Or.inr hwrap)

/-- Translating the cycle by `-c` puts the edge `{c,c-1}` at the wraparound. -/
def cutCycleHom (k : ℕ) (c : Fin (k + 3)) :
    (cycleGraph (k + 3)).deleteEdges {s(c, c - 1)} →g pathGraph (k + 3) where
  toFun x := x - c
  map_rel' {u v} h := by
    rw [SimpleGraph.deleteEdges_adj] at h
    have hcyc : (cycleGraph (k + 3)).Adj (u - c) (v - c) := by
      rw [cycleGraph_adj]
      have hh := cycleGraph_adj.mp h.1
      simpa only [sub_sub_sub_cancel_right] using hh
    rcases cycle_adj_path_or_wrap k hcyc with hp | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hp
    · have hu' : u = c := sub_eq_zero.mp hu
      have hv' : v = c - 1 := by
        have ht := sub_eq_iff_eq_add'.mp hv
        simpa [sub_eq_add_neg] using ht
      have he : s(u, v) ∈ ({s(c, c - 1)} : Set (Sym2 (Fin (k + 3)))) := by
        simp [hu', hv']
      exact (h.2 he).elim
    · have hv' : v = c := sub_eq_zero.mp hv
      have hu' : u = c - 1 := by
        have ht := sub_eq_iff_eq_add'.mp hu
        simpa [sub_eq_add_neg] using ht
      have he : s(u, v) ∈ ({s(c, c - 1)} : Set (Sym2 (Fin (k + 3)))) := by
        simp [hu', hv', Sym2.eq_swap]
      exact (h.2 he).elim

/-- Deleting any chosen cycle edge leaves a bipartite graph. -/
lemma cut_cycle_bipartite (k : ℕ) (c : Fin (k + 3)) :
    ((cycleGraph (k + 3)).deleteEdges {s(c, c - 1)}).IsBipartite := by
  apply Colorable.of_hom (cutCycleHom k c)
  simpa using (pathGraph.bicoloring (k + 3)).colorable

/-- If a subgraph omits a vertex, the cycle edge incident to that vertex is absent,
so a two-coloring after cutting that edge restricts to the subgraph. -/
lemma subgraph_bipartite_of_missing_vertex (k : ℕ)
    (A : (cycleGraph (k + 3)).Subgraph) (c : Fin (k + 3)) (hc : c ∉ A.verts) :
    A.coe.IsBipartite := by
  apply Colorable.of_hom (G' := (cycleGraph (k + 3)).deleteEdges {s(c, c - 1)})
    _ (cut_cycle_bipartite k c)
  refine ⟨Subtype.val, ?_⟩
  intro u v h
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨A.adj_sub h, ?_⟩
  intro he
  have heq : s(u.val, v.val) = s(c, c - 1) := Set.mem_singleton_iff.mp he
  have hcmem : c ∈ s(u.val, v.val) := by rw [heq]; exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.mp hcmem with hu | hv
  · exact hc (hu ▸ u.property)
  · exact hc (hv ▸ v.property)

/-- In particular every subgraph of a cycle on fewer vertices is bipartite. -/
lemma small_cycle_subgraph_bipartite (k : ℕ)
    (A : (cycleGraph (k + 3)).Subgraph) (hcard : A.verts.ncard < k + 3) :
    A.coe.IsBipartite := by
  classical
  have hne : A.verts ≠ Set.univ := by
    intro h
    rw [h, Set.ncard_univ, Nat.card_fin] at hcard
    omega
  obtain ⟨c, hc⟩ := Set.nonempty_compl.mpr hne
  exact subgraph_bipartite_of_missing_vertex k A c hc

/-- If the ambient graph has a finite bipartitizing cut, restricting that cut
    to any subgraph gives an equally good or better deletion set. -/
lemma subgraph_min_le_of_bipartite_cut {V : Type*} (G : SimpleGraph V)
    (D : Set (Sym2 V)) (hD : D.Finite) (hcut : (G.deleteEdges D).IsBipartite)
    (A : G.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ D.ncard := by
  let E : Set (Sym2 V) := A.edgeSet ∩ D
  have hbip : (A.deleteEdges E).coe.IsBipartite := by
    apply Colorable.of_hom (G' := G.deleteEdges D) _ hcut
    refine ⟨Subtype.val, ?_⟩
    intro u v h
    change A.Adj u.val v.val ∧ s(u.val, v.val) ∉ E at h
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨A.adj_sub h.1, ?_⟩
    intro hmem
    apply h.2
    exact ⟨Subgraph.mem_edgeSet.mpr h.1, hmem⟩
  have hmem : E.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A :=
    ⟨E, Set.inter_subset_left, hbip, rfl⟩
  exact (Nat.sInf_le hmem).trans (Set.ncard_le_ncard Set.inter_subset_right hD)

/-- A bipartite subgraph has zero deletion distance. -/
lemma min_eq_zero_of_bipartite {V : Type*} {G : SimpleGraph V} (A : G.Subgraph)
    (hbip : A.coe.IsBipartite) : Erdos74.SimpleGraph.minEdgeDistToBipartite A = 0 := by
  have hdel : (A.deleteEdges ∅).coe.IsBipartite := by
    obtain ⟨col⟩ := hbip
    refine ⟨SimpleGraph.Coloring.mk (fun v => col v) ?_⟩
    intro u v h
    exact col.valid h.1
  have hmem : 0 ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
    refine ⟨∅, Set.empty_subset _, hdel, ?_⟩
    simp
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)

/-- Finite vertices imply finite edges for a subgraph. -/
lemma subgraph_edges_finite {V : Type*} {G : SimpleGraph V} (A : G.Subgraph)
    (hfin : A.verts.Finite) : A.edgeSet.Finite := by
  let : Finite A.verts := hfin
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite A.coe.edgeSet).image _

/-- Deleting every edge leaves an edgeless, hence bipartite, subgraph. -/
lemma delete_all_edges_bipartite {V : Type*} {G : SimpleGraph V} (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro u v h
  change A.Adj u.val v.val ∧ s(u.val, v.val) ∉ A.edgeSet at h
  exact (h.2 (Subgraph.mem_edgeSet.mpr h.1)).elim

lemma distance_set_nonempty {V : Type*} {G : SimpleGraph V} (A : G.Subgraph) :
    (Erdos74.SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
  ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all_edges_bipartite A, rfl⟩

lemma min_le_all_edges {V : Type*} {G : SimpleGraph V} (A : G.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := by
  apply Nat.sInf_le
  exact ⟨A.edgeSet, Set.Subset.rfl, delete_all_edges_bipartite A, rfl⟩

/-- The infimum in the definition is attained for finite subgraphs. -/
lemma finite_min_attained {V : Type*} {G : SimpleGraph V} (A : G.Subgraph)
    (hfin : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E.Finite ∧ E ⊆ A.edgeSet ∧
      (A.deleteEdges E).coe.IsBipartite ∧
      E.ncard = Erdos74.SimpleGraph.minEdgeDistToBipartite A := by
  obtain ⟨E, hsub, hbip, heq⟩ := Nat.sInf_mem (distance_set_nonempty A)
  exact ⟨E, (subgraph_edges_finite A hfin).subset hsub, hsub, hbip, heq⟩

/-- For finite-vertex subgraphs, the specification's zero distance has its
    usual meaning: no deletion is needed exactly when the subgraph is bipartite. -/
lemma finite_min_eq_zero_iff {V : Type*} {G : SimpleGraph V} (A : G.Subgraph)
    (hfin : A.verts.Finite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A = 0 ↔ A.coe.IsBipartite := by
  constructor
  · intro hzero
    obtain ⟨E, hEfin, _, hbip, heq⟩ := finite_min_attained A hfin
    have hE0 : E.ncard = 0 := heq.trans hzero
    have hempty : E = ∅ := (Set.ncard_eq_zero hEfin).mp hE0
    subst E
    obtain ⟨col⟩ := hbip
    refine ⟨SimpleGraph.Coloring.mk (fun v => col v) ?_⟩
    intro u v h
    apply col.valid
    change A.Adj u.val v.val ∧ s(u.val, v.val) ∉ (∅ : Set (Sym2 V))
    exact ⟨h, by simp⟩
  · exact min_eq_zero_of_bipartite A

/-- A uniform elementary bound on the number of edges of a finite subgraph. -/
lemma subgraph_edges_le_verts_sq {V : Type*} {G : SimpleGraph V} (A : G.Subgraph)
    (hfin : A.verts.Finite) : A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  let : Finite A.verts := hfin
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

/-- The set used in the specification's natural-valued supremum is bounded. -/
lemma subgraph_distances_bdd {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hcard, hfin, rfl⟩
  exact (min_le_all_edges A).trans (hcard ▸ subgraph_edges_le_verts_sq A hfin)

lemma min_le_max {V : Type*} {G : SimpleGraph V} (A : G.Subgraph)
    (hfin : A.verts.Finite) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G A.verts.ncard := by
  apply le_csSup (subgraph_distances_bdd G A.verts.ncard)
  exact ⟨A, rfl, hfin, rfl⟩

/-- The supremum bound really says every finite subgraph of that size admits
    a finite edge-deletion set of the stated size. -/
lemma max_bound_iff {V : Type*} (G : SimpleGraph V) (n k : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ k ↔
      ∀ A : G.Subgraph, A.verts.ncard = n → A.verts.Finite →
        ∃ E : Set (Sym2 V), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ k := by
  constructor
  · intro hmax A hcard hfin
    obtain ⟨E, hEfin, hEsub, hbip, heq⟩ := finite_min_attained A hfin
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

/-- The specification's distance bounds are inherited by a graph embedded
    into another graph, even across different vertex universes. -/
lemma embedding_preserves_max {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ↪g G) (n k : ℕ)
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
  obtain ⟨E, hEfin, _, hbip, hEcard⟩ := (max_bound_iff G n k).mp hG B hcardB hfinB
  let E' : Set (Sym2 W) := Sym2.map e ⁻¹' E ∩ A.edgeSet
  have hfinE' : E'.Finite := (subgraph_edges_finite A hfin).subset Set.inter_subset_right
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
        exact ⟨he, Subgraph.mem_edgeSet.mpr hxy.1⟩ }
  exact ⟨E', hfinE', Set.inter_subset_right, hbip.of_hom hhom, hE'card.trans hEcard⟩

/-- Every subgraph of a cycle needs at most one edge deletion. -/
lemma cycle_subgraph_min_le_one (k : ℕ) (A : (cycleGraph (k + 3)).Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ 1 := by
  let c : Fin (k + 3) := 0
  simpa using subgraph_min_le_of_bipartite_cut (cycleGraph (k + 3)) {s(c, c - 1)}
    (Set.finite_singleton _) (cut_cycle_bipartite k c) A

/-- All subgraphs of a cycle with fewer vertices have zero deletion distance. -/
lemma small_cycle_subgraph_min_eq_zero (k : ℕ) (A : (cycleGraph (k + 3)).Subgraph)
    (hcard : A.verts.ncard < k + 3) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A = 0 :=
  min_eq_zero_of_bipartite A (small_cycle_subgraph_bipartite k A hcard)

/-- The maximum in the specification is at most one, at every subgraph size. -/
lemma cycle_max_le_one (k n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (cycleGraph (k + 3)) n ≤ 1 := by
  apply csSup_le'
  rintro _ ⟨A, _, _, rfl⟩
  exact cycle_subgraph_min_le_one k A

/-- For subgraph sizes strictly smaller than the cycle, the maximum is zero. -/
lemma cycle_max_eq_zero_of_lt (k n : ℕ) (hn : n < k + 3) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (cycleGraph (k + 3)) n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨A, hcard, _, rfl⟩
  rw [small_cycle_subgraph_min_eq_zero k A (hcard ▸ hn)]

/-- A cycle has no subgraphs with more vertices than itself, so the specified
    supremum is also zero above the cycle size. -/
lemma cycle_max_eq_zero_of_gt (k n : ℕ) (hn : k + 3 < n) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (cycleGraph (k + 3)) n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨A, hcard, _, rfl⟩
  have hle : A.verts.ncard ≤ k + 3 := by
    simpa using Set.ncard_le_ncard (Set.subset_univ A.verts)
  omega

/-- At the full size, an odd cycle has distance exactly one. -/
lemma odd_cycle_max_eq_one (k : ℕ) (hodd : Odd (k + 3)) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      (cycleGraph (k + 3)) (k + 3) = 1 := by
  let G := cycleGraph (k + 3)
  let A : G.Subgraph := ⊤
  have hfin : A.verts.Finite := Set.toFinite _
  have hchrom : G.chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd _ (by omega) hodd
  have hnonbip : ¬A.coe.IsBipartite := by
    intro hc
    have hcG : G.Colorable 2 := Colorable.of_hom (Subgraph.topIso (G := G)).symm.toHom hc
    have hle := hcG.chromaticNumber_le
    rw [hchrom] at hle
    norm_num at hle
  have hminpos : 1 ≤ Erdos74.SimpleGraph.minEdgeDistToBipartite A := by
    have hne : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≠ 0 := by
      intro hzero
      exact hnonbip ((finite_min_eq_zero_iff A hfin).mp hzero)
    omega
  have hcard : A.verts.ncard = k + 3 := by
    simp [A, Subgraph.verts_top]
  have hbdd : BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G (k + 3)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨B, _, _, rfl⟩
    exact cycle_subgraph_min_le_one k B
  have hmem : Erdos74.SimpleGraph.minEdgeDistToBipartite A ∈
      Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G (k + 3) :=
    ⟨A, hcard, hfin, rfl⟩
  have hmax : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G (k + 3) :=
    le_csSup hbdd hmem
  exact le_antisymm (cycle_max_le_one k (k + 3)) (hminpos.trans hmax)

/-- The complete distance profile of an odd cycle is one at its full size
    and zero everywhere else. -/
theorem odd_cycle_max_profile (k n : ℕ) (hodd : Odd (k + 3)) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (cycleGraph (k + 3)) n =
      if n = k + 3 then 1 else 0 := by
  by_cases hn : n = k + 3
  · subst n
    simpa using odd_cycle_max_eq_one k hodd
  · rw [if_neg hn]
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact cycle_max_eq_zero_of_lt k n hlt
    · exact cycle_max_eq_zero_of_gt k n hgt

/-- For an odd cycle, bounding all distances is equivalent to bounding the
    unique nonzero term of its distance profile. -/
theorem odd_cycle_bound_iff (k : ℕ) (hodd : Odd (k + 3)) (f : ℕ → ℕ) :
    (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
      (cycleGraph (k + 3)) n ≤ f n) ↔ 1 ≤ f (k + 3) := by
  constructor
  · intro h
    simpa [odd_cycle_max_eq_one k hodd] using h (k + 3)
  · intro h n
    rw [odd_cycle_max_profile k n hodd]
    by_cases hn : n = k + 3
    · simpa [hn] using h
    · simp [hn]

/-- In fact, positivity at just one odd index at least three suffices. -/
theorem odd_cycle_of_positive_at_odd (f : ℕ → ℕ) (q : ℕ)
    (hq : 3 ≤ q) (hodd : Odd q) (hf : 1 ≤ f q) :
    (cycleGraph q).chromaticNumber = 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (cycleGraph q) n ≤ f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact ⟨chromaticNumber_cycleGraph_of_odd _ (by omega) hodd,
    (odd_cycle_bound_iff k hodd f).mpr hf⟩

/-- A single positive value at a sufficiently large odd index already yields
    the finite 3-chromatic witness; the other values may all be zero. -/
theorem finite_three_chromatic_of_odd_pos (f : ℕ → ℕ)
    (hf : ∃ q, 3 ≤ q ∧ Odd q ∧ 1 ≤ f q) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ G.chromaticNumber = 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  obtain ⟨q, hq, hodd, hpos⟩ := hf
  obtain ⟨hchrom, hbound⟩ := odd_cycle_of_positive_at_odd f q hq hodd hpos
  exact ⟨Fin q, cycleGraph q, inferInstance, hchrom, hbound⟩

/-- Eventual positivity alone suffices; no monotonicity of `f` is assumed. -/
theorem odd_cycle_for_eventually_positive (f : ℕ → ℕ)
    (hf : ∀ᶠ n in atTop, 1 ≤ f n) :
    ∃ k : ℕ, Odd (k + 3) ∧
      (cycleGraph (k + 3)).chromaticNumber = 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite
        (cycleGraph (k + 3)) n ≤ f n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  have hodd : Odd (2 * N + 3) := by
    apply Nat.odd_iff.mpr
    omega
  refine ⟨2 * N, hodd, chromaticNumber_cycleGraph_of_odd _ (by omega) hodd, ?_⟩
  intro n
  by_cases hn : n < 2 * N + 3
  · rw [cycle_max_eq_zero_of_lt (2 * N) n hn]
    exact Nat.zero_le _
  · exact (cycle_max_le_one (2 * N) n).trans (hN n (by omega))

/-- A finite simple graph of chromatic number exactly three satisfying every
    one of the specification's subgraph-distance bounds. -/
theorem finite_three_chromatic (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ G.chromaticNumber = 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  obtain ⟨k, _, hchrom, hbound⟩ :=
    odd_cycle_for_eventually_positive f ((tendsto_atTop.mp hf) 1)
  exact ⟨Fin (k + 3), cycleGraph (k + 3), inferInstance, hchrom, hbound⟩

/-- Equivalent colorability formulation of the finite approximation. -/
theorem finite_nonbipartite_three_colorable (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) :
    ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ ¬G.Colorable 2 ∧ G.Colorable 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  obtain ⟨V, G, hfin, hchrom, hbound⟩ := finite_three_chromatic f hf
  refine ⟨V, G, hfin, ?_, ?_, hbound⟩
  · intro hc
    have hle := hc.chromaticNumber_le
    rw [hchrom] at hle
    norm_num at hle
  · apply chromaticNumber_le_iff_colorable.mp
    rw [hchrom]
    norm_num

universe u

/-- Lift any finite 3-chromatic witness from `Type` to an arbitrary universe. -/
lemma lift_finite_witness (f : ℕ → ℕ) {V : Type} {G : SimpleGraph V}
    (hfin : Finite V) (hchrom : G.chromaticNumber = 3)
    (hbound : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) :
    ∃ (U : Type u) (H : SimpleGraph U), Finite U ∧ H.chromaticNumber = 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite H n ≤ f n := by
  let : Finite V := hfin
  let e : ULift.{u} V ≃ V := Equiv.ulift
  let H : SimpleGraph (ULift.{u} V) := G.comap e
  refine ⟨ULift.{u} V, H, inferInstance, ?_, ?_⟩
  · exact (chromaticNumber_congr (SimpleGraph.Iso.comap e G)).trans hchrom
  · intro n
    exact embedding_preserves_max (SimpleGraph.Embedding.comap e.toEmbedding G) n (f n) (hbound n)

/-- The single-positive-odd-index theorem in every vertex universe. -/
theorem finite_three_chromatic_of_odd_pos_universe (f : ℕ → ℕ)
    (hf : ∃ q, 3 ≤ q ∧ Odd q ∧ 1 ≤ f q) :
    ∃ (V : Type u) (G : SimpleGraph V), Finite V ∧ G.chromaticNumber = 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  obtain ⟨V, G, hfin, hchrom, hbound⟩ := finite_three_chromatic_of_odd_pos f hf
  exact lift_finite_witness.{u} f hfin hchrom hbound

/-- The requested divergent-function theorem, with the same arbitrary universe
    quantification as the original specification. -/
theorem finite_three_chromatic_universe (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    ∃ (V : Type u) (G : SimpleGraph V), Finite V ∧ G.chromaticNumber = 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  obtain ⟨V, G, hfin, hchrom, hbound⟩ := finite_three_chromatic f hf
  exact lift_finite_witness.{u} f hfin hchrom hbound

/-- Universe-polymorphic colorability formulation. -/
theorem finite_nonbipartite_three_colorable_universe (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) :
    ∃ (V : Type u) (G : SimpleGraph V), Finite V ∧ ¬G.Colorable 2 ∧ G.Colorable 3 ∧
      ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
  obtain ⟨V, G, hfin, hchrom, hbound⟩ := finite_three_chromatic_universe.{u} f hf
  refine ⟨V, G, hfin, ?_, ?_, hbound⟩
  · intro hc
    have hle := hc.chromaticNumber_le
    rw [hchrom] at hle
    norm_num at hle
  · apply chromaticNumber_le_iff_colorable.mp
    rw [hchrom]
    norm_num

end Partial74

#print axioms Partial74.cut_cycle_bipartite
#print axioms Partial74.small_cycle_subgraph_bipartite
#print axioms Partial74.finite_min_eq_zero_iff
#print axioms Partial74.max_bound_iff
#print axioms Partial74.embedding_preserves_max
#print axioms Partial74.odd_cycle_max_profile
#print axioms Partial74.odd_cycle_bound_iff
#print axioms Partial74.finite_three_chromatic_of_odd_pos
#print axioms Partial74.odd_cycle_for_eventually_positive
#print axioms Partial74.finite_three_chromatic
#print axioms Partial74.finite_nonbipartite_three_colorable
#print axioms Partial74.finite_three_chromatic_of_odd_pos_universe
#print axioms Partial74.finite_three_chromatic_universe
#print axioms Partial74.finite_nonbipartite_three_colorable_universe
