import FormalConjecturesUtil

/-!
# A long cycle from edge density

Write `n` for the number of vertices and `m` for the number of edges of a finite
simple graph. If `n > 0` and `m ≥ 2*n`, `exists_long_cycle_of_dense` gives a
cycle of length `L` with `m ≤ n*L`. Deleting its edges removes exactly `L` edges.

The strict inequality `d * n < m` survives deletion
of a vertex of degree at most `d`. Once all degrees exceed `d`, we close a
prefix of a longest simple path into a cycle.
-/

namespace EG184Work

open SimpleGraph

/-- If every degree exceeds `d ≥ 1`, some cycle has length at least `d + 2`. -/
theorem exists_cycle_of_degree_gt {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ v, d < G.degree v) :
    ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ d + 2 ≤ c.length := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hmem (w : V) (hw : G.Adj u w) : w ∈ p.support := by
    by_contra h
    have hlong := hmax w v (p.cons hw.symm) ((Walk.cons_isPath_iff ..).2 ⟨hp, h⟩)
    simp at hlong
  -- Indices 1 through d cannot account for all the neighbors of u.
  have hfar : ∃ i, d < i ∧ i ≤ p.length ∧ G.Adj u (p.getVert i) := by
    by_contra hnone
    have hsub : G.neighborFinset u ⊆ (Finset.Ioc 0 d).image p.getVert := by
      intro w hw
      have hadj := (G.mem_neighborFinset u w).mp hw
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hmem w hadj)
      refine Finset.mem_image.mpr ⟨i, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
      · apply Nat.pos_of_ne_zero
        rintro rfl
        simp at hadj
      · by_contra! hdi
        exact hnone ⟨i, hdi, hi, hadj⟩
    have hcard : G.degree u ≤ d := by
      simpa using (Finset.card_le_card hsub).trans Finset.card_image_le
    exact (hdeg u).not_ge hcard
  obtain ⟨i, hdi, hi, hadj⟩ := hfar
  let c := (p.take i).cons hadj.symm
  have hc : c.length = i + 1 := by simp [c, inf_eq_left.mpr hi]
  refine ⟨_, c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, by omega⟩
  simpa [c] using hp.take i

/-- Pruning vertices of degree at most `d` reduces the density criterion to
`exists_cycle_of_degree_gt`. -/
theorem exists_cycle_of_mul_card_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [eF : Fintype G.edgeSet] {d : ℕ} (hd : 0 < d)
    (h : d * Fintype.card V < G.edgeFinset.card) :
    ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ d + 2 ≤ c.length := by
  classical
  by_cases hmin : ∀ v, d < G.degree v
  · obtain ⟨a, _, _⟩ := ne_bot_iff_exists_adj.mp
        (edgeFinset_nonempty.mp (Finset.card_pos.mp (Nat.zero_lt_of_lt h)))
    let : Nonempty V := ⟨a⟩
    exact exists_cycle_of_degree_gt G hd hmin
  · obtain ⟨v, hv⟩ := not_forall.mp hmin
    let S : Set V := {v}ᶜ
    have hn : Fintype.card S + 1 = Fintype.card V := by
      have hnpos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
      dsimp [S]
      rw [Fintype.card_compl_set, @Fintype.card_unique ({v} : Set V)]
      omega
    have hsmall : d * Fintype.card S < (G.induce S).edgeFinset.card := by
      rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v,
        Subsingleton.elim G.fintypeEdgeSet eF]
      rw [← hn, Nat.mul_succ] at h
      omega
    obtain ⟨a, p, hp, hlen⟩ := exists_cycle_of_mul_card_lt (G.induce S) hd hsmall
    let f := SimpleGraph.Embedding.induce (G := G) S
    exact ⟨_, p.map f.toHom, hp.map f.injective, by simpa only [Walk.length_map] using hlen⟩
termination_by Fintype.card V
decreasing_by
  rw [← hn]
  exact Nat.lt_succ_self _

/-- With `n > 0` vertices and `m ≥ 2*n` edges, some cycle `p` satisfies
`m ≤ n * p.length` (constant one). -/
theorem exists_long_cycle_of_dense {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hn : 0 < Fintype.card V)
    (hm : 2 * Fintype.card V ≤ G.edgeFinset.card) :
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧
      G.edgeFinset.card ≤ Fintype.card V * p.length := by
  let n := Fintype.card V
  let m := G.edgeFinset.card
  have htwo : 2 ≤ m / n := (Nat.le_div_iff_mul_le hn).mpr hm
  have hstrict : (m / n - 1) * n < m :=
    (Nat.mul_lt_mul_of_pos_right (by omega : m / n - 1 < m / n) hn).trans_le
      (Nat.div_mul_le_self m n)
  obtain ⟨a, p, hp, hlen⟩ := exists_cycle_of_mul_card_lt G (d := m / n - 1) (by omega) hstrict
  refine ⟨a, p, hp, ?_⟩
  calc
    m ≤ p.length * n := ((Nat.div_lt_iff_lt_mul hn).mp (by omega : m / n < p.length)).le
    _ = n * p.length := Nat.mul_comm _ _

/-- A cycle uses exactly its length in distinct undirected edges. -/
theorem cycle_edges_toFinset_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a : V} {p : G.Walk a a} (hp : p.IsCycle) : p.edges.toFinset.card = p.length :=
  (List.toFinset_card_of_nodup hp.isTrail.edges_nodup).trans p.length_edges

/-- Exact edge accounting after one cycle deletion, without truncated subtraction. -/
theorem card_edgeFinset_delete_cycle_add_length {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {a : V} {p : G.Walk a a}
    [Fintype (G.deleteEdges p.edges.toFinset).edgeSet] (hp : p.IsCycle) :
    (G.deleteEdges p.edges.toFinset).edgeFinset.card + p.length = G.edgeFinset.card := by
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  rw [edgeFinset_deleteEdges, ← cycle_edges_toFinset_card hp]
  exact Finset.card_sdiff_add_card_eq_card hsub


end EG184Work
