import Submission.Dyadic

/-!
# Degree potential for cycle deletion

A vertex of degree `d` stores the first `d` terms of the positive part of a
convergent p-series. Losing at least one neighbor releases at least the last
term. The sum of the series bounds the amount stored at any one vertex.
-/

open SimpleGraph

namespace Erdos184.Core

/-- The charge for a vertex of current degree `d`. -/
noncomputable def weight (d : ℕ) : ℝ := (d : ℝ) ^ (-(10001 : ℝ) / 10000)

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem weight_pos {d : ℕ} (hd : 0 < d) : 0 < weight d :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _

/-- Start the partial sum at degree one; an isolated vertex stores nothing. -/
noncomputable def degPotential (d : ℕ) : ℝ := ∑ i ∈ Finset.range d, weight (i + 1)

@[simp] theorem degPotential_zero : degPotential 0 = 0 := by simp [degPotential]

theorem degPotential_nonneg (d : ℕ) : 0 ≤ degPotential d :=
  Finset.sum_nonneg fun _ _ ↦ weight_nonneg _

theorem degPotential_succ (d : ℕ) : degPotential (d + 1) = degPotential d + weight (d + 1) :=
  Finset.sum_range_succ _ _

theorem degPotential_mono : Monotone degPotential :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦ weight_nonneg _

/-- A drop to any smaller degree pays for the weight at the original degree. -/
theorem degPotential_add_weight_le {a b : ℕ} (h : a < b) :
    degPotential a + weight b ≤ degPotential b := by
  cases b with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ b =>
    rw [degPotential_succ]
    exact add_le_add_left (degPotential_mono (Nat.le_of_lt_succ h)) _

theorem summable_weight : Summable weight :=
  Real.summable_nat_rpow.mpr (by norm_num)

/-- A single natural bound, independent even of the universe of the vertex type. -/
noncomputable def potentialBound : ℕ := ⌈∑' i : ℕ, weight (i + 1)⌉₊

theorem degPotential_le_bound (d : ℕ) : degPotential d ≤ (potentialBound : ℝ) := by
  have hs := (summable_nat_add_iff (f := weight) 1).mpr summable_weight
  exact (hs.sum_le_tsum (Finset.range d) fun i _ ↦ weight_nonneg (i + 1)).trans (Nat.le_ceil _)

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- Total stored potential, summed over all vertices of a finite graph. -/
noncomputable def potential (G : SimpleGraph V) : ℝ := ∑ v, degPotential (G.degree v)

theorem potential_nonneg (G : SimpleGraph V) : 0 ≤ potential G :=
  Finset.sum_nonneg fun _ _ ↦ degPotential_nonneg _

theorem potential_le_bound (G : SimpleGraph V) :
    potential G ≤ (potentialBound : ℝ) * (Fintype.card V : ℝ) := calc
  potential G ≤ ∑ _v : V, (potentialBound : ℝ) :=
    Finset.sum_le_sum fun _ _ ↦ degPotential_le_bound _
  _ = _ := by simp [mul_comm]

theorem exists_potential_bound : ∃ Z : ℕ, ∀ {U : Type*} [Fintype U] (G : SimpleGraph U),
    potential G ≤ (Z : ℝ) * (Fintype.card U : ℝ) :=
  ⟨potentialBound, fun G ↦ potential_le_bound G⟩

open scoped Classical in
/-- An injective graph homomorphism can only increase the total potential: degrees
can only grow on the image, and vertices outside it contribute nonnegative terms. -/
theorem potential_le_of_copy {U : Type*} [Fintype U] {R : SimpleGraph U} {G : SimpleGraph V}
    (f : Copy R G) : potential R ≤ potential G := calc
  potential R ≤ ∑ u : U, degPotential (G.degree (f u)) :=
    Finset.sum_le_sum fun u _ ↦ degPotential_mono (f.degree_le u)
  _ = ∑ v ∈ Finset.univ.map f.toEmbedding, degPotential (G.degree v) :=
    (Finset.sum_map Finset.univ f.toEmbedding (fun v ↦ degPotential (G.degree v))).symm
  _ ≤ potential G := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ degPotential_nonneg _

theorem potential_mono : Monotone (potential (V := V)) :=
  fun R G h ↦ potential_le_of_copy (Copy.ofLE R G h)

theorem potential_induce_le (G : SimpleGraph V) (s : Set V) [Fintype s]
    (R : SimpleGraph s) (h : R ≤ G.induce s) : potential R ≤ potential G :=
  potential_le_of_copy ((Copy.induce G s).comp (Copy.ofLE _ _ h))

/-- Evaluate the potential using any chosen finite enumeration of each neighborhood. -/
theorem potential_eq_sum_degree (G : SimpleGraph V) [G.LocallyFinite] :
    potential G = ∑ v, degPotential (G.degree v) := by
  unfold potential
  congr!

/-- Charge once for every vertex in `S` whose degree drops strictly. -/
theorem potential_add_sum_weight_le {R G : SimpleGraph V} [R.LocallyFinite] [G.LocallyFinite]
    (h : R ≤ G) (S : Finset V) (hlt : ∀ v ∈ S, R.degree v < G.degree v) :
    potential R + (∑ v ∈ S, weight (G.degree v)) ≤ potential G := by
  classical
  rw [potential_eq_sum_degree R, potential_eq_sum_degree G,
    ← Finset.sum_ite_mem_eq S (fun v ↦ weight (G.degree v)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with hv
  · exact degPotential_add_weight_le (hlt v hv)
  · simpa only [add_zero] using degPotential_mono (degree_le_of_le (v := v) h)

omit [Fintype V] in
/-- A specific lost adjacency makes the inclusion of neighbor sets strict. -/
theorem degree_lt_of_lost_adj {R G : SimpleGraph V} {v w : V}
    [Fintype (R.neighborSet v)] [Fintype (G.neighborSet v)]
    (h : R ≤ G) (ha : G.Adj v w) (hna : ¬ R.Adj v w) : R.degree v < G.degree v := by
  rw [← R.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  have hsub : R.neighborSet v ⊆ G.neighborSet v := fun _ hu ↦ h hu
  exact Set.card_lt_card ((Set.ssubset_iff_of_subset hsub).mpr ⟨w, ha, hna⟩)

variable [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
/-- Every vertex of a nonempty walk is incident to an edge of the walk. -/
theorem degree_deleteEdges_walk_lt {a b : V} {p : G.Walk a b} (hp : ¬ p.Nil) {v : V}
    [Fintype ((G.deleteEdges p.edges.toFinset).neighborSet v)] [Fintype (G.neighborSet v)]
    (hv : v ∈ p.support) : (G.deleteEdges p.edges.toFinset).degree v < G.degree v := by
  obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp).mp hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  apply degree_lt_of_lost_adj (G.deleteEdges_le _) (p.adj_of_mem_edges he)
  exact fun hadj ↦ (deleteEdges_adj.mp hadj).2 (List.mem_toFinset.mpr he)

/-- Deleting all edges of a nonempty walk releases at least one charge at each
*distinct* support vertex. No simplicity assumption is needed for this estimate. -/
theorem potential_deleteEdges_walk [G.LocallyFinite] {a b : V} {p : G.Walk a b} (hp : ¬ p.Nil) :
    potential (G.deleteEdges p.edges.toFinset) + (∑ v ∈ p.support.toFinset, weight (G.degree v)) ≤
      potential G := by
  classical
  refine potential_add_sum_weight_le (G.deleteEdges_le _) p.support.toFinset fun v hv ↦ ?_
  exact degree_deleteEdges_walk_lt hp (List.mem_toFinset.mp hv)

theorem potential_deleteEdges_cycle [G.LocallyFinite] {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    potential (G.deleteEdges p.edges.toFinset) + (∑ v ∈ p.support.toFinset, weight (G.degree v)) ≤
      potential G :=
  potential_deleteEdges_walk hp.not_nil

omit [Fintype V] in
/-- For a trail the lost edge count is exactly its length. -/
theorem card_edgeFinset_deleteEdges_trail_add_length {u v : V} {p : G.Walk u v}
    [Fintype G.edgeSet] [Fintype (G.deleteEdges p.edges.toFinset).edgeSet] (hp : p.IsTrail) :
    (G.deleteEdges p.edges.toFinset).edgeFinset.card + p.length = G.edgeFinset.card := by
  have hs : p.edges.toFinset ⊆ G.edgeFinset := fun _ he ↦
    mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  rw [edgeFinset_deleteEdges, ← p.length_edges, ← List.toFinset_card_of_nodup hp.edges_nodup]
  exact Finset.card_sdiff_add_card_eq_card hs

omit [Fintype V] in
theorem card_edgeFinset_deleteEdges_cycle_lt {u : V} {p : G.Walk u u}
    [Fintype G.edgeSet] [Fintype (G.deleteEdges p.edges.toFinset).edgeSet] (hp : p.IsCycle) :
    (G.deleteEdges p.edges.toFinset).edgeFinset.card < G.edgeFinset.card := by
  have h := card_edgeFinset_deleteEdges_trail_add_length hp.isTrail
  have hlen := hp.isCircuit.three_le_length
  omega

end Erdos184.Core
