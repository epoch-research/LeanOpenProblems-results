import Submission.Core
import Submission.Cost

/-!
# Support fees and degree-weight charges for edge deletion

`active` counts the vertices still incident to an edge. `mass` sums the degree-weight prefix
at each current degree, so every vertex whose degree strictly decreases can pay its old weight.
Deleting the edges of a cycle drops each of its vertex degrees by two. Consequently
`mass_sdiff_cycle_add_one_le` pays for a heavy cycle, and `edgeCard_sdiff_cycle_lt` gives
the associated strict decrease for induction on edge count.
-/

open SimpleGraph

namespace Erdos184

universe u

variable {V : Type u} {H G : SimpleGraph V}

/-- Losing even one neighbor gives a strict degree drop in a spanning subgraph. -/
theorem degree_lt_of_adj_loss {v w : V} [Fintype (H.neighborSet v)] [Fintype (G.neighborSet v)]
    (h : H ≤ G) (hw : G.Adj v w) (hlost : ¬ H.Adj v w) : H.degree v < G.degree v := by
  rw [degree_eq_ncard, degree_eq_ncard]
  exact Set.ncard_lt_ncard (lt_of_le_not_ge (neighborSet_mono h v) fun h' ↦ hlost (h' hw))

section EdgeCount

variable [Fintype H.edgeSet] [Fintype G.edgeSet]

theorem edgeCard_lt_of_lt (h : H < G) : H.edgeFinset.card < G.edgeFinset.card :=
  Finset.card_lt_card (edgeFinset_strict_mono h)

/-- A single lost adjacency witnesses progress for induction on the edge count. -/
theorem edgeCard_lt_of_adj_loss {v w : V} (h : H ≤ G) (hw : G.Adj v w) (hlost : ¬ H.Adj v w) :
    H.edgeFinset.card < G.edgeFinset.card :=
  edgeCard_lt_of_lt (lt_of_le_not_ge h fun h' ↦ hlost (h' hw))

/-- Alternatively, it suffices to exhibit a strict degree drop. -/
theorem edgeCard_lt_of_degree_lt {v : V} [Fintype (H.neighborSet v)] [Fintype (G.neighborSet v)]
    (h : H ≤ G) (hd : H.degree v < G.degree v) : H.edgeFinset.card < G.edgeFinset.card :=
  edgeCard_lt_of_lt (lt_of_le_not_ge h fun h' ↦ hd.not_ge (degree_le_of_le h'))

end EdgeCount

section Potential

variable [Fintype V]

open scoped Classical in
/-- The finite set of vertices currently incident to an edge. -/
noncomputable def active (G : SimpleGraph V) : Finset V := G.support.toFinset

@[simp] theorem mem_active {v : V} : v ∈ active G ↔ v ∈ G.support := by
  classical
  exact Set.mem_toFinset

theorem mem_active_iff_degree_pos {v : V} [Fintype (G.neighborSet v)] :
    v ∈ active G ↔ 0 < G.degree v := mem_active.trans (G.degree_pos_iff_mem_support v).symm

theorem active_mono (h : H ≤ G) : active H ⊆ active G := by
  classical
  exact Set.toFinset_subset_toFinset.mpr (support_mono h)

theorem active_card_mono (h : H ≤ G) : (active H).card ≤ (active G).card :=
  Finset.card_le_card (active_mono h)

/-- If all the edges at `S` have gone, the old support pays for `S` and the new support. -/
theorem active_sub_of_no_adj (h : H ≤ G) {S : Finset V} (hS : S ⊆ active G)
    (hno : ∀ v ∈ S, ∀ w, ¬ H.Adj v w) : (active H).card + S.card ≤ (active G).card := by
  classical
  have hd : Disjoint (active H) S := Finset.disjoint_left.mpr fun v hv hvS ↦ by
    obtain ⟨w, hw⟩ := H.mem_support.mp (mem_active.mp hv)
    exact hno v hvS w hw
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset (active_mono h) hS)

theorem active_sub [∀ v, Fintype (H.neighborSet v)] (h : H ≤ G) {S : Finset V}
    (hS : S ⊆ active G) (hzero : ∀ v ∈ S, H.degree v = 0) :
    (active H).card + S.card ≤ (active G).card :=
  active_sub_of_no_adj h hS fun v hv _ hw ↦ (ne_of_gt hw.degree_pos_left) (hzero v hv)

/-- Retiring any nonempty set of active vertices strictly lowers the edge count. -/
theorem edgeCard_lt_of_retire [Fintype H.edgeSet] [Fintype G.edgeSet] (h : H ≤ G) {S : Finset V}
    (hS : S ⊆ active G) (hne : S.Nonempty) (hno : ∀ v ∈ S, ∀ w, ¬ H.Adj v w) :
    H.edgeFinset.card < G.edgeFinset.card := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw⟩ := G.mem_support.mp (mem_active.mp (hS hv))
  exact edgeCard_lt_of_adj_loss h hw (hno v hv w)

open scoped Classical in
/-- Total prefix potential at the current degrees, including the current degree's charge. -/
noncomputable def mass (G : SimpleGraph V) : ℝ := ∑ v, degreeWeightPrefix (G.degree v)

/-- Unfold `mass` using any chosen finite neighborhoods. -/
theorem mass_eq_sum (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] :
    mass G = ∑ v, degreeWeightPrefix (G.degree v) := by simp only [mass, degree_eq_ncard]

theorem mass_nonneg (G : SimpleGraph V) : 0 ≤ mass G := by
  classical
  exact Finset.sum_nonneg fun v _ ↦ degreeWeightPrefix_nonneg (G.degree v)

theorem mass_le_total (G : SimpleGraph V) : mass G ≤ (Fintype.card V : ℝ) * totalDegreeWeight := by
  classical
  exact sum_degreeWeightPrefix_le G

theorem mass_mono (h : H ≤ G) : mass H ≤ mass G := by
  classical
  exact Finset.sum_le_sum fun _ _ ↦ degreeWeightPrefix_mono (degree_le_of_le h)

/-- Charge the old degree weight once per vertex of `S`, with no charges outside `S`. -/
theorem mass_add_charge_le [∀ v, Fintype (H.neighborSet v)] [∀ v, Fintype (G.neighborSet v)]
    (h : H ≤ G) (S : Finset V) (hdrop : ∀ v ∈ S, H.degree v < G.degree v) :
    mass H + (∑ v ∈ S, degreeWeight (G.degree v)) ≤ mass G := by
  rw [mass_eq_sum H, mass_eq_sum G, ← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ S, (degreeWeightPrefix (G.degree v) - degreeWeightPrefix (H.degree v)) :=
      Finset.sum_le_sum fun v hv ↦ le_sub_iff_add_le'.mpr (degreeWeightPrefix_charge (hdrop v hv))
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      sub_nonneg.mpr (degreeWeightPrefix_mono (degree_le_of_le h))

end Potential

section Cycle

variable {a : V} {p : G.Walk a a}

/-- The old neighborhood splits into the residual neighborhood and the two cycle neighbors. -/
theorem degree_sdiff_cycle_add_two {v : V} [Fintype (G.neighborSet v)]
    [Fintype ((G \ p.toSubgraph.spanningCoe).neighborSet v)] (hp : p.IsCycle)
    (hv : v ∈ p.toSubgraph.verts) : (G \ p.toSubgraph.spanningCoe).degree v + 2 = G.degree v := by
  have hc : (p.toSubgraph.spanningCoe.neighborSet v).ncard = 2 :=
    hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hv)
  rw [degree_eq_ncard, degree_eq_ncard, neighborSet_sdiff, ← hc]
  exact Set.ncard_sdiff_add_ncard_of_subset (neighborSet_mono p.toSubgraph.spanningCoe_le v)

theorem degree_sdiff_cycle_lt {v : V} [Fintype (G.neighborSet v)]
    [Fintype ((G \ p.toSubgraph.spanningCoe).neighborSet v)] (hp : p.IsCycle)
    (hv : v ∈ p.toSubgraph.verts) : (G \ p.toSubgraph.spanningCoe).degree v < G.degree v := by
  have hd := degree_sdiff_cycle_add_two hp hv
  omega

/-- Deleting a cycle strictly decreases the edge count, regardless of its weight. -/
theorem edgeCard_sdiff_cycle_lt [Fintype G.edgeSet] [Fintype (G \ p.toSubgraph.spanningCoe).edgeSet]
    (hp : p.IsCycle) : (G \ p.toSubgraph.spanningCoe).edgeFinset.card < G.edgeFinset.card := by
  have hw : p.toSubgraph.spanningCoe.Adj a p.snd := p.toSubgraph_adj_snd hp.not_nil
  exact edgeCard_lt_of_adj_loss sdiff_le (p.toSubgraph.spanningCoe_le hw)
    fun hadj ↦ ((sdiff_adj ..).mp hadj).2 hw

variable [Fintype V] [Fintype p.toSubgraph.verts] [∀ v, Fintype (G.neighborSet v)]

/-- Deleting a cycle pays its full current vertex weight out of the prefix potential. -/
theorem mass_sdiff_cycle_add_weight_le (hp : p.IsCycle) :
    mass (G \ p.toSubgraph.spanningCoe) +
      (∑ v ∈ p.toSubgraph.verts.toFinset, degreeWeight (G.degree v)) ≤ mass G := by
  classical
  exact mass_add_charge_le sdiff_le p.toSubgraph.verts.toFinset fun _ hv ↦
    degree_sdiff_cycle_lt hp (Set.mem_toFinset.mp hv)

/-- A heavy cycle pays for one decomposition piece. -/
theorem mass_sdiff_cycle_add_one_le (hp : p.IsCycle)
    (hHeavy : 1 ≤ ∑ v ∈ p.toSubgraph.verts.toFinset, degreeWeight (G.degree v)) :
    mass (G \ p.toSubgraph.spanningCoe) + 1 ≤ mass G :=
  (add_le_add le_rfl hHeavy).trans (mass_sdiff_cycle_add_weight_le hp)

end Cycle
end Erdos184
