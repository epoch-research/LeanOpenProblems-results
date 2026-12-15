import Submission.CutDense
import Submission.Packing

/-!
# Bookkeeping for families of short paths

Endpoint incidences and interior visits are counted separately. This bounds both the degree
of the used-edge graph and the number of vertices that have reached the internal-visit cap.
-/

namespace Erdos184.Routing

open SimpleGraph CutDense
open scoped BigOperators

variable {V I : Type*} [DecidableEq V]

/-- The vertices of a walk other than its two endpoints. -/
def internalVertices {G : SimpleGraph V} {x y : V} (p : G.Walk x y) : Finset V :=
  (p.support.toFinset.erase x).erase y

@[simp] theorem mem_internalVertices {G : SimpleGraph V} {x y v : V} (p : G.Walk x y) :
    v ∈ internalVertices p ↔ v ∈ p.support ∧ v ≠ x ∧ v ≠ y := by
  simp only [internalVertices, Finset.mem_erase, List.mem_toFinset]
  tauto

/-- Even a walk with repeated vertices has at most `length + 1` distinct vertices. -/
theorem card_support_le_length_add_one {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    p.support.toFinset.card ≤ p.length + 1 := by
  simpa only [p.length_support] using p.support.toFinset_card_le

/-- There are at most `length` different internal vertices. -/
theorem card_internalVertices_le_length {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    (internalVertices p).card ≤ p.length := by
  have hx : x ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hcard := Finset.card_erase_of_mem hx
  have hle : (internalVertices p).card ≤ (p.support.toFinset.erase x).card := Finset.card_erase_le
  have hsup := card_support_le_length_add_one p
  omega

/-- Count both endpoints of each indexed request, including twice for a coincident pair. -/
def endpointLoad (S : Finset I) (x y : I → V) (v : V) : ℕ :=
  ∑ i ∈ S, ((if v = x i then 1 else 0) + (if v = y i then 1 else 0))

/-- Count paths whose interior contains a given vertex. -/
def internalLoad {G : SimpleGraph V} {x y : I → V} (S : Finset I)
    (P : ∀ i, G.Walk (x i) (y i)) (v : V) : ℕ :=
  ∑ i ∈ S, if v ∈ internalVertices (P i) then 1 else 0

/-- The spanning graph formed by the union of the indexed walks' edges. -/
def usedGraph {G : SimpleGraph V} {x y : I → V} (S : Finset I)
    (P : ∀ i, G.Walk (x i) (y i)) : SimpleGraph V :=
  S.sup fun i ↦ walkGraph (P i)

omit [DecidableEq V] in
@[simp] theorem mem_edgeSet_usedGraph {G : SimpleGraph V} {x y : I → V} {S : Finset I}
    {P : ∀ i, G.Walk (x i) (y i)} {e : Sym2 V} :
    e ∈ (usedGraph S P).edgeSet ↔ ∃ i ∈ S, e ∈ (P i).edgeSet := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [usedGraph]
  | insert i S _ ih =>
    rw [usedGraph, Finset.sup_insert, SimpleGraph.edgeSet_sup]
    change e ∈ (walkGraph (P i)).edgeSet ∪ (usedGraph S P).edgeSet ↔ _
    rw [Set.mem_union, edgeSet_walkGraph, ih]
    simp

omit [DecidableEq V] in
theorem usedGraph_le {G : SimpleGraph V} {x y : I → V} (S : Finset I)
    (P : ∀ i, G.Walk (x i) (y i)) : usedGraph S P ≤ G := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  intro e he
  obtain ⟨i, _, hi⟩ := mem_edgeSet_usedGraph.mp he
  exact (P i).edges_subset_edgeSet hi

/-- The used graph is supported on any finset containing the walks' supports. -/
theorem usedGraph_on {G : SimpleGraph V} {x y : I → V} {S : Finset I}
    {P : ∀ i, G.Walk (x i) (y i)} {W : Finset V}
    (hs : ∀ i ∈ S, (P i).support.toFinset ⊆ W) : On (usedGraph S P) W := by
  intro v w h
  obtain ⟨i, hi, he⟩ := mem_edgeSet_usedGraph.mp ((usedGraph S P).mem_edgeSet.mpr h)
  have hadj : (P i).toSubgraph.Adj v w := Walk.adj_toSubgraph_iff_mem_edges.mpr he
  exact ⟨hs i hi (List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph hadj)),
    hs i hi (List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph hadj.symm))⟩

/-- A simple path contributes at most one incidence for each endpoint, or two at an internal
vertex. A zero-length path contributes none. -/
theorem degreeIn_walkGraph_le {G : SimpleGraph V} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (s : Finset V) (v : V) :
    degreeIn (walkGraph p) s v ≤ (if v = x then 1 else 0) + (if v = y then 1 else 0) +
      2 * (if v ∈ internalVertices p then 1 else 0) := by
  classical
  by_cases hn : p.Nil
  · cases hn
    have hbot : walkGraph (Walk.nil : G.Walk x x) = ⊥ := by
      apply SimpleGraph.edgeSet_inj.mp
      simp
    simp [degreeIn, hbot]
  have hdeg : degreeIn (walkGraph p) s v ≤ (p.toSubgraph.neighborSet v).ncard := by
    have hsub : (↑(s.filter ((walkGraph p).Adj v)) : Set V) ⊆ p.toSubgraph.neighborSet v :=
      fun _ hw ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
    simpa only [degreeIn, Set.ncard_coe_finset] using
      Set.ncard_le_ncard hsub p.finite_neighborSet_toSubgraph
  by_cases hvx : v = x
  · subst v
    rw [hp.neighborSet_toSubgraph_startpoint hn, Set.ncard_singleton] at hdeg
    simp only [eq_self, if_true]
    omega
  by_cases hvy : v = y
  · subst v
    rw [hp.neighborSet_toSubgraph_endpoint hn, Set.ncard_singleton] at hdeg
    simp only [eq_self, if_true]
    omega
  by_cases hv : v ∈ p.support
  · obtain ⟨k, hk, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hvx (by simpa using hk.symm)
    have hkl : k < p.length := by
      apply lt_of_le_of_ne hkle
      rintro rfl
      exact hvy (by simpa using hk.symm)
    have hc := hp.ncard_neighborSet_toSubgraph_internal_eq_two hk0 hkl
    rw [hk] at hc
    rw [hc] at hdeg
    simpa [hv, hvx, hvy] using hdeg
  · have hz : degreeIn (walkGraph p) s v = 0 := by
      unfold degreeIn
      have he (w : V) (_ : w ∈ s) : ¬ (walkGraph p).Adj v w :=
        fun h ↦ hv (Walk.mem_support_of_adj_toSubgraph h)
      rw [Finset.filter_eq_empty_iff.mpr he]
      rfl
    simp [hz]

private theorem degreeIn_sup_le (G H : SimpleGraph V) (s : Finset V) (v : V) :
    degreeIn (G ⊔ H) s v ≤ degreeIn G s v + degreeIn H s v := by
  classical
  simpa only [degreeIn, SimpleGraph.sup_adj, Finset.filter_or] using
    Finset.card_union_le (s.filter (G.Adj v)) (s.filter (H.Adj v))

/-- The used degree is bounded by the endpoint load plus twice the internal load, even without
assuming edge-disjointness. -/
theorem degreeIn_usedGraph_le {G : SimpleGraph V} {x y : I → V} {S : Finset I}
    {P : ∀ i, G.Walk (x i) (y i)} (hp : ∀ i ∈ S, (P i).IsPath) (s : Finset V) (v : V) :
    degreeIn (usedGraph S P) s v ≤ endpointLoad S x y v + 2 * internalLoad S P v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [usedGraph, endpointLoad, internalLoad, degreeIn]
  | @insert i S hi ih =>
    have h₁ := degreeIn_walkGraph_le (hp i (Finset.mem_insert_self _ _)) s v
    have h₂ := ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)
    unfold endpointLoad internalLoad at h₂
    simp only [endpointLoad, internalLoad, Finset.sum_insert hi]
    rw [usedGraph, Finset.sup_insert]
    change degreeIn (walkGraph (P i) ⊔ usedGraph S P) s v ≤ _
    have h₃ := degreeIn_sup_le (walkGraph (P i)) (usedGraph S P) s v
    omega

/-- If all paths have length at most `L`, there can be at most `|S| * L / T` vertices at
internal load at least `T`. The product form also works when `T = 0`. -/
theorem mul_card_filter_internalLoad_le {G : SimpleGraph V} {x y : I → V} {S : Finset I}
    {P : ∀ i, G.Walk (x i) (y i)} {L : ℕ} (hL : ∀ i ∈ S, (P i).length ≤ L)
    (W : Finset V) (T : ℕ) :
    T * (W.filter fun v ↦ T ≤ internalLoad S P v).card ≤ S.card * L := by
  classical
  let A := W.filter fun v ↦ T ≤ internalLoad S P v
  calc
    _ = ∑ _v ∈ A, T := by simp [A, mul_comm]
    _ ≤ ∑ v ∈ A, internalLoad S P v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    _ = ∑ i ∈ S, (A.filter fun v ↦ v ∈ internalVertices (P i)).card := by
      simp only [internalLoad, Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _i ∈ S, L := Finset.sum_le_sum fun i hi ↦
      (Finset.card_le_card (fun _ hw ↦ (Finset.mem_filter.mp hw).2)).trans
        ((card_internalVertices_le_length (P i)).trans (hL i hi))
    _ = _ := by simp

end Erdos184.Routing
