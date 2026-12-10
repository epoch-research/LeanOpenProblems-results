import Submission.DenseAPI

/-! # Packing edge-disjoint demands in a robust router

While routing a finset of demands, forbid the edges already used and the vertices used internally
by `q` paths. Double counting bounds the number of forbidden vertices, and the internal and
terminal loads together bound the degree of the forbidden graph.
-/

namespace Erdos184.Dense

open SimpleGraph

variable {V I : Type*} {R : SimpleGraph V} {x y : I → V}

private def Internal {a b : V} (p : R.Walk a b) (v : V) : Prop :=
  v ∈ p.support ∧ v ≠ a ∧ v ≠ b

open scoped Classical in
private noncomputable def internalUsers (s : Finset I) (p : ∀ i, R.Walk (x i) (y i))
    (v : V) : Finset I :=
  s.filter fun i => Internal (p i) v

open scoped Classical in
private noncomputable def saturated [Fintype V] (s : Finset I) (p : ∀ i, R.Walk (x i) (y i))
    (q : ℕ) : Finset V :=
  Finset.univ.filter fun v => (internalUsers s p v).card = q

/-- Count incidences of a saturated vertex with a path using it internally. -/
private theorem saturated_card_le [Fintype V] [Fintype I] (s : Finset I)
    (p : ∀ i, R.Walk (x i) (y i)) {ℓ q Z : ℕ} (hlen : ∀ i ∈ s, (p i).length ≤ ℓ)
    (hq : 0 < q) (num : (ℓ + 1) * Fintype.card I ≤ q * Z) : (saturated s p q).card ≤ Z := by
  classical
  have hcount : (saturated s p q).card * q ≤ s.card * (ℓ + 1) := by
    apply Finset.card_mul_le_card_mul (fun v i => Internal (p i) v)
    · intro v hv
      exact (Finset.mem_filter.mp hv).2.ge
    · intro i hi
      calc
        _ ≤ (p i).support.toFinset.card := Finset.card_le_card (by
          intro v hv
          exact List.mem_toFinset.mpr ((Finset.mem_bipartiteBelow _).mp hv).2.1)
        _ ≤ (p i).support.length := List.toFinset_card_le _
        _ ≤ ℓ + 1 := by rw [Walk.length_support]; exact Nat.add_le_add_right (hlen i hi) 1
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q * (saturated s p q).card ≤ (ℓ + 1) * s.card := by simpa only [mul_comm] using hcount
    _ ≤ (ℓ + 1) * Fintype.card I := Nat.mul_le_mul_left _ s.card_le_univ
    _ ≤ q * Z := num

private noncomputable def usedGraph (s : Finset I) (p : ∀ i, R.Walk (x i) (y i)) :
    SimpleGraph V :=
  ⨆ i ∈ s, (p i).toSubgraph.spanningCoe

private theorem path_neighbors_le_two {a b v : V} {p : R.Walk a b} (hp : p.IsPath)
    (hv : v ∈ p.support) : (p.toSubgraph.neighborSet v).ncard ≤ 2 := by
  by_cases hn : p.Nil
  · cases hn
    simp [neighborSet_singletonSubgraph]
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  by_cases hz : k = 0
  · simp [hz, hp.neighborSet_toSubgraph_startpoint hn]
  by_cases he : k = p.length
  · simp [he, hp.neighborSet_toSubgraph_endpoint hn]
  exact (hp.ncard_neighborSet_toSubgraph_internal_eq_two hz (lt_of_le_of_ne hk he)).le

open scoped Classical in
/-- Every processed path through `v` is charged either to an internal use or to a terminal. -/
private theorem support_users_card_le [Fintype I] (s : Finset I) (p : ∀ i, R.Walk (x i) (y i))
    (v : V) : (s.filter fun i => v ∈ (p i).support).card ≤
      (internalUsers s p v).card + terminalLoad x y v := by
  classical
  let ends := Finset.univ.filter fun i => x i = v ∨ y i = v
  have hsub : (s.filter fun i => v ∈ (p i).support) ⊆ internalUsers s p v ∪ ends := by
    intro i hi
    obtain ⟨hi, hv⟩ := Finset.mem_filter.mp hi
    by_cases ht : x i = v ∨ y i = v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    · push Not at ht
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hv, ht.1.symm, ht.2.symm⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le ..)

private theorem usedGraph_degree_le [Fintype V] [Fintype I] (s : Finset I)
    (p : ∀ i, R.Walk (x i) (y i)) {q m : ℕ} (hp : ∀ i ∈ s, (p i).IsPath)
    (cap : ∀ v, (internalUsers s p v).card ≤ q) (load : ∀ v, terminalLoad x y v ≤ m)
    (v : V) : ((usedGraph s p).neighborSet v).ncard ≤ 2 * (q + m) := by
  classical
  let through := s.filter fun i => v ∈ (p i).support
  have cover : (usedGraph s p).neighborSet v ⊆ ⋃ i ∈ through, (p i).toSubgraph.neighborSet v := by
    intro w hw
    obtain ⟨i, hi, h⟩ : ∃ i ∈ s, (p i).toSubgraph.Adj v w := by
      simpa only [usedGraph, mem_neighborSet, iSup_adj, Subgraph.spanningCoe_adj, exists_prop] using hw
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, Walk.mem_support_of_adj_toSubgraph h⟩, h⟩
  calc
    _ ≤ (⋃ i ∈ through, (p i).toSubgraph.neighborSet v).ncard := Set.ncard_le_ncard cover
    _ ≤ ∑ i ∈ through, ((p i).toSubgraph.neighborSet v).ncard := through.set_ncard_biUnion_le _
    _ ≤ ∑ _i ∈ through, 2 := Finset.sum_le_sum fun i hi =>
      path_neighbors_le_two (hp i (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2
    _ = 2 * through.card := by simp [mul_comm]
    _ ≤ 2 * (q + m) := Nat.mul_le_mul_left _
      ((support_users_card_le s p v).trans (Nat.add_le_add (cap v) (load v)))

private theorem mem_usedGraph_edgeSet (s : Finset I) (p : ∀ i, R.Walk (x i) (y i))
    {i : I} (hi : i ∈ s) {e : Sym2 V} (he : e ∈ (p i).edges) : e ∈ (usedGraph s p).edgeSet := by
  simp only [usedGraph, edgeSet_iSup, Set.mem_iUnion, Subgraph.edgeSet_spanningCoe,
    Walk.mem_edges_toSubgraph, exists_prop]
  exact ⟨i, hi, he⟩

open scoped Classical in
/-- Adding a path that avoids saturated vertices internally preserves the cap. -/
private theorem cap_insert [Fintype V] {s : Finset I} {i : I} (hi : i ∉ s)
    (p : ∀ j, R.Walk (x j) (y j)) (w : R.Walk (x i) (y i)) {q : ℕ}
    (cap : ∀ v, (internalUsers s p v).card ≤ q) (avoid : ∀ v, Internal w v → v ∉ saturated s p q)
    (v : V) : (internalUsers (insert i s) (Function.update p i w) v).card ≤ q := by
  classical
  have keep : internalUsers s (Function.update p i w) v = internalUsers s p v := by
    apply Finset.filter_congr
    intro j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
  have step : internalUsers (insert i s) (Function.update p i w) v =
      if Internal w v then insert i (internalUsers s p v) else internalUsers s p v := by
    unfold internalUsers at keep ⊢
    rw [Finset.filter_insert, Function.update_self, keep]
  rw [step]
  by_cases hv : Internal w v
  · have hnot : i ∉ internalUsers s p v := fun h => hi (Finset.mem_filter.mp h).1
    rw [if_pos hv, Finset.card_insert_of_notMem hnot]
    have hne : (internalUsers s p v).card ≠ q := fun h =>
      avoid v hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (cap v) hne)
  · simpa only [if_neg hv] using cap v

open scoped Classical in
/-- Pack bounded-length, pairwise edge-disjoint paths for all demands in a robust router. -/
theorem pack_of_robustRouter [Fintype V] {I : Type*} [Fintype I] (R : SimpleGraph V) (T : Finset V)
    (x y : I → V) (ℓ q Z m : ℕ) (hx : ∀ i, x i ∈ T) (hy : ∀ i, y i ∈ T)
    (load : ∀ v, terminalLoad x y v ≤ m) (hq : 0 < q)
    (num : (ℓ + 1) * Fintype.card I ≤ q * Z) (rob : RobustRouter R T ℓ Z (2 * (q + m))) :
    ∃ paths : ∀ i, R.Walk (x i) (y i), (∀ i, (paths i).IsPath ∧ (paths i).length ≤ ℓ) ∧
      ∀ i j, i ≠ j → Disjoint (paths i).edges.toFinset (paths j).edges.toFinset := by
  classical
  have pack (s : Finset I) : ∃ p : ∀ i, R.Walk (x i) (y i),
      (∀ i ∈ s, (p i).IsPath ∧ (p i).length ≤ ℓ) ∧
      (s : Set I).PairwiseDisjoint (fun i => (p i).edges.toFinset) ∧
      ∀ v, (internalUsers s p v).card ≤ q := by
    induction s using Finset.induction_on with
    | empty =>
      -- Only processed indices are constrained; initialize the family with arbitrary routes.
      have seed (i : I) := rob ⊥ (by intro v; simp) ∅ (by simp)
        _ (hx i) _ (hy i)
      exact ⟨fun i => (seed i).choose, by simp [internalUsers]⟩
    | @insert i s hi ih =>
      obtain ⟨p, hp, hd, cap⟩ := ih
      obtain ⟨w, hw, hlen, hedges, havoid⟩ := rob (usedGraph s p)
        (usedGraph_degree_le s p (fun j hj => (hp j hj).1) cap load) (saturated s p q)
        (saturated_card_le s p (fun j hj => (hp j hj).2) hq num) _ (hx i) _ (hy i)
      let p' := Function.update p i w
      have hnew : p' i = w := Function.update_self ..
      have hold (j : I) (hj : j ∈ s) : p' j = p j :=
        Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj) ..
      refine ⟨p', ?_, ?_, cap_insert hi p w cap (fun v hv => havoid v hv.1 hv.2.1 hv.2.2)⟩
      · intro j hj
        obtain rfl | hj := Finset.mem_insert.mp hj
        · rw [hnew]; exact ⟨hw, hlen⟩
        · rw [hold j hj]; exact hp j hj
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem (show i ∉ (s : Set I) from hi)]
        constructor
        · intro j hj k hk hjk
          change Disjoint (p' j).edges.toFinset (p' k).edges.toFinset
          rw [hold j hj, hold k hk]
          exact hd hj hk hjk
        · intro j hj
          rw [hnew, hold j hj]
          exact Finset.disjoint_left.mpr fun e he h => hedges e (List.mem_toFinset.mp he)
            (mem_usedGraph_edgeSet s p hj (List.mem_toFinset.mp h))
  obtain ⟨p, hp, hd, _⟩ := pack Finset.univ
  exact ⟨p, fun i => hp i (Finset.mem_univ _), fun i j hij =>
    hd (Finset.mem_univ i) (Finset.mem_univ j) hij⟩

end Erdos184.Dense
