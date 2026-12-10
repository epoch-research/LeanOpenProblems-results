import Submission.ProtectedRotationDynamics

/-!
# Original-star closure and the Pósa cardinality bound

The closed neighborhood is always taken in the unchanged ambient graph.
The first-deleted-edge lemma proves persistence of original path edges whose
two ends are not reachable endpoints. The associated incident-edge invariant
shows that a vertex with no original path neighbor in the endpoint set never
acquires such a path neighbor. This gives the predecessor/successor inclusion,
including at the fixed root, without independence or disjoint-star assumptions.
-/

set_option autoImplicit false

namespace ProtectedRotation

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {a : V} {n : ℕ}

/-- Complete closed neighborhood in the original graph, including every chord
and all shared neighbors. No graph is induced or modified in this definition. -/
noncomputable def closedNeighborhood (G : SimpleGraph V) (R : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∈ R ∨ ∃ x ∈ R, G.Adj x v)

@[simp] theorem mem_closedNeighborhood (G : SimpleGraph V) (R : Finset V) (v : V) :
    v ∈ closedNeighborhood G R ↔ v ∈ R ∨ ∃ x ∈ R, G.Adj x v := by
  classical
  simp [closedNeighborhood]

theorem subset_closedNeighborhood (G : SimpleGraph V) (R : Finset V) :
    R ⊆ closedNeighborhood G R := fun _ hv => (mem_closedNeighborhood _ _ _).mpr (.inl hv)

theorem closedNeighborhood_mono (G : SimpleGraph V) {R S : Finset V} (h : R ⊆ S) :
    closedNeighborhood G R ⊆ closedNeighborhood G S := by
  intro v hv
  rcases (mem_closedNeighborhood _ _ _).mp hv with hv | ⟨x, hx, hxa⟩
  · exact subset_closedNeighborhood G S (h hv)
  · exact (mem_closedNeighborhood _ _ _).mpr (.inr ⟨x, h hx, hxa⟩)

@[simp] theorem closedNeighborhood_empty (G : SimpleGraph V) :
    closedNeighborhood G ∅ = ∅ := by
  ext v
  simp

/-- One original closed star already contains `degree + 1` labels. -/
theorem degree_lt_card_closedNeighborhood [DecidableRel G.Adj] {R : Finset V}
    {v : V} (hv : v ∈ R) : G.degree v < (closedNeighborhood G R).card := by
  have hs : insert v (G.neighborFinset v) ⊆ closedNeighborhood G R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact subset_closedNeighborhood G R hv
    · exact (mem_closedNeighborhood _ _ _).mpr
        (.inr ⟨v, hv, (G.mem_neighborFinset v x).mp hx⟩)
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree v] at hc
  omega

namespace IndexedPath

/-- Original-path predecessors of endpoint labels. -/
noncomputable def predecessors (p : IndexedPath G a n) (R : Finset V) : Finset V :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => p i.succ ∈ R)).image
    (fun i => p i.castSucc)

/-- Original-path successors of endpoint labels. -/
noncomputable def successors (p : IndexedPath G a n) (R : Finset V) : Finset V :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => p i.castSucc ∈ R)).image
    (fun i => p i.succ)

omit [Fintype V] in
theorem card_predecessors_le (p : IndexedPath G a n) (R : Finset V) :
    (p.predecessors R).card ≤ R.card := by
  apply (Finset.card_image_le).trans
  apply Finset.card_le_card_of_injOn (fun i : Fin n => p i.succ)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ hij
    exact Fin.succ_injective _ (p.injective hij)

omit [Fintype V] in
theorem card_successors_le (p : IndexedPath G a n) (R : Finset V) :
    (p.successors R).card ≤ R.card := by
  apply (Finset.card_image_le).trans
  apply Finset.card_le_card_of_injOn (fun i : Fin n => p i.castSucc)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ hij
    exact Fin.castSucc_injective _ (p.injective hij)

omit [Fintype V] in
theorem Neighbor.mem_predecessors_or_successors {p : IndexedPath G a n}
    {R : Finset V} {v x : V} (h : p.Neighbor v x) (hx : x ∈ R) :
    v ∈ p.predecessors R ∪ p.successors R := by
  obtain ⟨i, hi, h | h⟩ := h
  · apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [h.2] using hx⟩, h.1⟩
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [h.1] using hx⟩, h.2⟩

/-- First-deleted-edge argument: deleting an original path edge would expose
one of its ends. Hence an edge with both ends outside the full endpoint set
survives every finite rotation sequence. -/
theorem Reachable.original_edge_survives {p q : IndexedPath G a n}
    (h : p.Reachable q) {x y : V} (hx : x ∉ p.endpoints) (hy : y ∉ p.endpoints)
    (he : p.Neighbor x y) : q.Neighbor x y := by
  induction h with
  | refl => exact he
  | @tail q r hpq hqr ih =>
    obtain ⟨i, hi, hc, rfl⟩ := hqr
    have hr : p.Reachable (q.rotate i hi hc) :=
      Relation.ReflTransGen.tail hpq ⟨i, hi, hc, rfl⟩
    have he' : ((q.rotate i hi hc).rotate i hi (q.rotate_closing i hi hc)).Neighbor x y := by
      simpa only [rotate_rotate] using ih
    rcases neighbor_rotate he' with h | h | h
    · exact h
    · exact (hy (h.2 ▸ hr.last_mem)).elim
    · exact (hx (h.2 ▸ hr.last_mem)).elim

/-- At the first rotation that could change the incident edges of `v`, either
`v` is the old endpoint, or the deleted edge at pivot `v` exposes an original
path neighbor of `v`. Both are excluded by the two hypotheses. -/
theorem Reachable.no_endpoint_neighbor {p q : IndexedPath G a n}
    (h : p.Reachable q) {v : V} (hv : v ∉ p.endpoints)
    (h₀ : ∀ x ∈ p.endpoints, ¬p.Neighbor v x) :
    ∀ x ∈ p.endpoints, ¬q.Neighbor v x := by
  induction h with
  | refl => exact h₀
  | @tail q r hpq hqr ih =>
    obtain ⟨i, hi, hc, rfl⟩ := hqr
    have hr : p.Reachable (q.rotate i hi hc) :=
      Relation.ReflTransGen.tail hpq ⟨i, hi, hc, rfl⟩
    intro x hx hnew
    rcases neighbor_rotate hnew with hold | hnew | hnew
    · exact ih x hx hold
    · have hdel : q.Neighbor v (q.rotate i hi hc).last := by
        refine ⟨i.val, by omega, Or.inl ⟨hnew.1.symm, ?_⟩⟩
        exact (q.last_rotate i hi hc).symm
      exact ih _ hr.last_mem hdel
    · exact hv (hnew.2 ▸ (Reachable.last_mem (hpq : p.Reachable q)))

omit [Fintype V] [DecidableEq V] in
/-- All original neighbors of a reachable endpoint are on the common path
support. Maximality concerns rooted simple paths in `G` itself. -/
theorem Reachable.neighbor_mem_original {p q : IndexedPath G a n}
    (hp : p.IsLongest) (h : p.Reachable q) {v : V} (hv : G.Adj q.last v) :
    v ∈ Set.range p.vertex := by
  rw [← h.range_eq]
  exact hp.neighbor_mem q hv

/-- An ambient neighbor of the current endpoint either is its predecessor,
or a proper rotation exposes one of that vertex's current path neighbors.
In both cases the exposed neighbor belongs to the *full* endpoint set. -/
theorem Reachable.expose_neighbor {p q : IndexedPath G a n}
    (hp : p.IsLongest) (h : p.Reachable q) {v : V} (hv : G.Adj q.last v) :
    ∃ x ∈ p.endpoints, q.Neighbor v x := by
  obtain ⟨i, hi⟩ := hp.neighbor_mem q hv
  have hil : i.val < n := by
    have hne : i ≠ Fin.last n := by
      intro heq
      apply hv.ne
      simpa only [heq, last] using hi
    have hn : i.val ≠ n := fun hn => hne (Fin.ext hn)
    omega
  by_cases hip : i.val + 2 ≤ n
  · let r := q.rotate i hip (by simpa only [hi] using hv.symm)
    have hr : p.Reachable r := h.trans (Reachable.single ⟨i, hip, _, rfl⟩)
    refine ⟨r.last, hr.last_mem, i.val, hil, Or.inl ⟨hi, ?_⟩⟩
    exact (q.last_rotate i hip _).symm
  · refine ⟨q.last, h.last_mem, i.val, hil, Or.inl ⟨hi, ?_⟩⟩
    unfold last
    congr 1
    apply Fin.ext
    simp only [Fin.val_last]
    omega

/-- Pósa's original-path predecessor/successor containment for the complete
original closed neighborhood, including the fixed-root boundary case. -/
theorem closedNeighborhood_endpoints_subset {p : IndexedPath G a n} (hp : p.IsLongest) :
    closedNeighborhood G p.endpoints ⊆
      p.endpoints ∪ (p.predecessors p.endpoints ∪ p.successors p.endpoints) := by
  intro v hv
  by_contra hout
  have hnot := Finset.notMem_union.mp hout
  have hvR : v ∉ p.endpoints := hnot.1
  have h₀ : ∀ x ∈ p.endpoints, ¬p.Neighbor v x := by
    intro x hx he
    exact hnot.2 (he.mem_predecessors_or_successors hx)
  rcases (mem_closedNeighborhood G p.endpoints v).mp hv with hv | ⟨x, hx, hxa⟩
  · exact hvR hv
  · obtain ⟨q, hq, rfl⟩ := (p.mem_endpoints x).mp hx
    obtain ⟨y, hy, hpath⟩ := hq.expose_neighbor hp hxa
    exact hq.no_endpoint_neighbor hvR h₀ y hy hpath

/-- The closed original support of all reachable endpoints has order at most
three times the number of endpoints. Shared neighbors are counted only once. -/
theorem card_closedNeighborhood_endpoints_le {p : IndexedPath G a n} (hp : p.IsLongest) :
    (closedNeighborhood G p.endpoints).card ≤ 3 * p.endpoints.card := by
  have hsub := Finset.card_le_card (closedNeighborhood_endpoints_subset hp)
  have h₁ := Finset.card_union_le p.endpoints
    (p.predecessors p.endpoints ∪ p.successors p.endpoints)
  have h₂ := Finset.card_union_le (p.predecessors p.endpoints) (p.successors p.endpoints)
  have h₃ := p.card_predecessors_le p.endpoints
  have h₄ := p.card_successors_le p.endpoints
  omega

end IndexedPath
end ProtectedRotation
