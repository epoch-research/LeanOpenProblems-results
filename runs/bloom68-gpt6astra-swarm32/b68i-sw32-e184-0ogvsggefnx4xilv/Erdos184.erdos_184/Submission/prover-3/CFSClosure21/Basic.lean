import Mathlib

/-!
# Reservoir path interfaces for CFS closure

The router is required to use an edge incident to the reservoir at every step.
In particular a direct edge between two outside vertices is never accepted as
an auxiliary closing path.
-/

open SimpleGraph
open scoped BigOperators

namespace CFSClosure21

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The finite actual unordered edge set of a walk. -/
def pathEdges {x y : V} (p : G.Walk x y) : Finset (Sym2 V) := p.edges.toFinset

@[simp]
theorem mem_pathEdges {x y : V} (p : G.Walk x y) (e : Sym2 V) :
    e ∈ pathEdges p ↔ e ∈ p.edges := List.mem_toFinset

/-- Neighbors of a vertex along the particular walk, not in the whole graph. -/
def pathNeighbors {x y : V} (p : G.Walk x y) (v : V) : Finset V :=
  p.support.toFinset.filter (fun w ↦ s(v, w) ∈ p.edges)

@[simp]
theorem mem_pathNeighbors {x y : V} (p : G.Walk x y) (v w : V) :
    w ∈ pathNeighbors p v ↔ s(v, w) ∈ p.edges := by
  simp only [pathNeighbors, Finset.mem_filter, List.mem_toFinset]
  exact and_iff_right_of_imp p.snd_mem_support_of_mem_edges

/-- A simple reservoir path with a uniform length bound. -/
structure UPath (G : SimpleGraph V) (U : Finset V) (L : ℕ) (x y : V) where
  walk : G.Walk x y
  simple : walk.IsPath
  length_le : walk.length ≤ L
  two_le : 2 ≤ walk.length
  internal : ∀ z ∈ walk.support, z ≠ x → z ≠ y → z ∈ U
  touches : ∀ a b, s(a, b) ∈ walk.edges → a ∈ U ∨ b ∈ U

/-- A robust router avoids a small set of reservoir vertices and a bounded
set of already used reservoir-internal edges. All conclusions are actual
walk properties in the original graph. -/
def Router [Fintype V] [DecidableRel G.Adj] (U : Finset V) (L B : ℕ) : Prop :=
  ∀ x y, x ∉ U → y ∉ U → x ≠ y →
    ∀ (W : Finset V) (E : Finset (Sym2 V)), W ⊆ U → W.card ≤ 4 →
      E ⊆ G.edgeFinset → (∀ e ∈ E, e.toFinset ⊆ U) → E.card ≤ B →
      ∃ q : UPath G U L x y,
        (∀ z ∈ q.walk.support, z ≠ x → z ≠ y → z ∉ W) ∧
        Disjoint (pathEdges q.walk) E

/-- At the first endpoint a simple path has at most one path-neighbor. -/
theorem card_pathNeighbors_start_le {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    (pathNeighbors p x).card ≤ 1 := by
  have hs : pathNeighbors p x ⊆ {p.snd} := by
    intro v hv
    apply Finset.mem_singleton.mpr
    exact (hp.snd_of_toSubgraph_adj
      (Walk.adj_toSubgraph_iff_mem_edges.mpr ((mem_pathNeighbors p x v).mp hv))).symm
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

/-- At the last endpoint a simple path has at most one path-neighbor. -/
theorem card_pathNeighbors_end_le {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    (pathNeighbors p y).card ≤ 1 := by
  have hrev : pathNeighbors p.reverse y = pathNeighbors p y := by
    ext v
    simp only [mem_pathNeighbors, Walk.edges_reverse, List.mem_reverse]
  rw [← hrev]
  exact card_pathNeighbors_start_le hp.reverse

/-- Outside the reservoir, path-neighbor incidence is bounded by endpoint
occurrences; internal visits cannot create a hidden incidence charge. -/
theorem card_pathNeighbors_le_endpoints {U : Finset V} {L : ℕ} {x y : V}
    (p : UPath G U L x y) {v : V} (hv : v ∉ U) :
    (pathNeighbors p.walk v).card ≤
      (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  by_cases hx : x = v
  · subst v
    simp only [ite_true]
    exact (card_pathNeighbors_start_le p.simple).trans (Nat.le_add_right 1 _)
  by_cases hy : y = v
  · subst v
    simp only [hx, ite_false, ite_true, zero_add]
    exact card_pathNeighbors_end_le p.simple
  have hempty : pathNeighbors p.walk v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have he := (mem_pathNeighbors p.walk v w).mp hw
    exact hv (p.internal v (p.walk.fst_mem_support_of_mem_edges he) (Ne.symm hx) (Ne.symm hy))
  simp [hx, hy, hempty]

/-- Every path-neighbor of an outside vertex lies in the reservoir. -/
theorem pathNeighbors_subset_reservoir {U : Finset V} {L : ℕ} {x y : V}
    (p : UPath G U L x y) {v : V} (hv : v ∉ U) :
    pathNeighbors p.walk v ⊆ U := by
  intro w hw
  exact (p.touches v w ((mem_pathNeighbors p.walk v w).mp hw)).resolve_left hv

omit [DecidableEq V] in
/-- A vertex at the start of a simple path is absent from its tail support. -/
theorem start_notMem_tail {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    x ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

omit [DecidableEq V] in
/-- Joining a path entirely outside the reservoir to a reverse reservoir path
produces a genuine simple cycle, including when the outside path has length one. -/
theorem isCycle_close {U : Finset V} {L : ℕ} {x y : V} {p : G.Walk x y}
    (hp : p.IsPath) (hout : ∀ z ∈ p.support, z ∉ U) (q : UPath G U L y x) :
    (p.append q.walk).IsCycle := by
  apply hp.isCycle_append q.simple ?_ (Or.inr (by have := q.two_le; omega))
  apply List.disjoint_left.mpr
  intro z hzp hzq
  have hzx : z ≠ x := by
    intro h
    exact start_notMem_tail hp (h ▸ hzp)
  have hzy : z ≠ y := by
    intro h
    exact start_notMem_tail q.simple (h ▸ hzq)
  exact hout z (List.mem_of_mem_tail hzp)
    (q.internal z (List.mem_of_mem_tail hzq) hzy hzx)

/-- Outside-path edges are disjoint from every reservoir-path edge. -/
theorem disjoint_outside_reservoir {U : Finset V} {L : ℕ} {x y a b : V}
    (p : G.Walk x y) (hout : ∀ z ∈ p.support, z ∉ U) (q : UPath G U L a b) :
    Disjoint (pathEdges p) (pathEdges q.walk) := by
  apply Finset.disjoint_left.mpr
  intro e hep heq
  induction e using Sym2.ind with
  | _ v w =>
    have hp' := (mem_pathEdges p _).mp hep
    have hq' := (mem_pathEdges q.walk _).mp heq
    rcases q.touches v w hq' with hv | hw
    · exact hout v (p.fst_mem_support_of_mem_edges hp') hv
    · exact hout w (p.snd_mem_support_of_mem_edges hp') hw

omit [DecidableEq V] in
/-- Edge incidence with U rules out direct one-edge connectors between distinct
outside endpoints. This converts routers which do not state a lower length bound. -/
theorem two_le_length_of_touches {U : Finset V} {x y : V} (p : G.Walk x y)
    (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y)
    (htouch : ∀ a b, s(a,b) ∈ p.edges → a ∈ U ∨ b ∈ U) : 2 ≤ p.length := by
  by_contra hlen
  have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hxy)
  have hone : p.length = 1 := by omega
  let hAdj := Walk.adj_of_length_eq_one hone
  have heq : p = hAdj.toWalk := Walk.eq_of_length_le_one (by omega) (by simp)
  have hbad := htouch x y (by rw [heq]; simp)
  exact hbad.elim hx hy

omit [DecidableEq V] in
/-- Package the standard raw walk interface into a reservoir path. -/
def UPath.ofWalk {U : Finset V} {L : ℕ} {x y : V} (p : G.Walk x y)
    (hp : p.IsPath) (hlen : p.length ≤ L)
    (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y)
    (hint : ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∈ U)
    (htouch : ∀ a b, s(a,b) ∈ p.edges → a ∈ U ∨ b ∈ U) : UPath G U L x y where
  walk := p
  simple := hp
  length_le := hlen
  two_le := two_le_length_of_touches p hx hy hxy htouch
  internal := hint
  touches := htouch

end CFSClosure21
