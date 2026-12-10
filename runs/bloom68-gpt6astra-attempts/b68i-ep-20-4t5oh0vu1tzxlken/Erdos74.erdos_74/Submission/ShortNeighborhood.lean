import Submission.BoundedRoots
import Submission.ColorRepair

/-!
# Localizing short odd closed walks near a finite edge transversal

`oddLoopNeighborhood G L r` consists of the vertices joined by a walk of length
at most `r + L` to the base of an odd closed walk of length at most `L`.
The extra `L` ensures that the entire odd walk lies in the neighborhood,
without rotating closed walks. The connecting walk also lies in the neighborhood.

If deleting a finite edge set `E` destroys all odd closed walks up to length `D`,
where `L ≤ D`, every vertex of this neighborhood has a walk in the edge-deleted
induced graph of length at most `r + 2 * L` to an endpoint of `E`. There are at
most `2 * E.card` such roots. Thus the bounded-roots theorem makes the induced
graph bipartite when `boundedRootsBound (2 * s) (r + 2 * L) ≤ D` and `E.card ≤ s`.

Only the deleted edge set is finite; the ambient vertex type is arbitrary.
This file is independent of `Submission.Spec`.
-/

namespace Erdos74Aux

open SimpleGraph

universe u

/-- Vertices within walk distance `r + L` of the base of a short odd closed walk.
The slack `L` includes every vertex of the loop, without any rotation convention. -/
def oddLoopNeighborhood {V : Type u} (G : SimpleGraph V) (L r : ℕ) : Set V :=
  {x | ∃ u, ∃ p : G.Walk u u,
    Odd p.length ∧ p.length ≤ L ∧ ∃ q : G.Walk x u, q.length ≤ r + L}

@[simp] theorem mem_oddLoopNeighborhood_iff
    {V : Type u} {G : SimpleGraph V} {L r : ℕ} {x : V} :
    x ∈ oddLoopNeighborhood G L r ↔
      ∃ u, ∃ p : G.Walk u u,
        Odd p.length ∧ p.length ≤ L ∧ ∃ q : G.Walk x u, q.length ≤ r + L := Iff.rfl

/-- The neighborhood is monotone in both the loop-length and radius parameters. -/
theorem oddLoopNeighborhood_mono
    {V : Type u} (G : SimpleGraph V) {L L' r r' : ℕ}
    (hL : L ≤ L') (hr : r ≤ r') :
    oddLoopNeighborhood G L r ⊆ oddLoopNeighborhood G L' r' := by
  rintro x ⟨u, p, hpodd, hplen, q, hqlen⟩
  exact ⟨u, p, hpodd, hplen.trans hL, q, hqlen.trans (Nat.add_le_add hr hL)⟩

/-- Monotonicity in the maximum length of the odd loop. -/
theorem oddLoopNeighborhood_mono_length
    {V : Type u} (G : SimpleGraph V) (r : ℕ) :
    Monotone (fun L => oddLoopNeighborhood G L r) :=
  fun _ _ hL => oddLoopNeighborhood_mono G hL le_rfl

/-- Monotonicity in the radius. -/
theorem oddLoopNeighborhood_mono_radius
    {V : Type u} (G : SimpleGraph V) (L : ℕ) :
    Monotone (oddLoopNeighborhood G L) :=
  fun _ _ hr => oddLoopNeighborhood_mono G le_rfl hr

/-- The base of every odd closed walk of length at most `L` is in the neighborhood. -/
theorem mem_oddLoopNeighborhood_of_odd_closedWalk
    {V : Type u} {G : SimpleGraph V} {L r : ℕ} {u : V}
    (p : G.Walk u u) (hpodd : Odd p.length) (hplen : p.length ≤ L) :
    u ∈ oddLoopNeighborhood G L r :=
  ⟨u, p, hpodd, hplen, Walk.nil, by simp⟩

/-- Every vertex of a short odd closed walk is in the neighborhood: reverse
its prefix to obtain a walk back to the same base. -/
theorem mem_oddLoopNeighborhood_of_mem_support
    {V : Type u} {G : SimpleGraph V} {L r : ℕ} {u x : V}
    (p : G.Walk u u) (hpodd : Odd p.length) (hplen : p.length ≤ L)
    (hx : x ∈ p.support) : x ∈ oddLoopNeighborhood G L r := by
  classical
  refine ⟨u, p, hpodd, hplen, (p.takeUntil x hx).reverse, ?_⟩
  have htake := p.length_takeUntil_le_length hx
  simp only [Walk.length_reverse]
  omega

/-- All vertices of a witnessing walk to the odd-loop base remain in the
neighborhood, since the suffix from each such vertex is no longer. -/
theorem support_subset_oddLoopNeighborhood_of_walk
    {V : Type u} {G : SimpleGraph V} {L r : ℕ} {u x : V}
    (p : G.Walk u u) (hpodd : Odd p.length) (hplen : p.length ≤ L)
    (q : G.Walk x u) (hqlen : q.length ≤ r + L) :
    ∀ y ∈ q.support, y ∈ oddLoopNeighborhood G L r := by
  classical
  intro y hy
  exact ⟨u, p, hpodd, hplen, q.dropUntil y hy,
    (q.length_dropUntil_le_length hy).trans hqlen⟩

/-- An adjacent vertex lies in the next-radius neighborhood, also allowing the
loop-length cutoff to increase. -/
theorem mem_oddLoopNeighborhood_of_adj
    {V : Type u} {G : SimpleGraph V} {L L' r : ℕ} {x y : V}
    (hx : x ∈ oddLoopNeighborhood G L r) (hL : L ≤ L') (hxy : G.Adj x y) :
    y ∈ oddLoopNeighborhood G L' (r + 1) := by
  obtain ⟨u, p, hpodd, hplen, q, hqlen⟩ := hx
  refine ⟨u, p, hpodd, hplen.trans hL, q.cons hxy.symm, ?_⟩
  simp only [Walk.length_cons]
  omega

/-- If a walk meets a deleted edge, its prefix before the first such edge is a
walk in the edge-deleted graph to an endpoint of `E`. Its support is contained
in the original support, so any prescribed vertex-set constraint is retained. -/
theorem exists_deleteEdges_walk_to_edgeEndpoints
    {V : Type u} {G : SimpleGraph V} (E : Finset (Sym2 V))
    {x y : V} (p : G.Walk x y) (hhit : ∃ e ∈ p.edges, e ∈ E) :
    ∃ z ∈ edgeEndpoints E, ∃ q : (G.deleteEdges (E : Set (Sym2 V))).Walk x z,
      q.length ≤ p.length ∧ ∀ w ∈ q.support, w ∈ p.support := by
  classical
  induction p with
  | nil => simp at hhit
  | @cons x y z h p ih =>
      by_cases he : s(x, y) ∈ E
      · refine ⟨x, (pair_mem_edgeEndpoints E he).1, Walk.nil, by simp, ?_⟩
        intro w hw
        obtain rfl := Walk.mem_support_nil_iff.mp hw
        exact (p.cons h).start_mem_support
      · have hhit' : ∃ e ∈ p.edges, e ∈ E := by
          obtain ⟨e, hewalk, heE⟩ := hhit
          rcases List.mem_cons.mp hewalk with rfl | hetail
          · exact (he heE).elim
          · exact ⟨e, hetail, heE⟩
        obtain ⟨w, hw, q, hqlen, hqsupp⟩ := ih hhit'
        refine ⟨w, hw, q.cons (deleteEdges_adj.mpr ⟨h, he⟩), ?_, ?_⟩
        · simpa only [Walk.length_cons] using Nat.add_le_add_right hqlen 1
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact (p.cons h).start_mem_support
          · exact p.support_subset_support_cons h (hqsupp a ha)

/-- An odd closed walk must meet the deleted edge set if no equally short odd
closed walk survives deletion. The deleted set need not itself consist of edges. -/
theorem odd_closedWalk_hits_deleteEdges
    {V : Type u} {G : SimpleGraph V} (E : Set (Sym2 V)) (D : ℕ)
    (hnoOdd : ∀ x (p : (G.deleteEdges E).Walk x x), p.length ≤ D → ¬ Odd p.length)
    {u : V} (p : G.Walk u u) (hpodd : Odd p.length) (hplen : p.length ≤ D) :
    ∃ e ∈ p.edges, e ∈ E := by
  classical
  by_contra! havoid
  have hlen : (p.toDeleteEdges E havoid).length ≤ D := by simpa using hplen
  have hodd : Odd (p.toDeleteEdges E havoid).length := by simpa using hpodd
  exact hnoOdd u (p.toDeleteEdges E havoid) hlen hodd

/-- The geometric localization step. Every vertex in the odd-loop neighborhood
has a short walk to a deleted-edge endpoint, avoiding all deleted edges and
remaining entirely in the same neighborhood. No bound on `E.card` is needed. -/
theorem exists_short_deleteEdges_walk_to_edgeEndpoints
    {V : Type u} (G : SimpleGraph V) (E : Finset (Sym2 V)) (L r : ℕ)
    (hnoOdd : ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
      p.length ≤ L → ¬ Odd p.length)
    {x : V} (hx : x ∈ oddLoopNeighborhood G L r) :
    ∃ z ∈ edgeEndpoints E, ∃ q : (G.deleteEdges (E : Set (Sym2 V))).Walk x z,
      q.length ≤ r + 2 * L ∧ ∀ y ∈ q.support, y ∈ oddLoopNeighborhood G L r := by
  obtain ⟨u, p, hpodd, hplen, q, hqlen⟩ := hx
  obtain ⟨e, hep, heE⟩ :=
    odd_closedWalk_hits_deleteEdges (E : Set (Sym2 V)) L hnoOdd p hpodd hplen
  have hhit : ∃ e ∈ (q.append p).edges, e ∈ E :=
    ⟨e, by simp only [Walk.edges_append, List.mem_append]; exact Or.inr hep, heE⟩
  obtain ⟨z, hz, a, halen, hasupp⟩ :=
    exists_deleteEdges_walk_to_edgeEndpoints E (q.append p) hhit
  refine ⟨z, hz, a, ?_, ?_⟩
  · simp only [Walk.length_append] at halen
    omega
  · intro y hy
    rcases (Walk.mem_support_append_iff q p).mp (hasupp y hy) with hyq | hyp
    · exact support_subset_oddLoopNeighborhood_of_walk p hpodd hplen q hqlen y hyq
    · exact mem_oddLoopNeighborhood_of_mem_support p hpodd hplen hyp

/-- A finite transversal of short odd closed walks makes the odd-loop neighborhood
bipartite after deletion, provided the no-odd-walk cutoff dominates the bounded-root
bound. The roots are precisely the deleted-edge endpoints in the neighborhood.
There is no finiteness or decidable-equality assumption on the ambient vertex type. -/
theorem isBipartite_deleteEdges_induce_oddLoopNeighborhood
    {V : Type u} (G : SimpleGraph V) (E : Finset (Sym2 V)) (s L r D : ℕ)
    (hcard : E.card ≤ s) (hL : L ≤ D)
    (hbound : boundedRootsBound (2 * s) (r + 2 * L) ≤ D)
    (hnoOdd : ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
      p.length ≤ D → ¬ Odd p.length) :
    ((G.deleteEdges (E : Set (Sym2 V))).induce (oddLoopNeighborhood G L r)).IsBipartite := by
  classical
  let N := oddLoopNeighborhood G L r
  let H := (G.deleteEdges (E : Set (Sym2 V))).induce N
  let T : Finset N := (edgeEndpoints E).subtype (· ∈ N)
  have hTcard : T.card ≤ 2 * s := by
    calc
      T.card = ((edgeEndpoints E).filter (· ∈ N)).card := Finset.card_subtype _ _
      _ ≤ (edgeEndpoints E).card := Finset.card_filter_le _ _
      _ ≤ 2 * E.card := card_edgeEndpoints_le E
      _ ≤ 2 * s := Nat.mul_le_mul_left 2 hcard
  apply isBipartite_of_bounded_roots H T (2 * s) (r + 2 * L) hTcard
  · intro x
    obtain ⟨z, hz, q, hqlen, hqsupp⟩ :=
      exists_short_deleteEdges_walk_to_edgeEndpoints G E L r
        (fun x p hp => hnoOdd x p (hp.trans hL)) x.property
    let z' : N := ⟨z, hqsupp z q.end_mem_support⟩
    refine ⟨z', Finset.mem_subtype.mpr hz, q.induce N hqsupp, ?_⟩
    have hlen : (q.induce N hqsupp).length = q.length := by
      calc
        _ = ((q.induce N hqsupp).map (Embedding.induce N).toHom).length :=
          (Walk.length_map _ _).symm
        _ = q.length := by rw [Walk.map_induce]; rfl
    exact hlen.trans_le hqlen
  · intro x p hp
    let f : H →g G.deleteEdges (E : Set (Sym2 V)) := ⟨Subtype.val, fun h => h⟩
    have hlen : (p.map f).length ≤ D := by
      simpa only [Walk.length_map] using hp.trans hbound
    simpa only [Walk.length_map] using hnoOdd x.val (p.map f) hlen

end Erdos74Aux
