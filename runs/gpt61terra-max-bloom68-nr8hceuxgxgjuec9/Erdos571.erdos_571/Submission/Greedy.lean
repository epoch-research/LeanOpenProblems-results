import Submission.Branching

/-!
# Greedy exposure from integer balance in a forest

An integer-density balanced rooted tree can be exposed one unrooted vertex at a
 time, each with at least t neighbors among roots and previously exposed vertices.
 This file formalizes the finite-forest extraction independently of any field.
-/

open Finset
open scoped Classical

namespace E571Greedy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges with at least one endpoint in S. -/
noncomputable def incidentEdges (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => e ∉ Sᶜ.sym2

/-- The definition is exactly the set of graph edges incident to S. -/
theorem mem_incidentEdges_iff (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) :
    e ∈ incidentEdges G S ↔ e ∈ G.edgeFinset ∧ ∃ v ∈ S, v ∈ e := by
  classical
  refine Sym2.inductionOn e ?_
  intro x y
  simp [incidentEdges, Sym2.mem_iff]
  aesop

/-- The number of neighbors outside the remaining vertex set. -/
noncomputable def externalDegree (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v \ S).card

/-- Integer balance, expressed without rational division. -/
noncomputable def BalancedAtLeast (G : SimpleGraph V) (U : Finset V) (t : ℕ) : Prop :=
  ∀ S ⊆ U, t * S.card ≤ (incidentEdges G S).card

/-- The Bukh–Conlon balance inequality, cross-multiplied by |U|. -/
noncomputable def BalancedDensity (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ S ⊆ U, G.edgeFinset.card * S.card ≤ U.card * (incidentEdges G S).card

/-- An integer-density balanced rooted graph satisfies `BalancedAtLeast`. -/
theorem balancedAtLeast_of_integer_density (G : SimpleGraph V) (U : Finset V) (t : ℕ)
    (hU : 0 < U.card) (hden : G.edgeFinset.card = t * U.card)
    (hbal : BalancedDensity G U) : BalancedAtLeast G U t := by
  intro S hS
  have hh := hbal S hS
  rw [hden] at hh
  apply Nat.le_of_mul_le_mul_left (c := U.card) ?_ hU
  calc
    U.card * (t * S.card) = (t * U.card) * S.card := by ring
    _ ≤ U.card * (incidentEdges G S).card := hh

/-- An exposure order: at each step the next vertex has t neighbors outside
    the current remaining set. The recursion also enforces using each vertex
    of the original remaining set exactly once. -/
noncomputable def GreedyOrder (G : SimpleGraph V) (t : ℕ) : Finset V → List V → Prop
  | S, [] => S = ∅
  | S, v :: tail => v ∈ S ∧ t ≤ externalDegree G S v ∧ GreedyOrder G t (S.erase v) tail

/-- A greedy order lists every vertex of the original set exactly once. -/
theorem greedyOrder_nodup_toFinset (G : SimpleGraph V) (t : ℕ) (U : Finset V)
    (l : List V) (h : GreedyOrder G t U l) : l.Nodup ∧ l.toFinset = U := by
  classical
  induction l generalizing U with
  | nil =>
    have hU : U = ∅ := h
    simp [hU]
  | cons v tail ih =>
    obtain ⟨hv, _, ht⟩ := h
    obtain ⟨hnodup, hset⟩ := ih (U.erase v) ht
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨?_, hnodup⟩
      intro hmem
      have hh : v ∈ U.erase v := by
        rw [← hset]
        simpa using hmem
      exact (Finset.mem_erase.mp hh).1 rfl
    · simp [hset, Finset.insert_erase hv]

/-- A nonempty finite forest has strictly fewer internal edges than vertices. -/
theorem internal_edges_lt_card (G : SimpleGraph V) (hacyc : G.IsAcyclic)
    (S : Finset V) (hs : S.Nonempty) :
    (G.edgeFinset ∩ S.sym2).card < S.card := by
  classical
  obtain ⟨x, hx⟩ := hs
  let W := {v : V // v ∈ (S : Set V)}
  letI : Nonempty W := ⟨⟨x, hx⟩⟩
  let H : SimpleGraph W := G.induce (S : Set V)
  have hH : H.IsAcyclic := hacyc.induce (S : Set V)
  obtain ⟨T, hHT, _, hT⟩ := (SimpleGraph.connected_top (V := W)).exists_isTree_le_of_le_of_isAcyclic
    (G := ⊤) (H := H) le_top hH
  have hle : #H.edgeFinset ≤ #T.edgeFinset := Finset.card_le_card (SimpleGraph.edgeFinset_mono hHT)
  have htree := hT.card_edgeFinset
  have hW : Fintype.card W = S.card := by simp [W]
  have hinner : #(G.edgeFinset ∩ S.sym2) = #H.edgeFinset := by
    have hh := SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) S
    rw [SimpleGraph.filter_edgeFinset_toFinset_subset] at hh
    exact hh
  rw [hinner]
  rw [hW] at htree
  omega

/-- Edges with one endpoint in S and the other outside S. -/
noncomputable def crossingEdges (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  (G.interedges S Sᶜ).image fun e => s(e.1, e.2)

/-- Every edge incident to S is internal or crosses the boundary. -/
theorem incident_subset_internal_union_crossing (G : SimpleGraph V) (S : Finset V) :
    incidentEdges G S ⊆ (G.edgeFinset ∩ S.sym2) ∪ crossingEdges G S := by
  classical
  intro e
  refine Sym2.inductionOn e ?_
  intro x y he
  obtain ⟨hG, hS⟩ := Finset.mem_filter.mp he
  have hnot : ¬ (x ∉ S ∧ y ∉ S) := by
    simpa only [Finset.mk_mem_sym2_iff, Finset.mem_compl] using hS
  have hxy : G.Adj x y := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp hG)
  apply Finset.mem_union.mpr
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · left
      exact Finset.mem_inter.mpr ⟨hG, Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩⟩
    · right
      apply Finset.mem_image.mpr
      refine ⟨(x, y), ?_, rfl⟩
      exact (G.mk_mem_interedges_iff).mpr ⟨hx, Finset.mem_compl.mpr hy, hxy⟩
  · have hy : y ∈ S := by
      by_contra hy
      exact hnot ⟨hx, hy⟩
    right
    apply Finset.mem_image.mpr
    refine ⟨(y, x), ?_, Sym2.eq_swap⟩
    exact (G.mk_mem_interedges_iff).mpr ⟨hy, Finset.mem_compl.mpr hx, hxy.symm⟩

/-- If each vertex of S has at most k neighbors outside S, there are at most
    k|S| boundary edges. -/
theorem crossing_card_le (G : SimpleGraph V) (S : Finset V) (k : ℕ)
    (hdeg : ∀ v ∈ S, externalDegree G S v ≤ k) :
    (crossingEdges G S).card ≤ S.card * k := by
  classical
  let pieces : V → Finset (V × V) := fun x => (G.neighborFinset x \ S).image fun y => (x, y)
  have hsub : G.interedges S Sᶜ ⊆ S.biUnion pieces := by
    intro e he
    obtain ⟨x, y⟩ := e
    obtain ⟨hx, hy, hadj⟩ := (G.mk_mem_interedges_iff).mp he
    refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩
    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hadj, Finset.mem_compl.mp hy⟩
  have hpieces : ∀ x ∈ S, (pieces x).card ≤ k := by
    intro x hx
    exact Finset.card_image_le.trans (hdeg x hx)
  calc
    (crossingEdges G S).card ≤ (G.interedges S Sᶜ).card := Finset.card_image_le
    _ ≤ (S.biUnion pieces).card := Finset.card_le_card hsub
    _ ≤ S.card * k := Finset.card_biUnion_le_card_mul S pieces k hpieces

/-- A balanced nonempty set in a forest has a vertex with at least t neighbors
    outside the set. -/
theorem exists_high_external_degree (G : SimpleGraph V) (hacyc : G.IsAcyclic)
    (U S : Finset V) (t : ℕ) (hbal : BalancedAtLeast G U t)
    (hSU : S ⊆ U) (hs : S.Nonempty) :
    ∃ v ∈ S, t ≤ externalDegree G S v := by
  classical
  by_cases ht : t = 0
  · subst t
    obtain ⟨v, hv⟩ := hs
    exact ⟨v, hv, Nat.zero_le _⟩
  · have htpos : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    by_contra hnone
    have hdegree : ∀ v ∈ S, externalDegree G S v ≤ t - 1 := by
      intro v hv
      have hh : ¬ t ≤ externalDegree G S v := by
        intro hh
        exact hnone ⟨v, hv, hh⟩
      omega
    have hcross := crossing_card_le G S (t-1) hdegree
    have hinterior := internal_edges_lt_card G hacyc S hs
    have hincident : (incidentEdges G S).card ≤
        (G.edgeFinset ∩ S.sym2).card + (crossingEdges G S).card := by
      exact (Finset.card_le_card (incident_subset_internal_union_crossing G S)).trans
        (Finset.card_union_le _ _)
    have hbad : (incidentEdges G S).card < t * S.card := by
      calc
        _ ≤ (G.edgeFinset ∩ S.sym2).card + (crossingEdges G S).card := hincident
        _ < S.card + S.card*(t-1) := Nat.add_lt_add_of_lt_of_le hinterior hcross
        _ = t*S.card := by
          have hh : t - 1 + 1 = t := Nat.sub_add_cancel htpos
          nlinarith
    exact (not_lt_of_ge (hbal S hSU)) hbad

/-- Every integer-balanced forest has a full greedy exposure order. For a rooted
    tree, take U to be the unrooted vertices: outside the remaining set consists
    precisely of roots and already exposed vertices. -/
theorem exists_greedy_order (G : SimpleGraph V) (hacyc : G.IsAcyclic)
    (U : Finset V) (t : ℕ) (hbal : BalancedAtLeast G U t) :
    ∃ l : List V, GreedyOrder G t U l := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases he : U = ∅
    · exact ⟨[], he⟩
    · obtain ⟨v, hv, hdeg⟩ := exists_high_external_degree G hacyc U U t hbal
        (Finset.Subset.refl _) (Finset.nonempty_iff_ne_empty.mpr he)
      have hbal' : BalancedAtLeast G (U.erase v) t := by
        intro S hS
        exact hbal S (hS.trans (Finset.erase_subset _ _))
      obtain ⟨tail, htail⟩ := ih (U.erase v) (Finset.erase_ssubset hv) hbal'
      exact ⟨v :: tail, hv, hdeg, htail⟩

end E571Greedy
