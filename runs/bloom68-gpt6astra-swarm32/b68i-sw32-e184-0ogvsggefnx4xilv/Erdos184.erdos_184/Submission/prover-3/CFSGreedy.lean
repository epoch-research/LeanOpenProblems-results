import Submission.CFSPacking

/-!
# Removing long cycles by finite edge-count induction

The output is an exact partial edge decomposition, not merely an upper bound
on a numerical decomposition parameter. Every paid piece is a genuine cycle.
-/

open scoped Classical

set_option maxHeartbeats 800000

namespace CFSApproximation

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma cycle_connected_regular {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    p.toSubgraph.coe.Connected ∧ p.toSubgraph.coe.IsRegularOfDegree 2 := by
  refine ⟨p.toSubgraph_connected.coe, ?_⟩
  intro u
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard,
    hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp u.property)]

lemma cycle_good {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Good p.toSubgraph.coe := by
  left
  simpa only [IsRegularOfDegree, degree, neighborFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using
    cycle_connected_regular hp

lemma trail_edge_count {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    p.toSubgraph.coe.edgeFinset.card = p.length := by
  rw [coe_edgeFinset_card, p.edgeSet_toSubgraph]
  simp only [Walk.edgeSet, ← List.coe_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

/-- Greedily remove cycles of length at least `L`. The number of paid cycles
multiplied by `L`, plus all remaining edges, is at most the initial edge count.
No assumptions about the existence of approximate decompositions are used. -/
theorem exists_no_long_cycle_packing (G : SimpleGraph V) {L : ℕ} (hL : 0 < L) :
    ∃ P : Packing G,
      (∀ (v : V) (p : P.residual.Walk v v), p.IsCycle → p.length < L) ∧
      P.pieces.card * L + P.residual.edgeFinset.card ≤ G.edgeFinset.card ∧
      (∀ H ∈ P.pieces, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) := by
  suffices ∀ m : ℕ, ∀ G : SimpleGraph V, G.edgeFinset.card = m →
      ∃ P : Packing G,
        (∀ (v : V) (p : P.residual.Walk v v), p.IsCycle → p.length < L) ∧
        P.pieces.card * L + P.residual.edgeFinset.card ≤ G.edgeFinset.card ∧
        (∀ H ∈ P.pieces, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) from
    this _ G rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G hm
    by_cases hno : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length < L
    · refine ⟨Packing.refl G, hno, ?_, by simp⟩
      simp only [Packing.refl_pieces, Finset.card_empty, Nat.zero_mul, Nat.zero_add,
        edgeFinset_card, Set.fintypeCard_eq_ncard]
      exact le_rfl
    · push Not at hno
      obtain ⟨v, p, hp, hlen⟩ := hno
      let S : Packing G := Packing.single p.toSubgraph (cycle_good hp)
      have hcount : S.residual.edgeFinset.card + p.length = G.edgeFinset.card := by
        simpa only [trail_edge_count hp.isTrail] using
          (Packing.single_edge_count p.toSubgraph (cycle_good hp))
      have hlt : S.residual.edgeFinset.card < m := by omega
      obtain ⟨Q, hQno, hQc, hQcyc⟩ := ih _ hlt S.residual rfl
      refine ⟨S.comp Q, hQno, ?_, ?_⟩
      · have hc := S.comp_card_le Q
        have hSc : S.pieces.card = 1 := Packing.single_card _ _
        rw [hSc] at hc
        have hmul := Nat.mul_le_mul_right L hc
        simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hQc hcount ⊢
        change (S.comp Q).pieces.card * L + Q.residual.edgeSet.ncard ≤ G.edgeSet.ncard
        nlinarith
      · intro H hH
        rcases Finset.mem_union.mp hH with hH | hH
        · have hHp : H = p.toSubgraph := Finset.mem_singleton.mp hH
          subst H
          exact cycle_connected_regular hp
        · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hH
          have hh := hQcyc J hJ
          simp only [IsRegularOfDegree, degree, neighborFinset, Set.toFinset_card,
            ← Nat.card_eq_fintype_card] at hh ⊢
          exact hh

/-- If the initial edge count is at most `nL`, the long-cycle phase pays at
most `n` pieces. This includes the empty graph and empty vertex universe. -/
theorem exists_no_long_cycle_packing_card_le (G : SimpleGraph V) {L n : ℕ}
    (hL : 0 < L) (hm : G.edgeFinset.card ≤ n * L) :
    ∃ P : Packing G,
      (∀ (v : V) (p : P.residual.Walk v v), p.IsCycle → p.length < L) ∧
      P.pieces.card ≤ n := by
  obtain ⟨P, hno, hc, _⟩ := exists_no_long_cycle_packing G hL
  refine ⟨P, hno, ?_⟩
  exact Nat.le_of_mul_le_mul_right
    ((Nat.le_add_right (P.pieces.card * L) _).trans (hc.trans hm)) hL

end CFSApproximation
