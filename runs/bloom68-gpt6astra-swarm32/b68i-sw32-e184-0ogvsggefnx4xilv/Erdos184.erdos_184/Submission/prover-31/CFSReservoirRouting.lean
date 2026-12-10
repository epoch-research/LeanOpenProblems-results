import Submission.CFSRankPath

/-!
# Robust routing through a sampled CFS reservoir

The reservoir is assumed to meet the deterministic predecessor sets of one
layering, and the ordinary neighbor set of the other endpoint. The theorem then
survives a specified number of forbidden reservoir vertices and deleted internal
edges. Every edge of the returned path touches the reservoir; in particular the
proof never uses a direct edge between the two outside endpoints.
-/

namespace CFS

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A sufficiently large finite candidate set contains a vertex avoiding forbidden
vertices, saturated vertices, and deleted edges at the current vertex. -/
theorem exists_fresh_candidate (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) (W T : Finset V) (v : V) {τ H R : ℕ}
    (hτ : 0 < τ) (hbudget : 2 * E.card ≤ τ * H)
    (hv : v ∉ saturated E τ) (hT : R ≤ T.card)
    (hmargin : W.card + H + τ < R) :
    ∃ w ∈ T, w ∉ W ∧ w ∉ saturated E τ ∧ s(v, w) ∉ E := by
  classical
  let B := W ∪ saturated E τ ∪ deletedNeighbors E v
  have hsat := saturated_card_le G E hE hτ hbudget
  have hdel := card_deletedNeighbors_le E v
  have hvload : edgeLoad E v < τ := by
    simpa only [mem_saturated, not_le] using hv
  have hB : B.card < T.card := by
    have h1 := Finset.card_union_le W (saturated E τ)
    have h2 := Finset.card_union_le (W ∪ saturated E τ) (deletedNeighbors E v)
    dsimp [B]
    omega
  obtain ⟨w, hwT, hwB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  have hnot : w ∉ W ∧ w ∉ saturated E τ ∧ w ∉ deletedNeighbors E v := by
    simpa [B, or_assoc] using hwB
  exact ⟨w, hwT, hnot.1, hnot.2.1, fun he ↦ hnot.2.2
    ((mem_deletedNeighbors E v w).mpr he)⟩

/-- If only the end vertex of a walk can lie outside `U`, each of its edges meets
`U`. The loopless graph hypothesis is used when both endpoints would be the end. -/
theorem edges_touch_of_support {G : SimpleGraph V} {z root : V}
    (p : G.Walk z root) (U : Finset V)
    (hsupp : ∀ v ∈ p.support, v = root ∨ v ∈ U) :
    ∀ e ∈ p.edges, ∃ v ∈ e, v ∈ U := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have ha := hsupp a (p.fst_mem_support_of_mem_edges he)
    have hb := hsupp b (p.snd_mem_support_of_mem_edges he)
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · have hadj : G.Adj a b := by
          simpa using p.edges_subset_edgeSet he
        exact False.elim (hadj.ne (ha.trans hb.symm))
      · exact ⟨b, by simp, hb⟩
    · exact ⟨a, by simp, ha⟩

/-- A sampled layering and a sampled neighbor set supply a deletion-resilient
simple path through the reservoir. The two endpoints are distinct and outside it.
The deleted edges need only be an actual graph-edge subset internal to `U`.

The explicit `touches U` conclusion is essential when this path closes an
outside-`U` path in a cycle decomposition. -/
theorem Layering.exists_reservoir_path {G : SimpleGraph V} {root : V} {L Q : ℕ}
    (C : Layering G root L Q) (U W : Finset V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) (hEU : InternalEdges E U) (hWU : W ⊆ U)
    (hroot : root ∉ U) {y : V} (hy : y ∉ U) (hyroot : y ≠ root)
    {τ H R : ℕ} (hτ : 0 < τ) (hbudget : 2 * E.card ≤ τ * H)
    (hmargin : W.card + H + τ < R)
    (hpred : ∀ v, 2 ≤ C.rank v → R ≤ (predecessors G C.rank v ∩ U).card)
    (hyN : R ≤ (G.neighborFinset y ∩ U).card) :
    ∃ p : G.Walk y root,
      p.IsPath ∧ 2 ≤ p.length ∧ p.length ≤ L + 1 ∧
      (∀ v ∈ p.support, v = y ∨ v = root ∨ (v ∈ U ∧ v ∉ W)) ∧
      (∀ e ∈ p.edges, e ∉ E) ∧
      (∀ e ∈ p.edges, ∃ v ∈ e, v ∈ U) := by
  classical
  let good : V → Prop := fun v ↦ v ∉ W ∧ v ∉ saturated E τ
  have good_outside (v : V) (hv : v ∉ U) : good v := by
    refine ⟨fun hw ↦ hv (hWU hw), ?_⟩
    rw [mem_saturated, edgeLoad_eq_zero_of_not_mem hEU hv]
    omega
  have hrootgood := good_outside root hroot
  have hygood := good_outside y hy
  have step : ∀ v, good v → v ≠ root →
      ∃ w, good w ∧ C.rank w < C.rank v ∧ G.Adj v w ∧
        (w = root ∨ w ∈ U) ∧ s(v, w) ∉ E := by
    intro v hvg hvr
    have hrpos : 0 < C.rank v := by
      by_contra h
      exact hvr (C.eq_root_of_rank_zero v (by omega))
    by_cases hr1 : C.rank v = 1
    · refine ⟨root, hrootgood, ?_, C.adj_root_of_rank_one v hr1,
        Or.inl rfl, edge_not_mem_of_endpoint hEU hroot⟩
      rw [C.rank_root]
      exact hrpos
    · have hr2 : 2 ≤ C.rank v := by omega
      obtain ⟨w, hw, hwW, hwSat, he⟩ := exists_fresh_candidate G E hE W
        (predecessors G C.rank v ∩ U) v hτ hbudget hvg.2 (hpred v hr2) hmargin
      obtain ⟨hwpred, hwU⟩ := Finset.mem_inter.mp hw
      obtain ⟨hadj, hrank⟩ := (mem_predecessors G C.rank v w).mp hwpred
      exact ⟨w, ⟨hwW, hwSat⟩, hrank, hadj, Or.inr hwU, he⟩
  obtain ⟨z, hz, hzW, hzSat, hyzE⟩ := exists_fresh_candidate G E hE W
    (G.neighborFinset y ∩ U) y hτ hbudget hygood.2 hyN hmargin
  obtain ⟨hzN, hzU⟩ := Finset.mem_inter.mp hz
  have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hzN
  obtain ⟨p, hp, hlen, hsupp, hedges⟩ :=
    exists_path_of_rank G root C.rank good U E hrootgood step z ⟨hzW, hzSat⟩
  have hsupp' : ∀ v ∈ p.support, v = root ∨ v ∈ U := by
    intro v hv
    rcases (hsupp v hv).2.2 with rfl | hroot' | hvU
    · exact Or.inr hzU
    · exact Or.inl hroot'
    · exact Or.inr hvU
  have hynot : y ∉ p.support := by
    intro hyp
    rcases hsupp' y hyp with heq | hyU
    · exact hyroot heq
    · exact hy hyU
  have hzroot : z ≠ root := by
    intro heq
    exact hroot (heq ▸ hzU)
  have hpos : 0 < p.length := by
    by_contra h
    exact hzroot (Walk.eq_of_length_eq_zero (by omega : p.length = 0))
  refine ⟨p.cons hyz, hp.cons hynot, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Walk.length_cons]
    omega
  · simp only [Walk.length_cons]
    exact Nat.add_le_add_right (hlen.trans (C.rank_le z)) 1
  · intro v hv
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact Or.inl rfl
    · rcases hsupp' v hv with heq | hvU
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr ⟨hvU, (hsupp v hv).1.1⟩)
  · intro e he
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hyzE
    · exact hedges e he
  · intro e he
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨z, by simp, hzU⟩
    · exact edges_touch_of_support p U hsupp' e he

end CFS
