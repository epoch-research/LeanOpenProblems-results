import FormalConjecturesUtil

/-! Weighted cycle deletion for the circular decomposition bound. -/

open SimpleGraph
namespace EG184
open scoped Classical

variable {V : Type*} [Fintype V]

theorem degree_sdiff_lt_of_adj {G H : SimpleGraph V} (hle : H ≤ G)
    {u v : V} (hv : H.Adj u v) : (G \ H).degree u < G.degree u := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro t ht
    exact (G.mem_neighborFinset _ _).mpr <| ((G \ H).mem_neighborFinset _ _).mp ht |>.1
  · intro heq
    have ht : v ∈ (G \ H).neighborFinset u := heq ▸ (G.mem_neighborFinset _ _).mpr (hle hv)
    exact (((G \ H).mem_neighborFinset _ _).mp ht).2 hv

theorem heavy_delete {G : SimpleGraph V} {weight : ℕ → ℝ} (cost : SimpleGraph V → ℕ)
    (hsup : ∀ {G H : SimpleGraph V}, Disjoint G H → cost (G ⊔ H) ≤ cost G + cost H)
    (hcyc : ∀ {G : SimpleGraph V} {v : V} (p : G.Walk v v), p.IsCycle → cost p.toSubgraph.spanningCoe ≤ 1)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (hw : 1 ≤ ∑ z ∈ p.support.toFinset, weight (G.degree z)) :
    ∃ H < G, ∃ Z : Finset V, (∀ z ∈ Z, H.degree z < G.degree z) ∧
      (cost G : ℝ) ≤ cost H + ∑ z ∈ Z, weight (G.degree z) := by
  classical
  let C : SimpleGraph V := p.toSubgraph.spanningCoe
  have hle : C ≤ G := p.toSubgraph.spanningCoe_le
  have hdeg : ∀ z ∈ p.support.toFinset, (G \ C).degree z < G.degree z := by
    intro z hz
    have hn := hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hz)
    obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (p.toSubgraph.neighborSet z).ncard ≠ 0)
    exact degree_sdiff_lt_of_adj hle (v := u) hu
  have hne : C ≠ ⊥ := by
    intro he
    have := hdeg v (List.mem_toFinset.mpr p.start_mem_support)
    have hbot : G \ C = G := by simp [he]
    have hdegEq : (G \ C).degree v = G.degree v := by
      simp only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; rw [hbot]
    omega
  refine ⟨G \ C, sdiff_lt hle hne, p.support.toFinset, ?_, ?_⟩
  · intro z hz; convert! hdeg z hz using 1; congr 1; apply Subsingleton.elim
  have hcost := hsup (disjoint_sdiff_self_left (x := C) (y := G))
  rw [sdiff_sup_cancel hle] at hcost
  have hcost' : cost G ≤ cost (G \ C) + 1 := hcost.trans (Nat.add_le_add_left (hcyc p hp) _)
  have hcost'' : (cost G : ℝ) ≤ cost (G \ C) + 1 := by exact_mod_cast hcost'
  linarith

end EG184
