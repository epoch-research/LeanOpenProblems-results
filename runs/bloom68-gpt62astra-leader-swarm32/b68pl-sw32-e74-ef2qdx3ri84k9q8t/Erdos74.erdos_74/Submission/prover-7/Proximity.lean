import FormalConjecturesUtil

/-! # Incidence bounds and proximity to a transversal of short odd walks -/
open SimpleGraph
namespace Erdos74
universe u
variable {V : Type u} {G : SimpleGraph V}

noncomputable def endpointFinset (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset
@[simp] theorem mem_endpointFinset {E : Finset (Sym2 V)} {v : V} :
    v ∈ endpointFinset E ↔ ∃ e ∈ E, v ∈ e := by
  classical
  simp [endpointFinset]
theorem card_endpointFinset (E : Finset (Sym2 V)) : (endpointFinset E).card ≤ 2 * E.card := by
  classical
  rw [Nat.mul_comm]
  refine Finset.card_biUnion_le_card_mul _ _ _ ?_
  intro e _
  rw [Sym2.card_toFinset]
  split <;> decide

theorem walk_near_deletedEndpoint (E : Set (Sym2 V)) {u v : V} (p : G.Walk u v)
    (h : ∃ e ∈ p.edges, e ∈ E) : ∃ x, (∃ e ∈ E, x ∈ e) ∧
      ∃ q : (G.deleteEdges E).Walk u x, q.length ≤ p.length := by
  induction p with
  | nil => simp at h
  | @cons u v w huv p ih =>
    by_cases h₀ : s(u,v) ∈ E
    · exact ⟨u, ⟨s(u,v), h₀, Sym2.mem_mk_left _ _⟩, .nil, Nat.zero_le _⟩
    · obtain ⟨e, he, heE⟩ := h
      have het : e ∈ p.edges := by
        rcases List.mem_cons.mp he with h' | h'
        · subst e; exact (h₀ heE).elim
        · exact h'
      obtain ⟨x, hx, q, hq⟩ := ih ⟨e, het, heE⟩
      exact ⟨x, hx, .cons (deleteEdges_adj.mpr ⟨huv, h₀⟩) q, Nat.succ_le_succ hq⟩

theorem near_deletedEndpoint_of_odd (E : Finset (Sym2 V)) {v : V} {L : ℕ}
    (p : G.Walk v v) (ho : Odd p.length) (hlen : p.length ≤ L)
    (havoid : ∀ u (q : (G.deleteEdges E).Walk u u), q.length ≤ L → ¬Odd q.length) :
    ∃ c ∈ endpointFinset E, ∃ q : (G.deleteEdges E).Walk c v, q.length ≤ p.length := by
  classical
  have hhit : ∃ e ∈ p.edges, e ∈ (E : Set (Sym2 V)) := by
    by_contra! hall
    let q := p.toDeleteEdges E hall
    have hq : q.length = p.length := Walk.length_transfer _ _
    exact havoid v q (hq.trans_le hlen) (hq.symm ▸ ho)
  obtain ⟨c, hc, q, hq⟩ := walk_near_deletedEndpoint _ p hhit
  exact ⟨c, mem_endpointFinset.mpr hc, q.reverse, q.length_reverse.trans_le hq⟩
end Erdos74
