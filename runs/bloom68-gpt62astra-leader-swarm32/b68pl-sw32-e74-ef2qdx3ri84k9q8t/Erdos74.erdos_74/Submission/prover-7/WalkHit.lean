import FormalConjecturesUtil

/-! # Passing between local edge deletions and transversals of odd walks -/

open SimpleGraph
namespace Erdos74
variable {V : Type*}

theorem meets_of_odd_supported (G : SimpleGraph V) (D : Set (Sym2 V)) (S : Set V)
    (h : ((G.deleteEdges D).induce S).IsBipartite) {v : V} (p : G.Walk v v)
    (hs : ∀ x ∈ p.support, x ∈ S) (ho : Odd p.length) : ∃ e ∈ p.edges, e ∈ D := by
  by_contra! ha
  let q := p.toDeleteEdges D ha
  have hsup : q.support = p.support := p.support_transfer _
  have hq : ∀ x ∈ q.support, x ∈ S := by rwa [hsup]
  have he := two_colorable_iff_forall_loop_even.mp h _ (q.induce S hq)
  have hlen : (q.induce S hq).length = q.length := by
    have hlen0 := congrArg List.length (Walk.support_induce (s := S) q hq)
    simpa only [List.length_attachWith, Walk.length_support, Nat.succ_inj] using hlen0
  rw [hlen, show q.length = p.length from p.length_transfer _] at he
  exact (Nat.not_odd_iff_even.mpr he) ho

theorem noShortOdd_of_hits (G : SimpleGraph V) (D : Set (Sym2 V)) (L : ℕ)
    (h : ∀ v (p : G.Walk v v), p.length ≤ L → Odd p.length → ∃ e ∈ p.edges, e ∈ D)
    (v : V) (p : (G.deleteEdges D).Walk v v) (hp : p.length ≤ L) : ¬Odd p.length := by
  intro ho
  let q := p.mapLe (G.deleteEdges_le D)
  have hlen : q.length = p.length := p.length_mapLe _
  obtain ⟨e, he, hd⟩ := h v q (hlen.trans_le hp) (hlen ▸ ho)
  rw [show q.edges = p.edges from p.edges_mapLe_eq_edges _] at he
  have hmem := p.edges_subset_edgeSet he
  rw [G.edgeSet_deleteEdges D] at hmem
  exact hmem.2 hd
end Erdos74
