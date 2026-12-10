import Submission.Witness

/-! # A small deletion set hitting all short odd walks -/

open SimpleGraph
namespace Erdos74

/-- A finite hitting-set test applied to the edge sets of short closed odd walks. -/
theorem bounded_walk_deletion {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (hlocal : ∀ X : Finset V, X.card ≤ 2 * (L + 1) ^ (k + 1) →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ((G.deleteEdges (E : Set (Sym2 V))).induce (X : Set V)).IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ (v : V) (p : (G.deleteEdges (E : Set (Sym2 V))).Walk v v), p.length ≤ L → Even p.length := by
  classical
  let F : Set (Finset (Sym2 V)) :=
    {b | ∃ (v : V) (p : G.Walk v v), b = p.edges.toFinset ∧ p.length ≤ L ∧ ¬ Even p.length}
  have hL : ∀ b ∈ F, b.card ≤ L := by
    rintro b ⟨v, p, rfl, hlen, _⟩
    simpa using p.edges.toFinset_card_le.trans (p.length_edges ▸ hlen : p.edges.length ≤ L)
  have hloc : ∀ s : Finset (Sym2 V), s.card ≤ (L + 1) ^ (k + 1) →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧ ∀ b ∈ F, b ⊆ s → ∃ x ∈ E, x ∈ b := by
    intro s hs
    let X := s.biUnion Sym2.toFinset
    have hX : X.card ≤ 2 * (L + 1) ^ (k + 1) := by
      calc
        X.card ≤ s.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun e _ => by
          rw [Sym2.card_toFinset]; split <;> decide
        _ ≤ _ := by omega
    obtain ⟨E, hk, hb⟩ := hlocal X hX
    refine ⟨E, hk, ?_⟩
    rintro b ⟨v, p, rfl, _, hp⟩ hps
    by_contra! he
    have hnil : ¬ p.Nil := fun h => hp (by simp [Walk.length_eq_zero_iff.mpr h])
    have havoid : ∀ e, e ∈ p.edges → e ∉ (E : Set (Sym2 V)) :=
      fun e hep heE => he e heE (List.mem_toFinset.mpr hep)
    let q := p.toDeleteEdges (E : Set (Sym2 V)) havoid
    have hsupport : ∀ x ∈ q.support, x ∈ (X : Set V) := by
      intro x hx
      have hxp : x ∈ p.support := by simpa [q] using hx
      obtain ⟨e, hep, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hxp
      exact Finset.mem_biUnion.mpr ⟨e, hps (List.mem_toFinset.mpr hep), Sym2.mem_toFinset.mpr hxe⟩
    let w := q.induce (X : Set V) hsupport
    have hev := two_colorable_iff_forall_loop_even.mp hb _ w
    have len : w.length = q.length := by
      rw [← Walk.length_map (Embedding.induce (X : Set V)).toHom w]
      exact congrArg Walk.length (q.map_induce hsupport)
    apply hp
    simpa only [len, q, Walk.length_transfer] using hev
  obtain ⟨E, hk, hE⟩ := transversal_of_bounded_local F L k hL hloc
  refine ⟨E, hk, ?_⟩
  intro v p hlen
  by_contra h
  let q := p.mapLe (G.deleteEdges_le (E : Set (Sym2 V)))
  have heq : q.edges = p.edges := p.edges_mapLe_eq_edges _
  have hq : q.edges.toFinset ∈ F := by
    exact ⟨v, q, rfl, (p.length_mapLe _).trans_le hlen, by simpa only [q, Walk.length_mapLe] using h⟩
  obtain ⟨e, heE, hem⟩ := hE _ hq
  have hep : e ∈ p.edges := heq ▸ List.mem_toFinset.mp hem
  have he := p.edges_subset_edgeSet hep
  rw [edgeSet_deleteEdges] at he
  exact he.2 heE

end Erdos74
